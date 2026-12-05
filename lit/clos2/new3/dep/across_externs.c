int put(long n, int* arr, void** out);
int take(long n, void** slot, long i);

int main(int argc, char** argv) {
    int arr[4] = {argc + 10, argc + 20, argc + 30, argc + 40};
    void* slot[2];
    put(4, arr, slot);
    return take(4, slot, argc - 1);
}
