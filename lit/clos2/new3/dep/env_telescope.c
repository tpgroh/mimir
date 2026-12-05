int run(long n, int* arr, long i);

int main(int argc, char** argv) {
    int arr[4] = {argc, argc + 1, argc + 2, argc + 3};
    return run(4, arr, argc);
}
