int run(long n, int* arr, long i);

int main(int argc, char** argv) {
    int arr[4] = {argc + 10, argc + 20, argc + 30, argc + 40};
    return run(4, arr, argc - 1);
}
