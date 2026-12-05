int run(long n, int* arr);

int main(int argc, char** argv) {
    int arr[4] = {1, 2, 3, argc + 20};
    return run(3, arr);
}
