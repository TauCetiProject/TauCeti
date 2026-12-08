/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Vector partitions

For an integer matrix `A` with rows indexed by `κ` and columns by a finite type `ι`, a *vector
partition* of an integer vector `b` is a vector `c` of natural numbers with `A *ᵥ c = b`: a way
of writing `b` as a sum of columns of `A`, the column `j` used `c j` times. This file defines
the set of vector partitions with its membership lemma and imports only matrix multiplication,
so that files which use the set without the counting theory need no heavy import. The vector
partition function and its properties are in `TauCeti.Combinatorics.VectorPartition.Basic`.

## Main definitions

* `Matrix.vectorPartitions A b`: the vector partitions of `b` with parts the columns of `A`.

## Main statements

* `Matrix.mem_vectorPartitions`: `c` is a vector partition of `b` exactly when `A *ᵥ c = b`.

## References

* B. Sturmfels, *On vector partition functions*, J. Combin. Theory Ser. A **72** (1995), 302–309.
-/

public section

namespace Matrix

variable {κ ι : Type*} [Fintype ι]

/-- The *vector partitions* of `b` with parts the columns of the integer matrix `A`: the vectors
`c` of natural numbers with `A *ᵥ c = b`. -/
def vectorPartitions (A : Matrix κ ι ℤ) (b : κ → ℤ) : Set (ι → ℕ) :=
  {c | A *ᵥ (fun j => (c j : ℤ)) = b}

@[simp] theorem mem_vectorPartitions {A : Matrix κ ι ℤ} {b : κ → ℤ} {c : ι → ℕ} :
    c ∈ A.vectorPartitions b ↔ A *ᵥ (fun j => (c j : ℤ)) = b := Iff.rfl

end Matrix
