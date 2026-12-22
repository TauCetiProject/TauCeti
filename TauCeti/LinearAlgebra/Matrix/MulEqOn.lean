/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Function

/-!
# Agreement of matrix products on a set of columns

If two matrices `c d : Matrix ι ν R` agree on a set `S` of columns, so do `A * c` and `A * d` for
any `A`. With a left inverse `B * A = 1` the converse holds. Taking `d = 0` transports vanishing
on `S`, for example a lower bound on the support of the columns.

## Main results

* `Matrix.eqOn_mul_apply`: agreement on `S` passes from `c, d` to `A * c, A * d`.
* `Matrix.eqOn_mul_apply_iff_of_mul_eq_one`: with `B * A = 1` the two agreements are equivalent.
-/

public section

namespace Matrix

variable {R ι κ ν : Type*} [Fintype ι]

/-- If the rows of `c` and `d` agree on a set `S` of columns, so do the rows of `A * c` and
`A * d`. -/
theorem eqOn_mul_apply [NonUnitalNonAssocSemiring R] (A : Matrix κ ι R) {c d : Matrix ι ν R}
    {S : Set ν} (h : ∀ i, Set.EqOn (fun n ↦ c i n) (fun n ↦ d i n) S) (j : κ) :
    Set.EqOn (fun n ↦ (A * c) j n) (fun n ↦ (A * d) j n) S := fun n hn ↦ by
  change (A * c) j n = (A * d) j n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [show c i n = d i n from h i hn]

/-- If every row of `c` vanishes on a set `S` of columns, so does every row of `A * c`. -/
theorem eqOn_mul_apply_zero [NonUnitalNonAssocSemiring R] (A : Matrix κ ι R) {c : Matrix ι ν R}
    {S : Set ν} (h : ∀ i, Set.EqOn (fun n ↦ c i n) (fun _ ↦ 0) S) (j : κ) :
    Set.EqOn (fun n ↦ (A * c) j n) (fun _ ↦ 0) S := fun n hn ↦ by
  simpa only [Matrix.mul_zero, Matrix.zero_apply] using
    eqOn_mul_apply A (d := 0) (fun i _ hm ↦ h i hm) j hn

/-- With a left inverse `B * A = 1`, the rows of `A * c` and `A * d` agree on a set `S` of columns
exactly when the rows of `c` and `d` do. -/
theorem eqOn_mul_apply_iff_of_mul_eq_one [Semiring R] [Fintype κ] [DecidableEq ι]
    {A : Matrix κ ι R} {B : Matrix ι κ R} (hBA : B * A = 1) {c d : Matrix ι ν R} {S : Set ν} :
    (∀ j, Set.EqOn (fun n ↦ (A * c) j n) (fun n ↦ (A * d) j n) S) ↔
      ∀ i, Set.EqOn (fun n ↦ c i n) (fun n ↦ d i n) S := by
  refine ⟨fun h i ↦ ?_, fun h ↦ eqOn_mul_apply A h⟩
  simpa only [← Matrix.mul_assoc, hBA, Matrix.one_mul] using eqOn_mul_apply B h i

end Matrix
