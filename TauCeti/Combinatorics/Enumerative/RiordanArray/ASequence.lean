/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Enumerative.RiordanArray.Group
import TauCeti.RingTheory.PowerSeries.Lagrange.Burmann
import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The `A`- and `Z`-sequences of a Riordan array

Every entry of the matrix of an element `(d, h)` of the Riordan group outside column `0` is the same
linear combination of entries of the previous row, `d_{n+1,k+1} = ∑ⱼ aⱼ d_{n,k+j}`. The
coefficients form the *`A`-sequence*, whose generating function `A` is determined by `h = t A(h)`.
Rogers' theorem says that an `A`-sequence characterizes the matrices of the Riordan group among the
lower triangular matrices whose diagonal entries are units. Every matrix whose diagonal entries are
units has exactly one *`Z`-sequence*, which gives column `0` by `d_{n+1,0} = ∑ⱼ zⱼ d_{n,j}`; for an
element of the Riordan group its generating function `Z` satisfies `d (1 - t Z(h)) = d(0)`.

## Main definitions

* `TauCeti.RiordanGroup.aSeries`: the generating function `A = t / r` of the `A`-sequence of
  `(d, h)`, where `r` is the compositional inverse of `h`.

## Main results

* `TauCeti.riordanArray_succ_succ`: the recurrence `d_{n+1,k+1} = ∑_{j ≤ n} aⱼ d_{n,k+j}` when
  `h = t A(h)`.
* `TauCeti.RiordanGroup.h_eq_X_mul_subst_aSeries`, `TauCeti.RiordanGroup.eq_aSeries_of_h_eq`: the
  series `A` is the unique solution of `h = t A(h)`.
* `TauCeti.RiordanGroup.aSeries_mul_h_inv`: `A r = t`.
* `TauCeti.exists_toMatrix_eq_iff_exists_aSequence`: Rogers' theorem.
* `TauCeti.existsUnique_zSequence`: existence and uniqueness of the `Z`-sequence.
* `TauCeti.RiordanGroup.d_mul_one_sub_X_mul_subst`: `d (1 - t Z(h)) = d(0)`.

## References

* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Section 4.1: Theorem 4.1, (4.1.2),
  Theorem 4.3, Theorem 4.4 and Theorem 4.5.

The recurrence, Rogers' theorem and the identity for `Z` are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/RiordanArray/ASequence.lean`.
-/

public section

open PowerSeries Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The `A`-sequence recurrence** (Shapiro et al., Theorem 4.1): if `h = t A(h)`, which forces
`h(0) = 0`, then the Riordan array `(d, h)` satisfies `d_{n+1,k+1} = ∑_{j ≤ n} aⱼ d_{n,k+j}`, where
`A = ∑ aⱼ tʲ`. -/
theorem riordanArray_succ_succ (d A : R⟦X⟧) {h : R⟦X⟧} (hA : h = X * A.subst h) (n k : ℕ) :
    riordanArray d h (n + 1) (k + 1) =
      ∑ j ∈ range (n + 1), coeff j A * riordanArray d h n (k + j) := by
  have hmul : d * h ^ (k + 1) = X * (d * h ^ k * A.subst h) :=
    calc d * h ^ (k + 1) = d * h ^ k * h := by ring
      _ = d * h ^ k * (X * A.subst h) := by rw [← hA]
      _ = X * (d * h ^ k * A.subst h) := by ring
  rw [riordanArray_apply, hmul, coeff_succ_X_mul,
    coeff_mul_subst_eq_sum_range _ _ (constantCoeff_eq_zero_of_eq_X_mul_subst hA)]
  exact sum_congr rfl fun j _ ↦ by rw [riordanArray_apply, smul_eq_mul, pow_add, mul_assoc]

namespace RiordanGroup

/-- The generating function `A = t / r` of the `A`-sequence of `(d, h)`, where `r` is the
compositional inverse of `h`. It is defined as `(h / t)(r)`; see
`TauCeti.RiordanGroup.aSeries_mul_h_inv` for `A r = t`. -/
noncomputable def aSeries (x : RiordanGroup R) : R⟦X⟧ :=
  (PowerSeries.mk fun n ↦ coeff (n + 1) x.h).subst x⁻¹.h

/-- The series `A` is `(h / t)(r)`, where `r` is the compositional inverse of `h`. -/
theorem aSeries_def (x : RiordanGroup R) :
    x.aSeries = (PowerSeries.mk fun n ↦ coeff (n + 1) x.h).subst x⁻¹.h :=
  (rfl)

/-- The second component is `t` times its coefficient shift `h / t`. -/
private theorem h_eq_X_mul (x : RiordanGroup R) :
    x.h = X * PowerSeries.mk fun n ↦ coeff (n + 1) x.h := by
  rw [h_def]
  exact x.right.unop.toPowerSeries_eq_X_mul

/-- The series `A` satisfies `h = t A(h)` (Shapiro et al., (4.1.2)). -/
theorem h_eq_X_mul_subst_aSeries (x : RiordanGroup R) : x.h = X * x.aSeries.subst x.h := by
  rw [aSeries_def, subst_comp_subst_apply x⁻¹.hasSubst_h x.hasSubst_h, h_inv_subst_h, X_subst]
  exact x.h_eq_X_mul

/-- The series `A` is `t / r`, where `r` is the compositional inverse of `h` (Shapiro et al.,
Theorem 4.3), in the form `A r = t`. -/
theorem aSeries_mul_h_inv (x : RiordanGroup R) : x.aSeries * x⁻¹.h = X := by
  rw [← x.h_subst_h_inv]
  conv_rhs => rw [x.h_eq_X_mul, subst_mul x⁻¹.hasSubst_h, subst_X x⁻¹.hasSubst_h, mul_comm]
  rw [aSeries_def]

/-- The constant coefficient of `A` is the linear coefficient of `h`. -/
@[simp]
theorem constantCoeff_aSeries (x : RiordanGroup R) : constantCoeff x.aSeries = coeff 1 x.h := by
  rw [aSeries_def, constantCoeff_subst_of_constantCoeff_zero' x⁻¹.constantCoeff_h,
    Algebra.algebraMap_self_apply, constantCoeff_mk]

/-- The equation `h = t A(h)` determines `A`. -/
theorem eq_aSeries_of_h_eq (x : RiordanGroup R) {A : R⟦X⟧} (hA : x.h = X * A.subst x.h) :
    A = x.aSeries := by
  have hG : A.subst x.h = x.aSeries.subst x.h :=
    X_mul_cancel (hA.symm.trans x.h_eq_X_mul_subst_aSeries)
  have key := congrArg (PowerSeries.subst x⁻¹.h) hG
  simpa only [subst_comp_subst_apply x.hasSubst_h x⁻¹.hasSubst_h, h_subst_h_inv, X_subst] using key

/-- The matrix of an element satisfies the recurrence of its `A`-sequence (Shapiro et al.,
Theorem 4.1). -/
theorem toMatrix_succ_succ (x : RiordanGroup R) (n k : ℕ) :
    x.toMatrix (n + 1) (k + 1) =
      ∑ j ∈ range (n + 1), coeff j x.aSeries * x.toMatrix n (k + j) := by
  simp only [toMatrix_def]
  exact riordanArray_succ_succ x.d x.aSeries x.h_eq_X_mul_subst_aSeries n k

end RiordanGroup

/-- **Rogers' theorem** (Shapiro et al., Theorem 4.1): a lower triangular matrix whose diagonal
entries are units is the matrix of an element of the Riordan group if and only if it has an
`A`-sequence. -/
theorem exists_toMatrix_eq_iff_exists_aSequence (M : Matrix ℕ ℕ R)
    (hM : ∀ n k, n < k → M n k = 0) (hdiag : ∀ n, IsUnit (M n n)) :
    (∃ x : RiordanGroup R, x.toMatrix = M) ↔
      ∃ a : ℕ → R, ∀ n k, M (n + 1) (k + 1) = ∑ j ∈ range (n + 1), a j * M n (k + j) := by
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun j ↦ coeff j x.aSeries, x.toMatrix_succ_succ⟩
  have ha0 : IsUnit (a 0) := by
    have h11 : M 1 1 = a 0 * M 0 0 := by simpa using ha 0 0
    exact isUnit_of_mul_isUnit_left (h11 ▸ hdiag 1)
  -- `h` is the solution of `h = t A(h)`, and `d` is column `0` of `M`.
  let x : RiordanGroup R := .mk (PowerSeries.mk fun n ↦ M n 0) (lagrangeSolution (.mk a))
    (by simpa using hdiag 0) (constantCoeff_lagrangeSolution _) (by simpa using ha0)
  have h0 (n : ℕ) : x.toMatrix n 0 = M n 0 := by
    simp [x, RiordanGroup.toMatrix_def]
  refine ⟨x, ?_⟩
  ext n k
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact h0 0
    | succ k => rw [x.toMatrix_eq_zero_of_lt k.succ_pos, hM _ _ k.succ_pos]
  | succ n ih =>
    cases k with
    | zero => exact h0 (n + 1)
    | succ k =>
      have hx : x.h = X * (PowerSeries.mk a).subst x.h := by
        rw [RiordanGroup.h_mk]
        exact lagrangeSolution_eq _
      rw [RiordanGroup.toMatrix_def, riordanArray_succ_succ _ _ hx, ha]
      exact sum_congr rfl fun j _ ↦ by rw [coeff_mk, ← RiordanGroup.toMatrix_def, ih]

/-- **The `Z`-sequence** (Shapiro et al., Theorem 4.4): a matrix whose diagonal entries are units
has exactly one sequence `z` with `M_{n+1,0} = ∑_{j ≤ n} zⱼ M_{n,j}` for all `n`. The ring need not
be commutative and the matrix need not be lower triangular. -/
theorem existsUnique_zSequence {S : Type*} [Ring S] (M : Matrix ℕ ℕ S)
    (hdiag : ∀ n, IsUnit (M n n)) :
    ∃! z : ℕ → S, ∀ n, M (n + 1) 0 = ∑ j ∈ range (n + 1), z j * M n j := by
  -- Row `n` determines `z n` from the earlier terms.
  let z : ℕ → S := Nat.strongRec fun n ih ↦
    (M (n + 1) 0 - ∑ j : Fin n, ih j j.isLt * M n j) * ↑(hdiag n).unit⁻¹
  have hz (n : ℕ) :
      z n = (M (n + 1) 0 - ∑ j ∈ range n, z j * M n j) * ↑(hdiag n).unit⁻¹ := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ z j * M n j) n]
    exact Nat.strongRec_eq _ n
  refine ⟨z, fun n ↦ ?_, fun w hw ↦ funext fun n ↦ ?_⟩
  · rw [sum_range_succ, hz n, mul_assoc, IsUnit.val_inv_mul, mul_one, add_sub_cancel]
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hsum : ∑ j ∈ range n, w j * M n j = ∑ j ∈ range n, z j * M n j :=
        sum_congr rfl fun j hj ↦ by rw [ih j (mem_range.mp hj)]
      rw [hz n, hw n, sum_range_succ, hsum, add_sub_cancel_left, mul_assoc, IsUnit.mul_val_inv,
        mul_one]

/-- The generating function `Z` of the `Z`-sequence of an element `(d, h)` of the Riordan group
satisfies `d (1 - t Z(h)) = d(0)` (Shapiro et al., Theorem 4.5). -/
theorem RiordanGroup.d_mul_one_sub_X_mul_subst (x : RiordanGroup R) (z : ℕ → R)
    (hz : ∀ n, x.toMatrix (n + 1) 0 = ∑ j ∈ range (n + 1), z j * x.toMatrix n j) :
    x.d * (1 - X * (PowerSeries.mk z).subst x.h) = C (constantCoeff x.d) := by
  have key : x.d = X * (x.d * (PowerSeries.mk z).subst x.h) + C (constantCoeff x.d) := by
    conv_lhs => rw [eq_X_mul_shift_add_const x.d]
    congr 2
    ext n
    rw [coeff_mk, ← sum_riordanArray_mul_coeff _ _ x.constantCoeff_h,
      ← riordanArray_zero_right x.d x.h, ← toMatrix_def, hz n]
    exact sum_congr rfl fun j _ ↦ by rw [coeff_mk, mul_comm]
  rw [mul_sub, mul_one, mul_left_comm, sub_eq_iff_eq_add']
  exact key

end TauCeti
