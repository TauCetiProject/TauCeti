/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Sequence

/-!
# Linear independence, spanning and degree detection for polynomial sequences

This file generalizes Mathlib's `Polynomial.Sequence.linearIndependent` from domains to additive
cancellation semirings where the sequence elements have right-regular leading coefficients, and
constructs a basis over rings when those coefficients are units. It also records the finite
expansion used to write a polynomial of degree `< n` in the first `n` elements of a sequence.

## Main statements

* `Polynomial.Sequence.linearIndependent_of_isRightRegular_leadingCoeff`: a polynomial sequence
  whose elements have right-regular leading coefficients is linearly independent over any additive
  cancellation semiring.
* `Polynomial.Sequence.basisOfIsUnitLeadingCoeff`: the corresponding basis of `R[X]`.
* `Polynomial.Sequence.exists_sum_fin_smul_eq`: every polynomial of degree `< n` is a linear
  combination of the first `n` terms when their leading coefficients are units.
* `LinearMap.apply_eq_zero_iff_degree_lt`: a functional vanishing on the first `k` terms and
  nonzero on the next detects degree `k` among polynomials of degree at most `k`.
-/

public section

namespace Polynomial.Sequence

open Module Submodule

variable {R : Type*}

section Semiring

variable [Semiring R] (S : Polynomial.Sequence R)

/-- Polynomials in a polynomial sequence whose leading coefficients are right-regular are linearly
independent. -/
theorem linearIndependent_of_isRightRegular_leadingCoeff
    [IsRightCancelAdd R] (hCoeff : ∀ i, IsRightRegular (S i).leadingCoeff) :
    LinearIndependent R S := by
  refine linearIndependent_iff'ₛ.2 fun s f g => ?_
  -- Peel off the largest index: only `S a` contributes to the coefficient of `X ^ a`.
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro hsum i hi
    have ha : a ∉ s := fun h => (hlt a h).false
    have hzero (c : ℕ → R) : (∑ j ∈ s, c j • S j).coeff a = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun j hj => by
        rw [AddMonoidAlgebra.coeff_smul_apply,
          coeff_eq_zero_of_natDegree_lt (by simpa using hlt j hj), smul_zero]
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at hsum
    have hfg : f a = g a := hCoeff a <| by
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff a) hsum
      simp only [Polynomial.coeff_add, hzero, add_zero] at hcoeff
      simpa [leadingCoeff] using hcoeff
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hfg
    · have := AddCommMagma.IsRightCancelAdd.toIsLeftCancelAdd R
      refine ih (AddMonoidAlgebra.ext <| Finsupp.ext fun n =>
        add_left_cancel (a := (g a • S a).coeff n) ?_) i hi
      simpa only [hfg, Polynomial.coeff_add] using
        congrArg (fun p : R[X] ↦ p.coeff n) hsum

end Semiring

section Ring

variable [Ring R] (S : Polynomial.Sequence R)

/-- Every polynomial sequence with unit leading coefficients is a basis of `R[X]`. -/
noncomputable def basisOfIsUnitLeadingCoeff
    (hCoeff : ∀ i, IsUnit (S i).leadingCoeff) :
    Basis ℕ R R[X] :=
  Basis.mk (S.linearIndependent_of_isRightRegular_leadingCoeff fun i =>
      (hCoeff i).isRegular.right)
    (eq_top_iff.mp (S.span hCoeff))

/-- The `i`-th basis vector is the `i`-th polynomial in the sequence. -/
@[simp]
theorem basisOfIsUnitLeadingCoeff_apply
    (hCoeff : ∀ i, IsUnit (S i).leadingCoeff) (i : ℕ) :
    S.basisOfIsUnitLeadingCoeff hCoeff i = S i :=
  Basis.mk_apply _ _ _

/-- Every polynomial of degree `< n` is a combination `∑ i < n, A i • S i` of the first `n`
polynomials of a polynomial sequence whose leading coefficients are units. -/
theorem exists_sum_fin_smul_eq {n : ℕ} (hCoeff : ∀ i < n, IsUnit (S i).leadingCoeff) {P : R[X]}
    (hP : P.degree < n) : ∃ A : Fin n → R, ∑ i, A i • S i = P := by
  have hrange : (Set.range fun i : Fin n ↦ S i) = S '' Set.Iio n := by
    rw [← Fin.range_val, ← Set.range_comp, Function.comp_def]
  have hmem : P ∈ span R (Set.range fun i : Fin n ↦ S i) := by
    rw [hrange, S.span_degreeLT hCoeff]
    exact mem_degreeLT.2 hP
  exact (mem_span_range_iff_exists_fun R).1 hmem

end Ring

end Polynomial.Sequence

open Polynomial

/-- If `L` vanishes on polynomials of successive degrees below `k` and is nonzero on
a polynomial of degree `k`, then among polynomials of degree at most `k` it kills exactly
those of degree strictly less than `k`. -/
theorem LinearMap.apply_eq_zero_iff_degree_lt {F : Type*} [Field F] {d : ℕ}
    (L : F[X] →ₗ[F] F)
    {q : Fin (d + 1) → F[X]} {k : Fin (d + 1)}
    (hq : ∀ i ≤ k, (q i).degree = (i : ℕ))
    (hlt : ∀ i < k, L (q i) = 0) (hk : L (q k) ≠ 0)
    {p : F[X]} (hp : p.degree ≤ (k : ℕ)) :
    L p = 0 ↔ p.degree < (k : ℕ) := by
  let s : ℕ → F[X] := fun i => if hi : i ≤ k.val then q ⟨i, hi.trans_lt k.isLt⟩ else X ^ i
  let S : Polynomial.Sequence F :=
    ⟨s, by
      intro i
      unfold s
      split
      · rename_i hi
        exact hq _ hi
      · exact degree_X_pow i⟩
  -- Mathlib has no coe_mk lemma for Polynomial.Sequence. Its coercion projects elems'.
  have hS (i : ℕ) : S i = s i := rfl
  let a := L (q k) / (q k).coeff k
  have hc := coeff_ne_zero_of_eq_degree (hq k le_rfl)
  have heq : L p = (a • lcoeff F k) p := by
    refine LinearMap.eqOn_span (s := S '' Set.Iic k.val) ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_Iic] at hi
      simp only [hS, s, dite_eq_left hi]
      rw [LinearMap.smul_apply, smul_eq_mul, lcoeff_apply]
      rcases hi.eq_or_lt with rfl | hi'
      · exact (div_mul_cancel₀ _ hc).symm
      · rw [hlt _ hi', coeff_eq_zero_of_degree_lt (by rw [hq _ hi]; exact Nat.cast_lt.mpr hi'),
          mul_zero]
    · rw [S.span_degreeLE (fun i _ => (leadingCoeff_ne_zero.mpr (S.ne_zero i)).isUnit)]
      exact mem_degreeLE.mpr hp
  rw [heq, LinearMap.smul_apply, smul_eq_mul, lcoeff_apply, mul_eq_zero,
    or_iff_right (div_ne_zero hk hc)]
  exact ⟨fun h => hp.lt_of_ne fun e => coeff_ne_zero_of_eq_degree e h,
    coeff_eq_zero_of_degree_lt⟩
