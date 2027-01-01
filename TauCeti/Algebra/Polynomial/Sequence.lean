/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Sequence

/-!
# Linear independence, spanning and degree detection for polynomial sequences

This file proves that polynomials of pairwise distinct degrees with right-regular leading
coefficients are linearly independent over an additive cancellation semiring. This generalizes
Mathlib's `Polynomial.Sequence.linearIndependent`, which is about polynomial sequences over domains.
For sequences over rings whose leading coefficients are units, it constructs a basis.
It also gives a finite expansion of any polynomial of degree `< n` in the first `n` terms
when their leading coefficients are units.

## Main statements

* `Polynomial.linearIndependent_of_injective_natDegree`: polynomials of pairwise distinct degrees
  with right-regular leading coefficients are linearly independent.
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

/-- Polynomials of pairwise distinct degrees with right-regular leading coefficients are linearly
independent. -/
theorem _root_.Polynomial.linearIndependent_of_injective_natDegree {ι : Type*}
    [IsRightCancelAdd R] {f : ι → R[X]} (hf : Function.Injective fun i ↦ (f i).natDegree)
    (hreg : ∀ i, IsRightRegular (f i).leadingCoeff) : LinearIndependent R f := by
  classical
  refine linearIndependent_iff'ₛ.2 fun s a b ↦ ?_
  -- Peel off the index of largest degree: only `f i` contributes to that coefficient.
  induction s using Finset.induction_on_max_value fun i ↦ (f i).natDegree with
  | empty => simp
  | insert i s hi hle ih =>
    intro hsum j hj
    have hzero (c : ι → R) : (∑ j ∈ s, c j • f j).coeff (f i).natDegree = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt := (hle j hj).lt_of_ne fun h ↦ hi (hf h ▸ hj)
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    rw [Finset.sum_insert hi, Finset.sum_insert hi] at hsum
    have hab : a i = b i := hreg i <| by
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (f i).natDegree) hsum
      simp only [Polynomial.coeff_add, hzero, add_zero] at hcoeff
      simpa using hcoeff
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact hab
    · have := AddCommMagma.IsRightCancelAdd.toIsLeftCancelAdd R
      refine ih (AddMonoidAlgebra.ext <| Finsupp.ext fun n =>
        add_left_cancel (a := (b i • f i).coeff n) ?_) j hj
      simpa only [hab, Polynomial.coeff_add] using
        congrArg (fun p : R[X] ↦ p.coeff n) hsum

/-- Polynomials in a polynomial sequence whose leading coefficients are right-regular are linearly
independent. -/
theorem linearIndependent_of_isRightRegular_leadingCoeff
    [IsRightCancelAdd R] (hCoeff : ∀ i, IsRightRegular (S i).leadingCoeff) :
    LinearIndependent R S :=
  linearIndependent_of_injective_natDegree (fun i j h ↦ by simpa using h) hCoeff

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
