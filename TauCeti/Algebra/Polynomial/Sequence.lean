/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Sequence

/-!
# Linear independence of polynomial sequences

This file generalizes Mathlib's `Polynomial.Sequence.linearIndependent` from domains to additive
cancellation semirings where the sequence elements have right-regular leading coefficients, and
constructs a basis over rings when those coefficients are units. It also records the finite
versions used to write a polynomial of degree `< n` in the first `n` elements of a sequence.

## Main statements

* `Polynomial.Sequence.linearIndependent_of_isRightRegular_leadingCoeff`: a polynomial sequence
  whose elements have right-regular leading coefficients is linearly independent over any additive
  cancellation semiring.
* `Polynomial.Sequence.basisOfIsUnitLeadingCoeff`: the corresponding basis of `R[X]`.
* `Polynomial.Sequence.injective_sum_fin_smul`: the coefficients `A i` are determined by
  `∑ i < n, A i • S i` when the leading coefficients are right-regular.
* `Polynomial.Sequence.exists_sum_fin_smul_eq`: every polynomial of degree `< n` is such a
  combination when the leading coefficients of the first `n` elements are units.
-/

public section

namespace Polynomial.Sequence

open Module Submodule

variable {R : Type*}

section Semiring

variable [Semiring R] (S : Polynomial.Sequence R)

/-- On a finite set of indices with right-regular leading coefficients, equal linear
combinations have equal coefficients at each index in the set. -/
theorem eqOn_of_sum_smul_eq [IsRightCancelAdd R] (s : Finset ℕ) (f g : ℕ → R)
    (hCoeff : ∀ i ∈ s, IsRightRegular (S i).leadingCoeff)
    (hsum : ∑ i ∈ s, f i • S i = ∑ i ∈ s, g i • S i) :
    ∀ i ∈ s, f i = g i := by
  -- Peel off the largest index: only `S a` contributes to the coefficient of `X ^ a`.
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro i hi
    have ha : a ∉ s := fun h => (hlt a h).false
    have hzero (c : ℕ → R) : (∑ j ∈ s, c j • S j).coeff a = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun j hj => by
        rw [AddMonoidAlgebra.coeff_smul_apply,
          coeff_eq_zero_of_natDegree_lt (by simpa using hlt j hj), smul_zero]
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at hsum
    have hfg : f a = g a := hCoeff a (Finset.mem_insert_self _ _) <| by
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff a) hsum
      simp only [Polynomial.coeff_add, hzero, add_zero] at hcoeff
      simpa [leadingCoeff] using hcoeff
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hfg
    · have := AddCommMagma.IsRightCancelAdd.toIsLeftCancelAdd R
      refine ih (fun j hj ↦ hCoeff j (Finset.mem_insert_of_mem hj))
        (AddMonoidAlgebra.ext <| Finsupp.ext fun n =>
          add_left_cancel (a := (g a • S a).coeff n) ?_) i hi
      simpa only [hfg, Polynomial.coeff_add] using
        congrArg (fun p : R[X] ↦ p.coeff n) hsum

/-- Polynomials in a polynomial sequence whose leading coefficients are right-regular are linearly
independent. -/
theorem linearIndependent_of_isRightRegular_leadingCoeff
    [IsRightCancelAdd R] (hCoeff : ∀ i, IsRightRegular (S i).leadingCoeff) :
    LinearIndependent R S := by
  exact linearIndependent_iff'ₛ.2 fun s f g =>
    S.eqOn_of_sum_smul_eq s f g (fun i _ ↦ hCoeff i)

/-- If the first `n` polynomials have right-regular leading coefficients, they
are linearly independent: the coefficients `A i` are determined by `∑ i < n, A i • S i`. -/
theorem injective_sum_fin_smul [IsRightCancelAdd R]
    (n : ℕ) (hCoeff : ∀ i < n, IsRightRegular (S i).leadingCoeff) :
    Function.Injective fun A : Fin n → R ↦ ∑ i, A i • S i := by
  intro A B hAB
  let extend (F : Fin n → R) (i : ℕ) := if hi : i < n then F ⟨i, hi⟩ else 0
  have hsum : ∑ i ∈ Finset.range n, extend A i • S i =
      ∑ i ∈ Finset.range n, extend B i • S i := by
    simpa [← Fin.sum_univ_eq_sum_range, extend] using hAB
  funext i
  simpa [extend] using S.eqOn_of_sum_smul_eq _ _ _
    (fun j hj ↦ hCoeff j (Finset.mem_range.mp hj)) hsum i (Finset.mem_range.mpr i.isLt)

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
