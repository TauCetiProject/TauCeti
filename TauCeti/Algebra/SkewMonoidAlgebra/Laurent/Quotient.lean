/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclic quotients of skew Laurent operators

Division by a monic degree-`n` operator supported in `[0, n]` with invertible constant term
gives unique representatives supported in `[0, n)`. Their coefficients identify the quotient
with a finite free module.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

variable {K : Type*} [Ring K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-! ### Two-sided window division and `K`-basis of cyclic quotients -/

/-- Regularity at both endpoints rules out nonzero multiples in the narrower window. -/
theorem eq_zero_of_mem_span_of_window {P r : D} {n : ℕ}
    (hhi : IsRightRegular (P.coeff (ofAdd (n : ℤ)))) (hlo : IsRightRegular (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hr : r ∈ Ideal.span {P})
    (hwin : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) : r = 0 := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hr
  exact (eq_of_mul_add_eq_mul_add_of_isRightRegular (b := 0)
    hhi hP (by rw [ofAdd_zero]; exact hlo)
    (q := q) (q' := 0) (r := 0) (r' := r) (by simp [hq]) (fun _ _ ↦ by simp)
    (by simpa using hwin)).2.symm

private theorem linearCombination_monomialClasses {P : D} {n : ℕ} (c : Fin n → K) :
    Fintype.linearCombination K (fun i : Fin n ↦
      (Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1) : D ⧸ Ideal.span {P})) c =
      Submodule.Quotient.mk (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i)) := by
  rw [Fintype.linearCombination_apply]
  rw [← Submodule.mkQ_apply, _root_.map_sum]
  simp only [Submodule.mkQ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  ext x
  simp [smul_eq_mul]

private def quotientSpanFunEquiv {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    (Fin n → K) ≃ₗ[K] (D ⧸ Ideal.span {P}) :=
  let φ : (Fin n → K) →ₗ[K] (D ⧸ Ideal.span {P}) :=
    Fintype.linearCombination K (fun i : Fin n ↦
      Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1))
  LinearEquiv.ofBijective φ ⟨fun c d hcd ↦ by
    have hmem : (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i - d i)) ∈ Ideal.span {P} := by
      have hsub : φ (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      simp only [φ, linearCombination_monomialClasses] at hsub
      exact (Submodule.Quotient.mk_eq_zero _).mp hsub
    have hwin (i : ℤ) (hi : i < 0 ∨ (n : ℤ) ≤ i) :
        (∑ j : Fin n, single (ofAdd (j.val : ℤ)) (c j - d j)).coeff (ofAdd i) = 0 := by
      rw [coeff_sum_single_window, dite_eq_right (by omega)]
    have h0 := eq_zero_of_mem_span_of_window (P := P) (n := n)
      (by rw [hmonic]; exact isUnit_one.isRegular.right) hP0.isRegular.right hP hmem hwin
    funext i
    have hc := congrArg (fun x : D ↦ x.coeff (ofAdd (i.val : ℤ))) h0
    rw [coeff_sum_single_window, coeff_zero, dite_eq_left (by omega)] at hc
    simp only [Int.toNat_natCast, Fin.eta] at hc
    exact sub_eq_zero.mp hc,
  fun x ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, r, hqr, hr⟩ :=
      exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hP
        (by rw [ofAdd_zero]; exact hP0) f
    refine ⟨fun i ↦ r.coeff (ofAdd (i.val : ℤ)), ?_⟩
    simp only [φ, linearCombination_monomialClasses, sum_single_coeff_of_window r hr, hqr,
      Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩), zero_add]⟩

private theorem quotientSpanFunEquiv_apply {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) (c : Fin n → K) :
    quotientSpanFunEquiv hmonic hP0 hP c =
      Submodule.Quotient.mk (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i)) := by
  unfold quotientSpanFunEquiv
  erw [LinearEquiv.ofBijective_apply]
  exact linearCombination_monomialClasses c

/-- The standard `K`-basis `1, Φ, …, Φ^(n - 1)` of `D ⧸ Ideal.span {P}` for a monic operator `P`
supported in `[0, n]` with invertible constant term. -/
def quotientSpanBasis {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.Basis (Fin n) K (D ⧸ Ideal.span {P}) :=
  (Pi.basisFun K (Fin n)).map (quotientSpanFunEquiv hmonic hP0 hP)

/-- The `i`-th element of `quotientSpanBasis` is the class of `Φ^i`. -/
@[simp]
theorem quotientSpanBasis_apply {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) (i : Fin n) :
    quotientSpanBasis hmonic hP0 hP i = Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1) := by
  rw [quotientSpanBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  unfold quotientSpanFunEquiv
  erw [LinearEquiv.ofBijective_apply, Fintype.linearCombination_apply_single, one_smul]

/-- The basis coordinates of a representative in the degree window are its coefficients. -/
@[simp]
theorem quotientSpanBasis_repr_mk {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (r : D) (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) (i : Fin n) :
    (quotientSpanBasis hmonic hP0 hP).repr (Submodule.Quotient.mk r) i =
      r.coeff (ofAdd (i.val : ℤ)) := by
  let c : Fin n → K := fun j ↦ r.coeff (ofAdd (j.val : ℤ))
  have hc : quotientSpanFunEquiv hmonic hP0 hP c = Submodule.Quotient.mk r := by
    rw [quotientSpanFunEquiv_apply]
    exact congrArg (fun x : D ↦ (Submodule.Quotient.mk x : D ⧸ Ideal.span {P}))
      (sum_single_coeff_of_window r hr)
  rw [← hc, quotientSpanBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  simp [c]

/-- The quotient by a monic operator supported in `[0, n]` with invertible constant term is
finite over `K`. -/
theorem finite_quotientSpan {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.Finite K (D ⧸ Ideal.span {P}) :=
  Module.Finite.of_basis (quotientSpanBasis hmonic hP0 hP)

/-- The `K`-dimension of `D ⧸ Ideal.span {P}` equals the degree `n`. -/
theorem finrank_quotientSpan [StrongRankCondition K] {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : IsUnit (P.coeff 1))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.finrank K (D ⧸ Ideal.span {P}) = n := by
  rw [Module.finrank_eq_card_basis (quotientSpanBasis hmonic hP0 hP), Fintype.card_fin]

end SkewMonoidAlgebra
