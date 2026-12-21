/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Data.Finsupp.Single

/-!
# Cyclic quotients of skew Laurent operators

Division by a monic degree-`n` operator supported in `[0, n]` with invertible constant term
gives unique representatives supported in `[0, n)`. Their coefficients identify the quotient
with a finite free module.

Let `K` be a ring with an action of `ℤ` and let `D = K[Φ, Φ⁻¹; σ]` be the skew Laurent
operator ring. When `P` is supported in `[0, n]` with unit coefficients at both endpoints,
right division gives a basis of the cyclic left module `D ⧸ D P` over `K` consisting of
the classes of `Φ⁰, …, Φⁿ⁻¹`.

Over a division ring `L`, every nonzero operator is left-associated to one of this form with
`n = P.degWidth`. For `P = 0` the quotient is `D` itself, which is infinite-dimensional, so
its `Module.finrank` is `0 = degWidth 0`.

Consequently isomorphic cyclic `D`-modules have generators of equal support width. For a
difference module presented by a cyclic vector this width is the rank.

## Main results

* `SkewMonoidAlgebra.exists_window_representative` gives a representative supported in
  `[0, n)`, and `SkewMonoidAlgebra.eq_zero_of_mem_span_of_window` proves uniqueness.
* `SkewMonoidAlgebra.quotientSpanBasis` gives the basis of monomial classes.
  `SkewMonoidAlgebra.finite_quotient_span` and `SkewMonoidAlgebra.finrank_quotient_span`
  give finiteness and the dimension formula over the coefficients.
* `SkewMonoidAlgebra.finite_quotient_span_of_ne_zero` gives finiteness for any nonzero
  operator over a division ring.
* `SkewMonoidAlgebra.finrank_quotient_span_eq_degWidth`: `finrank L (D ⧸ D P) = P.degWidth`.
* `SkewMonoidAlgebra.degWidth_eq_of_linearEquiv`: an isomorphism `D ⧸ D P ≃ D ⧸ D Q` of left
  `D`-modules forces `P.degWidth = Q.degWidth`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.1.1.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

section Window

variable {K : Type*} [Ring K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-! ### Two-sided window division and `K`-basis of cyclic quotients -/

/-- Regularity at both endpoints rules out nonzero multiples in the narrower window. -/
theorem eq_zero_of_mem_span_of_window {P r : D} {n : ℕ}
    (hhi : IsRightRegular (P.coeff (ofAdd (n : ℤ)))) (hlo : IsRightRegular (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hr : r ∈ Ideal.span {P})
    (hwin : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) : r = 0 := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hr
  exact (eq_of_mul_add_eq_mul_add_of_isRightRegular (b := 0)
    hhi hP hlo
    (q := q) (q' := 0) (r := 0) (r' := r) (by simp [hq]) (fun _ _ ↦ by simp)
    (by simpa using hwin)).2.symm

/-- Each cyclic quotient class has a representative in the degree window below the leading
term when both endpoint coefficients are units. -/
theorem exists_window_representative {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (x : D ⧸ Ideal.span {P}) :
    ∃ r : D, x = Submodule.Quotient.mk r ∧
      ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0 := by
  let u := hhi.unit
  let S : D := single 1 (↑u⁻¹ : K)
  have hcoeff (i : ℤ) : (S * P).coeff (ofAdd i) = (↑u⁻¹ : K) * P.coeff (ofAdd i) :=
    P.coeff_single_one_mul (↑u⁻¹ : K) (ofAdd i)
  have hmonic : (S * P).coeff (ofAdd (n : ℤ)) = 1 :=
    (hcoeff n).trans hhi.val_inv_mul
  have hzero : IsUnit ((S * P).coeff (ofAdd 0)) := by
    rw [hcoeff]
    exact u⁻¹.isUnit.mul hP0
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨q, r, hqr, hr⟩ := exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic
    (fun i hi ↦ by rw [hcoeff, hP i hi, mul_zero]) hzero f
  refine ⟨r, ?_, hr⟩
  rw [hqr, ← mul_assoc, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨q * S, rfl⟩), zero_add]

private def quotientSpanFunMap (P : D) (n : ℕ) :
    (Fin n → K) →ₗ[K] (D ⧸ Ideal.span {P}) :=
  Fintype.linearCombination K (fun i : Fin n ↦
    Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1))

private theorem linearCombination_monomialClasses {P : D} {n : ℕ} (c : Fin n → K) :
    Fintype.linearCombination K (fun i : Fin n ↦
      (Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1) : D ⧸ Ideal.span {P})) c =
      Submodule.Quotient.mk (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i)) := by
  rw [Fintype.linearCombination_apply]
  rw [← Submodule.mkQ_apply, _root_.map_sum]
  simp only [Submodule.mkQ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Submodule.Quotient.mk_smul, smul_single, smul_eq_mul, mul_one]

private theorem quotientSpanFunMap_bijective {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Function.Bijective (quotientSpanFunMap P n) :=
  ⟨fun c d hcd ↦ by
    have hmem : (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i - d i)) ∈ Ideal.span {P} := by
      have hsub : quotientSpanFunMap P n (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      simp only [quotientSpanFunMap, linearCombination_monomialClasses] at hsub
      exact (Submodule.Quotient.mk_eq_zero _).mp hsub
    have hwin (i : ℤ) (hi : i < 0 ∨ (n : ℤ) ≤ i) :
        (∑ j : Fin n, single (ofAdd (j.val : ℤ)) (c j - d j)).coeff (ofAdd i) = 0 := by
      rw [← coeffAddEquiv_apply, _root_.map_sum]
      simp only [coeffAddEquiv_apply, coeff_single]
      apply Finsupp.finsetSum_single_apply_of_forall_ne
      intro j _ h
      have := ofAdd.injective h
      omega
    have h0 := eq_zero_of_mem_span_of_window (P := P) (n := n)
      hhi.isRegular.right hP0.isRegular.right hP hmem hwin
    have hsum : ∑ i : Fin n, (c - d) i • (single (ofAdd (i.val : ℤ)) 1 : D) = 0 := by
      simpa only [smul_single, smul_eq_mul, mul_one, Pi.sub_apply] using h0
    have hli := (basisSingleOne (k := K) (G := Multiplicative ℤ)).linearIndependent.comp
      (fun i : Fin n ↦ ofAdd (i.val : ℤ))
      (fun _ _ h ↦ Fin.ext (by exact_mod_cast ofAdd.injective h))
    exact funext fun i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (c - d) hsum i),
  fun x ↦ by
    obtain ⟨r, rfl, hr⟩ := exists_window_representative hhi hP0 hP x
    refine ⟨fun i ↦ r.coeff (ofAdd (i.val : ℤ)), ?_⟩
    simp only [quotientSpanFunMap, linearCombination_monomialClasses,
      sum_single_coeff_of_window r hr]⟩

private def quotientSpanFunEquiv {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    (Fin n → K) ≃ₗ[K] (D ⧸ Ideal.span {P}) :=
  LinearEquiv.ofBijective (quotientSpanFunMap P n) (quotientSpanFunMap_bijective hhi hP0 hP)

/-- The standard `K`-basis `1, Φ, …, Φ^(n - 1)` of `D ⧸ Ideal.span {P}` for an operator `P`
supported in `[0, n]` with unit endpoint coefficients. -/
def quotientSpanBasis {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.Basis (Fin n) K (D ⧸ Ideal.span {P}) :=
  Module.Basis.ofEquivFun (quotientSpanFunEquiv hhi hP0 hP).symm

/-- The `i`-th element of `quotientSpanBasis` is the class of `Φ^i`. -/
@[simp]
theorem quotientSpanBasis_apply {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) (i : Fin n) :
    quotientSpanBasis hhi hP0 hP i = Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1) := by
  rw [quotientSpanBasis, Module.Basis.coe_ofEquivFun]
  simp only [LinearEquiv.symm_symm, quotientSpanFunEquiv, LinearEquiv.ofBijective_apply,
    quotientSpanFunMap,
    Fintype.linearCombination_apply_single, one_smul]

/-- The basis coordinates of a representative in the degree window are its coefficients. -/
@[simp]
theorem quotientSpanBasis_repr_mk {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (r : D) (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) (i : Fin n) :
    (quotientSpanBasis hhi hP0 hP).repr (Submodule.Quotient.mk r) i =
      r.coeff (ofAdd (i.val : ℤ)) := by
  rw [quotientSpanBasis, Module.Basis.ofEquivFun_repr_apply]
  have hc : quotientSpanFunEquiv hhi hP0 hP (fun j ↦ r.coeff (ofAdd (j.val : ℤ))) =
      Submodule.Quotient.mk r := by
    rw [quotientSpanFunEquiv, LinearEquiv.ofBijective_apply, quotientSpanFunMap,
      linearCombination_monomialClasses]
    exact congrArg (fun x : D ↦ (Submodule.Quotient.mk x : D ⧸ Ideal.span {P}))
      (sum_single_coeff_of_window r hr)
  rw [← hc, LinearEquiv.symm_apply_apply]

/-- The quotient by an operator supported in `[0, n]` with unit endpoint coefficients is
finite over `K`. -/
theorem finite_quotient_span {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.Finite K (D ⧸ Ideal.span {P}) :=
  Module.Finite.of_basis (quotientSpanBasis hhi hP0 hP)

/-- The `K`-dimension of `D ⧸ Ideal.span {P}` equals the degree `n`. -/
theorem finrank_quotient_span [StrongRankCondition K] {P : D} {n : ℕ}
    (hhi : IsUnit (P.coeff (ofAdd (n : ℤ)))) (hP0 : IsUnit (P.coeff (ofAdd 0)))
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.finrank K (D ⧸ Ideal.span {P}) = n := by
  rw [Module.finrank_eq_card_basis (quotientSpanBasis hhi hP0 hP), Fintype.card_fin]

end Window

open Module

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- A cyclic quotient by a nonzero skew Laurent operator is finite over the coefficients. -/
theorem finite_quotient_span_of_ne_zero {P : D} (hP : P ≠ 0) :
    Module.Finite L (D ⧸ Ideal.span {P}) := by
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P]
  exact finite_quotient_span (hm.symm ▸ isUnit_one) h0.isUnit hs

/-- **Dimension of a cyclic module.** The quotient of the skew Laurent operator ring by the left
ideal generated by `P` has dimension `P.degWidth` over the coefficients. For `P = 0` both sides
are zero, the quotient being infinite-dimensional. -/
theorem finrank_quotient_span_eq_degWidth (P : D) :
    finrank L (D ⧸ Ideal.span {P}) = P.degWidth := by
  by_cases hP : P = 0
  · subst hP
    rw [degWidth_zero, ← finrank_eq_zero_of_infinite (k := L) (G := Multiplicative ℤ)]
    exact ((Submodule.quotEquivOfEqBot (Ideal.span {(0 : D)})
      (Ideal.span_singleton_eq_bot.mpr rfl)).restrictScalars L).finrank_eq
  obtain ⟨u, hhi, hwin, h₀⟩ := exists_unit_mul_monic hP
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P,
    finrank_quotient_span (hhi.symm ▸ isUnit_one) h₀.isUnit hwin]

/-- The dimensions of the two cyclic quotients add to the dimension of the product quotient
when the first left factor has the width of the second right factor. -/
theorem finrank_quotient_span_prod {P Q R Q' : D}
    (hQR : Q * R = P) (hP : P ≠ 0) (hQ' : Q' ≠ 0) (hwidth : Q.degWidth = Q'.degWidth) :
    Module.finrank L (D ⧸ Ideal.span {P}) =
      Module.finrank L ((D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
  have hQ : Q ≠ 0 := left_ne_zero_of_mul (hQR.symm ▸ hP)
  have hR : R ≠ 0 := right_ne_zero_of_mul (hQR.symm ▸ hP)
  have := finite_quotient_span_of_ne_zero hR
  have := finite_quotient_span_of_ne_zero hQ'
  rw [Module.finrank_prod, finrank_quotient_span_eq_degWidth,
    finrank_quotient_span_eq_degWidth, finrank_quotient_span_eq_degWidth,
    ← hQR, degWidth_mul hQ hR, hwidth, add_comm]

/-- The map to two right-factor quotients is bijective when the kernel is the product
relation ideal and the widths give matching dimensions. -/
theorem quotientSpanProdMap_bijective {P Q R R' Q' : D}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hP : P ≠ 0) (hwidth : Q.degWidth = Q'.degWidth)
    (hker : ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ).ker = Ideal.span {P}) :
    Function.Bijective (Submodule.liftQ (Ideal.span {P})
      ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ) hker.ge) := by
  let ψ := (Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ
  let φ := Submodule.liftQ (Ideal.span {P}) ψ hker.ge
  have hinj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  have hR : R ≠ 0 := right_ne_zero_of_mul (hQR.symm ▸ hP)
  have hQ' : Q' ≠ 0 := right_ne_zero_of_mul (hR'Q'.symm ▸ hP)
  have := finite_quotient_span_of_ne_zero hP
  have := finite_quotient_span_of_ne_zero hR
  have := finite_quotient_span_of_ne_zero hQ'
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.restrictScalars L)
      (finrank_quotient_span_prod hQR hP hQ' hwidth)).mp hinj⟩

/-- Isomorphic cyclic modules over the skew Laurent operator ring have generators of equal
support width. -/
theorem degWidth_eq_of_linearEquiv {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) : P.degWidth = Q.degWidth := by
  rw [← finrank_quotient_span_eq_degWidth, ← finrank_quotient_span_eq_degWidth,
    (e.restrictScalars L).finrank_eq]

end SkewMonoidAlgebra
