/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The Hermitian action of the integers on a theta torus

Let `Y = (β_Y, Q, B)` be a polarized period map for PEL data `D` over a CM field `E`
(`TauCeti.PolarizedPeriodMap`), with period lattice `Λ_0` and the action of `E` on `V` through `Q`
(`TauCeti.PolarizedPeriodMap.scalarAction`). The form `B` has symmetric real part and is complex
linear in its second variable, but need not be Hermitian. Its average over multiplication by `i`,
`H (u, w) = (B (u, w) + B (i u, i w)) / 2` (`TauCeti.PolarizedPeriodMap.hermitianForm`), is a
Hermitian form with the same Riemann form `E_B`
(`TauCeti.PolarizedPeriodMap.riemannForm_hermitianForm`), and `Re H (u, u) = π E_B (i u, u)`,
which is positive. If `Y` is a theta torus (`TauCeti.PolarizedPeriodMap.IsThetaTorus`),
multiplication by `conj c` is adjoint to
multiplication by `c ∈ 𝓞_E` for `B`, hence for `H`, and `𝓞_E` with complex conjugation and the
integer `β₁ = #T β - ⌊#T / 2⌋` (`TauCeti.PELData.rescaledBeta`) is a Hermitian action on `V ⧸ Λ_0`
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.isHermitianAction`). So the results on Hermitian actions
(`TauCeti.IsHermitianAction`), such as the criterion for a multiplicative theta norm, which depends
only on the lattice, apply to theta tori.

The star structure on `𝓞_E` used here is complex conjugation
(`NumberField.IsCMField.starRingRingOfIntegers`), compatible with the one on `E`
(`NumberField.IsCMField.coe_star_ringOfIntegers`).

## Main declarations

* `NumberField.IsCMField.starRingRingOfIntegers`: complex conjugation as a star structure on the
  ring of integers of a CM field.
* `TauCeti.PolarizedPeriodMap.hermitianForm`: the average `H` of `B` over multiplication by `i`.
* `TauCeti.PolarizedPeriodMap.riemannForm_hermitianForm`: `E_H = E_B`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.isHermitianAction`: the Hermitian action of `𝓞_E` on
  a theta torus.

## Provenance

Adapted from the private `New.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm` and
`New.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the form is averaged on a polarized period map, the positivity and the integrality of the
Riemann form come from the polarized period map, and only the adjointness of the action uses the
theta torus.
-/

public section

noncomputable section

open Complex NumberField IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing Real

namespace NumberField.IsCMField

variable (K : Type*) [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]

/-- The **star structure on the ring of integers** of a CM field `K`: complex conjugation
`NumberField.IsCMField.ringOfIntegersComplexConj`, the restriction of the star structure
`NumberField.IsCMField.starRing` of `K`. -/
noncomputable instance starRingRingOfIntegers : StarRing (𝓞 K) where
  star x := ringOfIntegersComplexConj K x
  star_involutive x := RingOfIntegers.ext (complexConj_apply_apply K x)
  star_mul x y := by rw [map_mul, mul_comm]
  star_add x y := map_add _ x y

variable {K} in
/-- The star structure on the ring of integers of a CM field is that of the field. -/
@[simp]
theorem coe_star_ringOfIntegers (x : 𝓞 K) : ((star x : 𝓞 K) : K) = star (x : K) := (rfl)

variable {K} in
/-- The star of an integer of a CM field is its complex conjugate. -/
theorem star_eq_ringOfIntegersComplexConj (x : 𝓞 K) : star x = ringOfIntegersComplexConj K x :=
  (rfl)

end NumberField.IsCMField

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- The **Hermitian form** of a polarized period map: the average
`H (u, w) = (B (u, w) + B (i u, i w)) / 2` of its form `B` over multiplication by `i`. -/
def hermitianForm : V →L[ℝ] V →L[ℂ] ℂ :=
  (2⁻¹ : ℂ) • (x.form + x.form.pullbackForm (I • ContinuousLinearMap.id ℂ V))

/-- The defining formula `H (u, w) = (B (u, w) + B (i u, i w)) / 2` of the Hermitian form. -/
theorem hermitianForm_apply (u w : V) :
    x.hermitianForm u w = (x.form u w + x.form (I • u) (I • w)) / 2 := by
  rw [div_eq_inv_mul, hermitianForm, _root_.smul_apply, _root_.smul_apply,
    _root_.add_apply, _root_.add_apply,
    ContinuousLinearMap.pullbackForm_apply, smul_eq_mul]
  rfl

/-- The Hermitian form `H` of a polarized period map has the Riemann form `E_B` of its form `B`, as
the real part of `B` is symmetric and `B` is complex linear in its second variable. -/
theorem riemannForm_hermitianForm : x.hermitianForm.riemannForm = x.form.riemannForm := by
  refine LinearMap.ext₂ fun u w ↦ ?_
  have h1 := x.re_form_comm (I • w) u
  have h2 := x.re_form_comm (I • u) w
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, I_mul_re] at h1 h2
  simp only [ContinuousLinearMap.riemannForm_apply, hermitianForm_apply,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  simp [Complex.div_ofNat_im]
  linarith

/-- The real part of `H (u, u)` is `π E_B (i u, u)`. -/
theorem re_hermitianForm_self (u : V) :
    (x.hermitianForm u u).re = π * x.form.riemannForm (I • u) u := by
  have h1 := x.re_form_comm (I • u) u
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, I_mul_re] at h1
  rw [ContinuousLinearMap.riemannForm_apply, hermitianForm_apply]
  simp [Complex.div_ofNat_re]
  field_simp
  linarith

/-- **The Hermitian action of `𝓞_E` on a theta torus.** If the polarized period map `Y` is a theta
torus, then `𝓞_E`, with complex conjugation, acting on `V` through `Q`, the Hermitian form `H` and
the integer `β₁ = #T β - ⌊#T / 2⌋` form a Hermitian action on `V ⧸ Λ_0`: `𝓞_E` preserves `Λ_0`,
`H` is positive definite with Riemann form `E_B`, integral on `Λ_0`, multiplication by `conj c` is
adjoint to multiplication by `c` for `H`, and `conj β₁ = 1 - β₁`. -/
theorem IsThetaTorus.isHermitianAction (hx : x.IsThetaTorus) :
    IsHermitianAction x.periodLattice (x.scalarAction.comp (algebraMap (𝓞 E) E))
      x.hermitianForm D.rescaledBeta where
  map_mem c _ hl := x.scalarAction_mem_periodLattice c hl
  conj_apply u v := by
    have h1 := x.re_form_comm u (I • v)
    have h2 := x.re_form_comm (I • u) v
    have h3 := x.re_form_comm u v
    have h4 := x.re_form_comm (I • u) (I • v)
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul, I_mul_re] at h1 h2 h4
    rw [hermitianForm_apply, hermitianForm_apply, map_div₀, map_add, map_ofNat]
    congr 1
    apply Complex.ext <;> simp <;> linarith
  re_apply_self_pos hu := by
    rw [re_hermitianForm_self]
    exact mul_pos Real.pi_pos
      (ContinuousLinearMap.hasPositiveRiemannForm_iff.mp x.hasPositiveRiemannForm _ hu)
  exists_riemannForm_eq_intCast hl hm := by
    obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
      (x.latticeOver_le_dualSubmodule_periodLattice bot_le hl) hm
    exact ⟨k, by rw [← ContinuousLinearMap.riemannForm_apply, riemannForm_hermitianForm, hk]⟩
  apply_map c u v := by
    simp only [RingHom.comp_apply, hermitianForm_apply, ← map_smul (x.scalarAction _) I,
      hx.form_scalarAction]
    simp [NumberField.IsCMField.coe_star_ringOfIntegers]
  star_eq := D.conj_rescaledBeta

end TauCeti.PolarizedPeriodMap
