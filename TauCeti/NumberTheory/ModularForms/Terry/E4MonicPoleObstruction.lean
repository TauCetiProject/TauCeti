/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The pole obstruction for the monic first-order equation of `E₄`

The weight-four Eisenstein series vanishes at `ρ`, whereas `E₆` does not.  The latter fact is
proved from Ramanujan's first-order system and uniqueness for complex linear systems, using the
cusp limit of `E₄`.  Consequently the coefficient forced by a monic first-order equation for
`E₄` is meromorphic with a simple pole at `ρ`.
-/

public section

noncomputable section

open UpperHalfPlane ModularGroup MatrixGroups Matrix.SpecialLinearGroup
open Filter Set Complex
open Derivative EisensteinSeries
open scoped Manifold

namespace TauCeti

private abbrev C : ℂ := 2 * Real.pi * I

private def e2c : ℂ → ℂ := E2 ∘ ofComplex
private def e4c : ℂ → ℂ := ModularForm.E₄ ∘ ofComplex
private def e6c : ℂ → ℂ := ModularForm.E₆ ∘ ofComplex

private def ramanujanVector (z : ℂ) : ℂ × ℂ := (e4c z, e6c z)

private def ramanujanMatrix (z : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  let p := ContinuousLinearMap.fst ℂ ℂ ℂ
  let q := ContinuousLinearMap.snd ℂ ℂ ℂ
  let l := ContinuousLinearMap.inl ℂ ℂ ℂ
  let r := ContinuousLinearMap.inr ℂ ℂ ℂ
  (C * 3⁻¹ * e2c z) • l.comp p + (-C * 3⁻¹) • l.comp q +
    (-C * 2⁻¹ * e4c z) • r.comp p + (C * 2⁻¹ * e2c z) • r.comp q

private lemma hasDerivAt_comp_ofComplex (f : ℍ → ℂ) (hf : MDiff f) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (f ∘ ofComplex) (C * D f (ofComplex z)) z := by
  have h := (UpperHalfPlane.analyticAt_comp_ofComplex hf hz).differentiableAt.hasDerivAt
  convert h using 1
  simp only [C, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma hasDerivAt_ramanujanVector {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt ramanujanVector (ramanujanMatrix z (ramanujanVector z)) z := by
  have h4 := hasDerivAt_comp_ofComplex (ModularForm.E₄ : ℍ → ℂ) ModularForm.E₄.holo' hz
  have h6 := hasDerivAt_comp_ofComplex (ModularForm.E₆ : ℍ → ℂ) ModularForm.E₆.holo' hz
  refine (HasDerivAt.prodMk h4 h6).congr_deriv ?_
  rw [congrFun normalizedDerivOfComplex_E₄ (ofComplex z),
    congrFun normalizedDerivOfComplex_E₆ (ofComplex z)]
  simp [ramanujanMatrix, ramanujanVector, e2c, e4c, e6c,
    ofComplex_apply_of_im_pos hz]
  constructor <;> ring

private lemma differentiableOn_ramanujanVector :
    DifferentiableOn ℂ ramanujanVector upperHalfPlaneSet := by
  intro z hz
  exact (hasDerivAt_ramanujanVector hz).differentiableAt.differentiableWithinAt

private lemma analyticAt_ramanujanMatrix {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ ramanujanMatrix z := by
  have h2 := UpperHalfPlane.analyticAt_comp_ofComplex E2_mdifferentiable hz
  have h4 := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' hz
  let p := ContinuousLinearMap.fst ℂ ℂ ℂ
  let q := ContinuousLinearMap.snd ℂ ℂ ℂ
  let l := ContinuousLinearMap.inl ℂ ℂ ℂ
  let r := ContinuousLinearMap.inr ℂ ℂ ℂ
  change AnalyticAt ℂ (fun w : ℂ ↦
    (C * 3⁻¹ * e2c w) • l.comp p + (-C * 3⁻¹) • l.comp q +
      (-C * 2⁻¹ * e4c w) • r.comp p + (C * 2⁻¹ * e2c w) • r.comp q) z
  have hc2 : AnalyticAt ℂ (fun w : ℂ ↦ C * 3⁻¹ * e2c w) z := analyticAt_const.mul h2
  have hc4 : AnalyticAt ℂ (fun w : ℂ ↦ -C * 2⁻¹ * e4c w) z := analyticAt_const.mul h4
  have ht1 : AnalyticAt ℂ (fun w : ℂ ↦ (C * 3⁻¹ * e2c w) • l.comp p) z :=
    hc2.smul analyticAt_const
  have ht2 : AnalyticAt ℂ (fun _ : ℂ ↦ (-C * 3⁻¹) • l.comp q) z := analyticAt_const
  have ht3 : AnalyticAt ℂ (fun w : ℂ ↦ (-C * 2⁻¹ * e4c w) • r.comp p) z :=
    hc4.smul analyticAt_const
  have ht4 : AnalyticAt ℂ (fun w : ℂ ↦ (C * 2⁻¹ * e2c w) • r.comp q) z := by
    exact (analyticAt_const.mul h2).smul analyticAt_const
  exact ((ht1.add ht2).add ht3).add ht4

private lemma isPreconnected_upperHalfPlaneSet : IsPreconnected upperHalfPlaneSet := by
  exact (convex_halfSpace_im_gt 0).isPreconnected

/-- The weight-four Eisenstein series vanishes at the elliptic point `ρ`. -/
theorem E₄_apply_ρ_eq_zero : ModularForm.E₄ ρ = 0 := by
  exact ModularForm.apply_ρ_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S * T, rfl⟩
    ModularForm.E₄ (by norm_num)

/-- `E₄` and `E₆` cannot vanish together; in particular `E₆(ρ) ≠ 0`.

The proof uses the Ramanujan system and uniqueness against the zero solution on the connected
upper half-plane.  If both initial values vanished, `E₄` would vanish identically, contradicting
its native cusp limit `E₄ → 1`. -/
theorem E₆_apply_ρ_ne_zero : ModularForm.E₆ ρ ≠ 0 := by
  intro h6
  have hρ : (ρ : ℂ) ∈ upperHalfPlaneSet := ρ.im_pos
  have hode : ∀ᶠ z in nhds (ρ : ℂ),
      HasDerivAt ramanujanVector (ramanujanMatrix z (ramanujanVector z) + 0) z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hρ] with z hz
    simpa using hasDerivAt_ramanujanVector hz
  have hzero : ∀ᶠ z in nhds (ρ : ℂ),
      HasDerivAt (fun _ : ℂ ↦ (0 : ℂ × ℂ))
        (ramanujanMatrix z ((fun _ : ℂ ↦ (0 : ℂ × ℂ)) z) + 0) z := by
    filter_upwards
    intro z
    simpa using (hasDerivAt_const (x := z) (c := (0 : ℂ × ℂ)))
  have hinit : ramanujanVector (ρ : ℂ) = 0 := by
    ext <;> simp [ramanujanVector, e4c, e6c, ofComplex_apply, E₄_apply_ρ_eq_zero, h6]
  have heq := eqOn_of_hasDerivAt_clm_apply_add isOpen_upperHalfPlaneSet
    isPreconnected_upperHalfPlaneSet hρ (analyticAt_ramanujanMatrix hρ)
    differentiableOn_ramanujanVector (differentiableOn_const (c := (0 : ℂ × ℂ))) hode hzero hinit
  have hE4 : (ModularForm.E₄ : ℍ → ℂ) = 0 := by
    funext z
    have hz := heq z.coe_im_pos
    simpa [ramanujanVector, e4c, ofComplex_apply] using congrArg Prod.fst hz
  have hlim : Tendsto (0 : ℍ → ℂ) atImInfty (nhds 1) := hE4 ▸ tendsto_E_atImInfty
  have hzero : Tendsto (0 : ℍ → ℂ) atImInfty (nhds 0) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hzero hlim)

/-- The complex extension of `E₄` has a simple zero at the elliptic point `ρ`. -/
theorem E₄_comp_ofComplex_analyticOrderAt_ρ :
    analyticOrderAt (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) (ρ : ℂ) = 1 := by
  have han := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' ρ.im_pos
  apply han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp [ofComplex_apply, E₄_apply_ρ_eq_zero]
  · have hd := hasDerivAt_comp_ofComplex
      (ModularForm.E₄.toSlashInvariantForm : ℍ → ℂ) ModularForm.E₄.holo' ρ.im_pos
    rw [hd.deriv]
    have hD : D (ModularForm.E₄.toSlashInvariantForm : ℍ → ℂ) ρ =
        3⁻¹ * (E2 ρ * ModularForm.E₄ ρ - ModularForm.E₆ ρ) := by
      change D (ModularForm.E₄ : ℍ → ℂ) ρ = _
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply] using
        congrFun normalizedDerivOfComplex_E₄ ρ
    rw [ofComplex_apply, hD]
    simp [C, E₄_apply_ρ_eq_zero, E₆_apply_ρ_ne_zero]

/-- The coefficient forced by the monic first-order equation of `E₄` has a simple pole at `ρ`. -/
theorem E₆_div_three_mul_E₄_meromorphicOrderAt_ρ :
    meromorphicOrderAt
      (fun z : ℂ ↦ (ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) z /
        (3 * (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) z)) (ρ : ℂ) = -1 := by
  have h4 := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' ρ.im_pos
  have h6 := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₆.holo' ρ.im_pos
  have h4ord : meromorphicOrderAt
      (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) (ρ : ℂ) = 1 := by
    rw [h4.meromorphicOrderAt_eq, E₄_comp_ofComplex_analyticOrderAt_ρ]
    simp
  have h6ord : meromorphicOrderAt
      (ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) (ρ : ℂ) = 0 := by
    rw [h6.meromorphicOrderAt_eq, h6.analyticOrderAt_eq_zero.mpr]
    · simp
    · simpa [ofComplex_apply] using E₆_apply_ρ_ne_zero
  let den : ℂ → ℂ := fun z ↦ 3 * (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) z
  have hden : AnalyticAt ℂ den (ρ : ℂ) := analyticAt_const.mul h4
  have hdenord : meromorphicOrderAt den (ρ : ℂ) = 1 := by
    rw [hden.meromorphicOrderAt_eq]
    have hdenzero : den (ρ : ℂ) = 0 := by
      simp [den, ofComplex_apply, E₄_apply_ρ_eq_zero]
    have hdenderiv : deriv den (ρ : ℂ) ≠ 0 := by
      unfold den
      rw [deriv_const_mul_field]
      exact mul_ne_zero (by norm_num) (by
        have hd :=
          hasDerivAt_comp_ofComplex (ModularForm.E₄.toSlashInvariantForm : ℍ → ℂ)
            ModularForm.E₄.holo' ρ.im_pos
        rw [hd.deriv]
        have hD : D (ModularForm.E₄.toSlashInvariantForm : ℍ → ℂ) ρ =
            3⁻¹ * (E2 ρ * ModularForm.E₄ ρ - ModularForm.E₆ ρ) := by
          change D (ModularForm.E₄ : ℍ → ℂ) ρ = _
          simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply] using
            congrFun normalizedDerivOfComplex_E₄ ρ
        rw [ofComplex_apply, hD]
        simp [C, E₄_apply_ρ_eq_zero, E₆_apply_ρ_ne_zero])
    rw [hden.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hdenzero hdenderiv]
    simp
  have hdiv := meromorphicOrderAt_div h6.meromorphicAt hden.meromorphicAt
  change meromorphicOrderAt
    ((ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) / den) (ρ : ℂ) = -1
  rw [hdiv, h6ord, hdenord]
  norm_num

/-- On the regular locus of `E₄`, a monic first-order equation forces its coefficient to be
`E₆ / (3 E₄)`. -/
theorem coefficient_eq_E₆_div_three_mul_E₄ {b : ℍ → ℂ} {z : ℍ}
    (hz : ModularForm.E₄ z ≠ 0)
    (h : serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0) :
    b z = ModularForm.E₆ z / (3 * ModularForm.E₄ z) := by
  have hram := congrFun serreDerivative_E₄ z
  simp only [Pi.smul_apply, smul_eq_mul] at hram
  rw [hram] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
  linear_combination 3 * h

/-- The forced meromorphic coefficient gives the genuine equation away from the zeros of `E₄`. -/
theorem E₄_punctured_monic_equation {z : ℍ} (hz : ModularForm.E₄ z ≠ 0) :
    serreDerivative 4 ModularForm.E₄ z +
      (ModularForm.E₆ z / (3 * ModularForm.E₄ z)) * ModularForm.E₄ z = 0 := by
  rw [congrFun serreDerivative_E₄ z]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- No globally defined coefficient can annihilate `E₄` in a monic first-order equation.
In particular, no holomorphic coefficient can do so. -/
theorem not_exists_global_E₄_monic_coefficient :
    ¬ ∃ b : ℍ → ℂ, ∀ z : ℍ,
      serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0 := by
  rintro ⟨b, hb⟩
  have h := hb ρ
  rw [congrFun serreDerivative_E₄ ρ] at h
  simp only [Pi.smul_apply, smul_eq_mul, E₄_apply_ρ_eq_zero, mul_zero, add_zero] at h
  exact E₆_apply_ρ_ne_zero (by
    apply (mul_eq_zero.mp h).resolve_left
    norm_num)

/-- The discriminant is the unobstructed positive control: its native Serre derivative vanishes
and it has no zero in the upper half-plane. -/
theorem discriminant_monic_positive_control (z : ℍ) :
    serreDerivative 12 ModularForm.discriminant z = 0 ∧ ModularForm.discriminant z ≠ 0 := by
  exact ⟨congrFun ModularForm.serreDerivative_discriminant z,
    ModularForm.discriminant_ne_zero z⟩

end TauCeti
