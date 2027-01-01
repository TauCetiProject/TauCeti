/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.LinearAlgebra.Orientation.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrals of alternating forms

A basis determines a real top-degree coefficient and normalized Haar measure. Their integral
changes by the orientation sign of the basis change. Relative orientation signs make it
independent of an arbitrary basis, including negative orientations in dimension zero.

The absolute value of the coefficient needs no sign: the Haar measure of a basis `b` with density
`|ω(b)|` does not depend on `b` (`Module.Basis.addHaar_withDensity_ofReal_abs_apply_eq`). This is
the density `|ω|` of a top-degree form, which may be computed in any basis.

For a measure finite on compact sets, the coefficients of the paired wedge `ω ∧ η` of two families
of alternating forms are integrable if `η` is continuous with compact support and `ω` is continuous
on the support of `η` (`ContinuousLinearMap.integrable_pairedWedge_apply`). The case of real-valued
forms is `TauCeti.integrable_wedge_apply`. For any measure it is enough that `ω` is locally
integrable on a set containing the support of `η`
(`MeasureTheory.LocallyIntegrableOn.integrable_pairedWedge_apply`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace ContinuousLinearMap

/-- For a measure finite on compact sets, the coefficient `(ω ∧ η)(v)` of the paired wedge of two
families of alternating forms is integrable when `η` is continuous with compact support and `ω` is
continuous on the support of `η`. -/
theorem integrable_pairedWedge_apply {X E F₁ F₂ F₃ : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {ω : X → E [⋀^Fin k]→L[ℝ] F₁}
    {η : X → E [⋀^Fin l]→L[ℝ] F₂} (v : Fin (k + l) → E) (hω : ContinuousOn ω (tsupport η))
    (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ ContinuousAlternatingMap.pairedWedge B B.continuous₂ (ω x) (η x) v) μ := by
  have h := (ContinuousAlternatingMap.apply ℝ E F₃ v).integrable_comp <|
    hη.integrable_clm_apply_of_continuousOn (μ := μ) hηc subset_rfl
      ((ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := k) (l := l) B).continuous
        |>.comp_continuousOn hω)
  simpa using h

end ContinuousLinearMap

open ContinuousAlternatingMap in
/-- For a measure finite on compact sets, the coefficient `(ω ∧ η)(v)` of the wedge of two families
of real-valued alternating forms is integrable when `η` is continuous with compact support and `ω`
is continuous on the support of `η`. -/
theorem TauCeti.integrable_wedge_apply {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {ω : X → E [⋀^Fin k]→L[ℝ] ℝ} {η : X → E [⋀^Fin l]→L[ℝ] ℝ}
    (v : Fin (k + l) → E) (hω : ContinuousOn ω (tsupport η)) (hη : Continuous η)
    (hηc : HasCompactSupport η) : Integrable (fun x ↦ wedge (ω x) (η x) v) μ := by
  simpa only [wedge_def] using
    (ContinuousLinearMap.mul ℝ ℝ).integrable_pairedWedge_apply v hω hη hηc

open ContinuousAlternatingMap in
/-- The coefficient `(ω ∧ η)(v)` of the paired wedge of two families of alternating forms is
integrable when `ω` is locally integrable on `s` and `η` is continuous with compact support in
`s`. -/
theorem MeasureTheory.LocallyIntegrableOn.integrable_pairedWedge_apply
    {X E F₁ F₂ F₃ : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {k l : ℕ} {μ : Measure X} {s : Set X} {ω : X → E [⋀^Fin k]→L[ℝ] F₁}
    (hω : LocallyIntegrableOn ω s μ) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {η : X → E [⋀^Fin l]→L[ℝ] F₂}
    (hη : Continuous η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ s)
    (v : Fin (k + l) → E) :
    Integrable (fun x ↦ pairedWedge B B.continuous₂ (ω x) (η x) v) μ := by
  simpa only [pairedWedgeApplyCLM_apply] using hω.integrable_clm_apply_of_hasCompactSupport
    (A := fun x ↦ pairedWedgeApplyCLM B v (η x))
    ((pairedWedgeApplyCLM B v).continuous.comp hη).continuousOn
    (hηc.comp_left (_root_.map_zero _)) ((tsupport_comp_subset (_root_.map_zero _) η).trans hηs)

namespace Module.Basis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

/-- Arbitrary basis changes transform the actual top-form coefficient integral by their
orientation sign. Positive Haar scaling and signed form coefficients are both retained. -/
theorem integral_apply_basis_change (b b' : Basis ι ℝ E) (ω : E → E [⋀^ι]→L[ℝ] ℝ) :
    (∫ x, ω x b' ∂b'.addHaar) = (b.det b' / |b.det b'|) * ∫ x, ω x b ∂b.addHaar := by
  rw [addHaar_eq_smul_of_basis b b', integral_smul_measure]
  simp_rw [ContinuousAlternatingMap.apply_eq_det_mul (b := b) (v := b')]
  rw [integral_const_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  simp only [smul_eq_mul]
  field_simp

/-- The actual integral of a top-form coefficient is invariant under an orientation-compatible
basis change. The compensating Haar normalization is essential. -/
theorem integral_apply_eq_of_orientation_eq (b b' : Basis ι ℝ E)
    (ho : b.orientation = b'.orientation) (ω : E → E [⋀^ι]→L[ℝ] ℝ) :
    (∫ x, ω x b ∂b.addHaar) = ∫ x, ω x b' ∂b'.addHaar := by
  have hd : 0 < b.det b' := (b.orientation_eq_iff_det_pos b').mp ho
  rw [integral_apply_basis_change b b' ω, abs_of_pos hd, div_self hd.ne', one_mul]

/-- The actual signed coefficient integral is independent of an arbitrary basis. The model
orientation is fixed; the relative basis sign handles both determinant signs and dimension zero. -/
theorem integral_signed_apply_eq (o : Orientation ℝ E ι) (b b' : Basis ι ℝ E)
    (ω : E → E [⋀^ι]→L[ℝ] ℝ) :
    (Orientation.signBasis o b : ℝ) * (∫ x, ω x b ∂b.addHaar) =
      (Orientation.signBasis o b' : ℝ) * (∫ x, ω x b' ∂b'.addHaar) := by
  rw [integral_apply_basis_change b b' ω, ← mul_assoc,
    Orientation.signBasis_mul_det_div_abs]

omit [DecidableEq ι] in
/-- Top-form coefficient integrability is independent of the basis and its Haar normalization. -/
theorem integrable_apply_basis_iff (b b' : Basis ι ℝ E)
    (ω : E → E [⋀^ι]→L[ℝ] ℝ) :
    Integrable (fun x ↦ ω x b') b'.addHaar ↔ Integrable (fun x ↦ ω x b) b.addHaar := by
  classical
  have hd : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  rw [addHaar_eq_smul_of_basis b b', integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hd))) ENNReal.ofReal_ne_top]
  simp_rw [ContinuousAlternatingMap.apply_eq_det_mul (b := b) (v := b')]
  exact integrable_const_mul_iff (b.isUnit_det b') _

omit [DecidableEq ι] in
/-- **The density of a top-degree form is independent of the basis.** The Haar measure of a basis
`b` with density `|ω(b)|` is the same for every basis: changing the basis multiplies the
coefficient by the determinant of the change and the Haar measure by its inverse absolute value. -/
theorem addHaar_withDensity_ofReal_abs_apply_eq (b b' : Basis ι ℝ E)
    (ω : E → E [⋀^ι]→L[ℝ] ℝ) :
    b'.addHaar.withDensity (fun x ↦ ENNReal.ofReal |ω x b'|) =
      b.addHaar.withDensity (fun x ↦ ENNReal.ofReal |ω x b|) := by
  classical
  refine addHaar_withDensity_eq_of_eq_abs_det_mul b b' fun x ↦ ?_
  rw [ContinuousAlternatingMap.apply_eq_det_mul (b := b) (v := b'), abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _)]

end Module.Basis
