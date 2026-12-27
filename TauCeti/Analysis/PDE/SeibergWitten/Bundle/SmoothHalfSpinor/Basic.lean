/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# Regularity of functions of smooth half-spinors

Let `s` be a `Spinᶜ` structure of rank four on a vector bundle over a real charted space, with
half-spinor bundles `W^ε` (`TauCeti.SpinCStructure.halfSpinorBundle`). Smoothness of a section of
`W^ε` is measured in the charts of the associated bundle. This file collects the elementary
regularity facts about smooth sections `ψ`, `φ` of `W^ε` used when they enter integrals and
pointwise formulas: `Re⟪ψ, φ⟫` and `‖ψ‖²` are continuous, `i ψ` is smooth, and `‖ψ‖⁻²` is smooth
when `ψ` has no zeros. They follow from the smoothness of the Hermitian pairing of an associated
bundle (`ContMDiff.inner_associatedBundle`) and of fibrewise multiplication by `i`
(`contMDiff_smulIEquiv_bundle`).

## Main results

* `TauCeti.SpinCStructure.continuous_re_inner_halfSpinorBundle`: `Re⟪ψ, φ⟫` is continuous.
* `TauCeti.SpinCStructure.continuous_norm_sq_halfSpinorBundle`: `‖ψ‖²` is continuous.
* `TauCeti.SpinCStructure.contMDiff_I_smul_halfSpinorBundle`: `i ψ` is smooth.
* `TauCeti.SpinCStructure.contMDiff_inv_norm_sq_halfSpinorBundle`: `‖ψ‖⁻²` is smooth if `ψ` has
  no zeros.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  (s : SpinCStructure F E 4) {ε : ℂ}

/-- Smoothness of a section of `W^ε`. -/
local notation "Smooth[" ε "] " ψ => ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
  (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))

/-- The function `Re⟪ψ, φ⟫` of two smooth half-spinors is continuous. -/
theorem continuous_re_inner_halfSpinorBundle {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : Smooth[ε] ψ) (hφ : Smooth[ε] φ) : Continuous fun x ↦ (⟪ψ x, φ x⟫_ℂ).re :=
  Complex.continuous_re.comp (hψ.inner_associatedBundle (𝕜 := ℂ) hφ).continuous

/-- The function `‖ψ‖²` of a smooth half-spinor is continuous. -/
theorem continuous_norm_sq_halfSpinorBundle {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : Smooth[ε] ψ) : Continuous fun x ↦ ‖ψ x‖ ^ 2 :=
  (continuous_re_inner_halfSpinorBundle s hψ hψ).congr fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)

/-- Multiplication by `i` preserves smoothness of half-spinors. -/
theorem contMDiff_I_smul_halfSpinorBundle {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : Smooth[ε] ψ) : Smooth[ε] (fun y ↦ Complex.I • ψ y) := by
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
    (contMDiff_smulIEquiv_bundle (n := ∞)).clm_bundle_apply hψ

/-- The function `‖ψ‖⁻²` of a smooth half-spinor `ψ` without zeros is smooth. -/
theorem contMDiff_inv_norm_sq_halfSpinorBundle {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : Smooth[ε] ψ) (hψ₀ : ∀ y, ψ y ≠ 0) : ContMDiff IB 𝓘(ℝ) ∞ fun x ↦ (‖ψ x‖ ^ 2)⁻¹ := by
  refine ContMDiff.inv₀ ?_ fun x ↦ by simpa using hψ₀ x
  exact (Complex.reCLM.contMDiff.comp (hψ.inner_associatedBundle (𝕜 := ℂ) hψ)).congr
    fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)).symm

end TauCeti.SpinCStructure
