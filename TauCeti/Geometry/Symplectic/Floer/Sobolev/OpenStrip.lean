/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Topology.Algebra.Order.Floor

/-!
# The Sobolev realization on maps supported in the open strip

The open strip `ℝ × (0, 1)` is a fundamental domain of the cylinder `ℝ × S¹`, up to a null set. A
map `ξ` with compact support in it extends to the cylinder by periodization, so `D_u ξ` lies in the
range of the Sobolev realization `TauCeti.SymplecticForm.floerSobolevOperator` of the linearized
Floer operator (`TauCeti.SymplecticForm.exists_floerSobolevOperator_ae_eq_floerLinearization`). So a
covector field that annihilates the range of the realization is a weak solution of the adjoint
equation on the open strip
(`TauCeti.SymplecticForm.integral_floerLinearization_eq_zero_of_ae_eq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The realization on maps supported in the open strip.** For a smooth map `ξ` with compact
support in the open strip `ℝ × (0, 1)`, `D_u ξ` lies in the range of the Sobolev realization of the
linearized Floer operator on `W^{1,p}(ℝ × S¹, V)`, when the coefficients of `D_u` are essentially
bounded on the cylinder. The preimage found in the proof is the periodization of `ξ`. -/
theorem exists_floerSobolevOperator_ae_eq_floerLinearization
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ)
    (hξc : HasCompactSupport ξ) (hξΩ : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1) :
    ∃ x, ω.floerSobolevOperator p J Ks Kt u x =ᵐ[stripMeasure]
      ω.floerLinearization J Ks Kt u ξ := by
  -- The periodization of `ξ` is a test section of the cylinder, agreeing with `ξ` near every point
  -- of the open strip, which carries the strip measure.
  set ξp : testSection V := ⟨_, comp_fract_mem_testSection hξ hξc hξΩ⟩
  refine ⟨⟨jetLp p (testSection V) ξp, jetLp_mem_jetClosure ξp⟩, ?_⟩
  filter_upwards [floerSobolevOperator_jetLp_ae_eq ω (p := p) hM ξp, ae_mem_openStrip]
    with z hz hzΩ
  rw [hz, ω.floerLinearization_congr_of_eventuallyEq J Ks Kt u
    (apply_fract_snd_eventuallyEq_self hzΩ.2)]

/-- **Annihilating the linearized operator.** A covector field `η` on the strip annihilating a
representative `g` of `D_u ξ`, `∫ η g = 0`, for a map `ξ` supported in the open strip
`ℝ × (0, 1)`, annihilates `D_u ξ` integrated over the plane. -/
theorem integral_floerLinearization_eq_zero_of_ae_eq {η : ℝ × ℝ → V →L[ℝ] ℝ}
    {ξ g : ℝ × ℝ → V} (hξΩ : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    (hg : g =ᵐ[stripMeasure] ω.floerLinearization J Ks Kt u ξ)
    (hη : ∫ z, η z (g z) ∂stripMeasure = 0) :
    ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0 := by
  -- Off the open strip, which carries the strip measure, `D_u ξ` vanishes.
  rwa [integral_congr_ae (hg.mono fun z hz ↦ by rw [hz]), stripMeasure_eq_restrict_univ_prod_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [ω.floerLinearization_of_notMem_tsupport J Ks Kt u fun h ↦ hz (hξΩ h), map_zero]] at hη

end TauCeti.SymplecticForm
