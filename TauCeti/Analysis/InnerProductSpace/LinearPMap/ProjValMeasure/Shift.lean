/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# The spectral measure of a real shift

For a self-adjoint operator `A` on a complex Hilbert space and a real number `γ`, the spectral
measure of `A - γ` is the image of the spectral measure of `A` under `t ↦ t - γ`, and `f(A - γ)` is
`g(A)` for `g t = f (t - γ)`.

## Main results

* `IsSelfAdjoint.spectralPVM_subScalar`: the spectral measure of `A - γ`.
* `IsSelfAdjoint.spectralIntegral_spectralPVM_subScalar`: the Borel calculus of `A - γ`.
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- **The spectral measure of a real shift**: the spectral measure of `A - γ` is the image of that
of `A` under `t ↦ t - γ`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_subScalar (hA : IsSelfAdjoint A) (γ : ℝ) :
    (A.subScalar (γ : ℂ)).spectralPVM (hA.subScalar_ofReal γ) =
      (A.spectralPVM hA).map (fun t ↦ t - γ) (measurable_id.sub_const γ) := by
  have hS : IsSelfAdjoint (A.subScalar (γ : ℂ)) := hA.subScalar_ofReal γ
  refine ((hS.eq_spectralPVM_iff _).2 fun z hz ξ ↦ ?_).symm
  have hz' : z + γ ∈ A.continuousResolventSet :=
    hA.mem_continuousResolventSet_of_im_ne_zero (by simpa using hz.ne')
  have hmeas : Measurable fun s : ℝ ↦ (z - s)⁻¹ := by fun_prop
  have hshift : Measurable fun s : ℝ ↦ s - γ := measurable_id.sub_const γ
  rw [TauCeti.LinearPMap.resolvent_subScalar hz', hA.inner_resolvent_apply_eq_integral hz',
    ProjValMeasure.map_diag,
    integral_map hshift.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [Complex.ofReal_sub]
  congr 1
  ring

/-- The Borel calculus of a real shift: `f(A - γ)` is `g(A)` for `g t = f (t - γ)`. -/
theorem _root_.IsSelfAdjoint.spectralIntegral_spectralPVM_subScalar (hA : IsSelfAdjoint A) (γ : ℝ)
    {f : ℝ → ℂ} (hf : Measurable f) :
    ((A.subScalar (γ : ℂ)).spectralPVM (hA.subScalar_ofReal γ)).spectralIntegral f hf =
      (A.spectralPVM hA).spectralIntegral (fun t ↦ f (t - γ))
        (hf.comp (measurable_id.sub_const γ)) := by
  rw [hA.spectralPVM_subScalar γ, ProjValMeasure.spectralIntegral_map]
  rfl

end LinearPMap
