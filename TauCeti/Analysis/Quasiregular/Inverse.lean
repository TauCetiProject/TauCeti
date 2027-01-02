/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import TauCeti.Analysis.Quasiregular.Beltrami

/-!
# The converse: `1`-quasiregular `C¹` maps are holomorphic

A real-`C¹` map on an open subset of `ℂ` which is `1`-quasiregular is complex differentiable
there. Indeed, `1`-quasiregularity forces the conjugate Wirtinger derivative to vanish almost
everywhere; it is continuous for a `C¹` map, hence vanishes everywhere on the open domain.
Vanishing of `conjWirtingerDeriv f x 1` then characterizes complex differentiability of a
real-differentiable map.

## Main result

* `TauCeti.IsQuasiregularOn.differentiableOn_of_one`: a `C¹` `1`-quasiregular map on an open subset
  of `ℂ` is holomorphic.
-/

public section

noncomputable section

open Complex MeasureTheory Set TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The converse direction:** a `C¹` map on an open subset of `ℂ` which is `1`-quasiregular is
complex differentiable there. -/
theorem IsQuasiregularOn.differentiableOn_of_one {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hf : IsQuasiregularOn 1 Ω f) (hcont : ContDiffOn ℝ 1 f Ω) :
    DifferentiableOn ℂ f Ω := by
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) (Ω : Set ℂ) :=
    hcont.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hfderiv_loc : LocallyIntegrableOn (fderiv ℝ f) Ω volume :=
    hfderiv_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hfreal : DifferentiableOn ℝ f (Ω : Set ℂ) := hcont.differentiableOn (by norm_num)
  have hDf : HasWeakFDerivOn volume Ω f (fderiv ℝ f) :=
    hasWeakFDerivOn_of_differentiableOn hfderiv_loc
      (fun x hx => hfreal.differentiableAt (Ω.isOpen.mem_nhds hx))
  have hconj_eq : ∀ x : ℂ, (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ).conjCoeff =
      conjWirtingerDeriv f x 1 := by
    intro x
    rw [LinearMap.conjCoeff_def, conjWirtingerDeriv_apply]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hzero_ae : (fun x : ℂ => conjWirtingerDeriv f x 1) =ᵐ[volume.restrict (Ω : Set ℂ)] 0 := by
    filter_upwards [hf.ae_norm_conjCoeff_le hDf] with x hx
    rw [hconj_eq x] at hx
    have hle : ‖conjWirtingerDeriv f x 1‖ ≤ 0 := by
      simpa using hx
    exact norm_le_zero_iff.mp hle
  have hg : ContinuousOn (fun x : ℂ => conjWirtingerDeriv f x 1) (Ω : Set ℂ) := by
    have h1 : ContinuousOn (fun x : ℂ => (fderiv ℝ f x) 1) (Ω : Set ℂ) :=
      hfderiv_cont.clm_apply continuousOn_const
    have hI : ContinuousOn (fun x : ℂ => (fderiv ℝ f x) I) (Ω : Set ℂ) :=
      hfderiv_cont.clm_apply continuousOn_const
    have hsum : ContinuousOn
        (fun x : ℂ => (fderiv ℝ f x) 1 + I • (fderiv ℝ f x) I) (Ω : Set ℂ) :=
      h1.add (hI.const_smul I)
    refine (hsum.const_smul ((2 : ℂ)⁻¹)).congr ?_
    intro x _
    simp [conjWirtingerDeriv_apply, smul_eq_mul]
  have hzero : EqOn (fun x : ℂ => conjWirtingerDeriv f x 1) 0 (Ω : Set ℂ) :=
    Measure.eqOn_open_of_ae_eq hzero_ae Ω.isOpen hg continuousOn_const
  intro x hx
  have hxreal : DifferentiableAt ℝ f x := hfreal.differentiableAt (Ω.isOpen.mem_nhds hx)
  exact ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hxreal).2
    (by simpa using hzero hx)).differentiableWithinAt

end TauCeti

end

end
