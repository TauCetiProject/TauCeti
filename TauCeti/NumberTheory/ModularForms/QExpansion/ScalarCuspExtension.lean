/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Scalar cusp descent and removable extension

This packages the native arbitrary-positive-width q-coordinate API into the exact
scalar supplier consumed by accepted Roadmap4974 section 3.1.  It deliberately
does not state a vector-valued removable-singularity theorem or any quotient
compactification result.
-/

open Complex Filter Function
open scoped Real Topology Manifold

public noncomputable section

namespace TauCeti.NumberTheory.ModularForms

open UpperHalfPlane

/-- A bounded holomorphic scalar function on the upper half-plane with positive
real period descends to the open unit q-disc, extends holomorphically at the
cusp, tends there to its extension value, and is the unique such extension with
that cusp value. -/
theorem exists_scalarCuspExtension
    {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ UpperHalfPlane.ofComplex) h)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    ∃ F : ℂ → ℂ,
      F = UpperHalfPlane.cuspFunction h f ∧
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      AnalyticAt ℂ F 0 ∧
      (∀ τ : ℍ, F (Periodic.qParam h τ) = f τ) ∧
      F 0 = UpperHalfPlane.valueAtInfty f ∧
      Tendsto f atImInfty (𝓝 (F 0)) ∧
      ∀ G : ℂ → ℂ,
        DifferentiableOn ℂ G (Metric.ball 0 1) →
        (∀ τ : ℍ, G (Periodic.qParam h τ) = f τ) →
        G 0 = UpperHalfPlane.valueAtInfty f →
        Set.EqOn G F (Metric.ball 0 1) := by
  let F := UpperHalfPlane.cuspFunction h f
  have hFdiff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball hh hfper hfhol hfbdd
  have hFanalytic : AnalyticAt ℂ F 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hh hfper hfhol hfbdd
  have hFeq : ∀ τ : ℍ, F (Periodic.qParam h τ) = f τ := fun τ ↦
    UpperHalfPlane.eq_cuspFunction τ hh.ne' hfper
  have hFzero : F 0 = UpperHalfPlane.valueAtInfty f :=
    UpperHalfPlane.cuspFunction_apply_zero hh hFanalytic hfper
  have hFtendsto : Tendsto f atImInfty (𝓝 (F 0)) := by
    have hcomp : (F ∘ fun τ : ℍ ↦ Periodic.qParam h τ) = f := funext hFeq
    simpa only [hcomp] using
      hFanalytic.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hh)
  refine ⟨F, rfl, hFdiff, hFanalytic, hFeq, hFzero, hFtendsto, ?_⟩
  intro G _hGdiff hGeq hGzero q hqball
  rcases eq_or_ne q 0 with rfl | hq
  · exact hGzero.trans hFzero.symm
  · have hqnorm : ‖q‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hqball
    let τ : ℍ :=
      ⟨Periodic.invQParam h q,
        Periodic.im_invQParam_pos_of_norm_lt_one hh hqnorm hq⟩
    have hqτ : Periodic.qParam h (τ : ℂ) = q :=
      Periodic.qParam_right_inv hh.ne' hq
    calc
      G q = G (Periodic.qParam h τ) := by rw [hqτ]
      _ = f τ := hGeq τ
      _ = F (Periodic.qParam h τ) := (hFeq τ).symm
      _ = F q := by rw [hqτ]

end TauCeti.NumberTheory.ModularForms
