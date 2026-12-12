/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Path length in a Riemannian product

Each factor projection decreases the length of a differentiable curve in the product metric.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold TauCeti

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  {γ : ℝ → M × N} {a b : ℝ}

/-- Projecting a curve to the first factor decreases its extended length. -/
theorem pathELength_fst_le_prod
    (hγ : MDifferentiableOn 𝓘(ℝ) (I.prod J) γ (Ioo a b)) :
    pathELength I (Prod.fst ∘ γ) a b ≤ pathELength (I.prod J) γ a b := by
  simpa only [ENNReal.coe_one, one_mul] using
    (pathELength_comp_le_mul_of_norm_mfderiv_le (C := 1) (f := @Prod.fst M N) hγ
      (fun _ _ ↦ contMDiff_fst.mdifferentiableAt one_ne_zero)
      (fun t _ ↦ by
        simp only [NNReal.coe_one, one_mul]
        simpa only [tangentSpaceProdEquiv_apply, mfderiv_fst_apply] using
          norm_tangentSpaceProdEquiv_fst_le (γ t) _))

/-- Projecting a curve to the second factor decreases its extended length. -/
theorem pathELength_snd_le_prod
    (hγ : MDifferentiableOn 𝓘(ℝ) (I.prod J) γ (Ioo a b)) :
    pathELength J (Prod.snd ∘ γ) a b ≤ pathELength (I.prod J) γ a b := by
  simpa only [ENNReal.coe_one, one_mul] using
    (pathELength_comp_le_mul_of_norm_mfderiv_le (C := 1) (f := @Prod.snd M N) hγ
      (fun _ _ ↦ contMDiff_snd.mdifferentiableAt one_ne_zero)
      (fun t _ ↦ by
        simp only [NNReal.coe_one, one_mul]
        simpa only [tangentSpaceProdEquiv_apply, mfderiv_snd_apply] using
          norm_tangentSpaceProdEquiv_snd_le (γ t) _))

end TauCeti.Manifold
