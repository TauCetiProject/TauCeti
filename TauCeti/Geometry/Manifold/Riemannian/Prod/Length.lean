/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Path length in a Riemannian product

Each factor projection decreases the length of a differentiable curve in the product metric.
The sum of the squared lengths of the projections is bounded by the squared product length.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold MeasureTheory Set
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

/-- In a product metric the squared speed is the sum of the squared factor speeds. -/
theorem norm_curveVelocityWithin_prod_sq {α : ℝ → M} {β : ℝ → N} {s : Set ℝ} {t : ℝ}
    (hα : MDifferentiableWithinAt 𝓘(ℝ) I α s t)
    (hβ : MDifferentiableWithinAt 𝓘(ℝ) J β s t) :
    ‖curveVelocityWithin (I.prod J) (fun r ↦ (α r, β r)) s t‖ ^ 2 =
      ‖curveVelocityWithin I α s t‖ ^ 2 + ‖curveVelocityWithin J β s t‖ ^ 2 := by
  rw [← (tangentSpaceProdLinearIsometryEquiv (α t, β t)).norm_map,
    tangentSpaceProdLinearIsometryEquiv_apply,
    tangentSpaceProdEquiv_curveVelocityWithin (hα.prodMk hβ), WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Function.comp_def]

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- The sum of the squared lengths of the two projected curves is at most the squared
length of the product curve. -/
theorem pathELength_prod_sq_ge {α : ℝ → M} {β : ℝ → N}
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Icc a b))
    (hβ : ContMDiffOn 𝓘(ℝ) J 1 β (Icc a b)) :
    pathELength I α a b ^ 2 + pathELength J β a b ^ 2 ≤
      pathELength (I.prod J) (fun t ↦ (α t, β t)) a b ^ 2 := by
  by_cases hab : a < b
  swap
  · simp [pathELength_eq_zero_of_le (I := I) (le_of_not_gt hab),
      pathELength_eq_zero_of_le (I := J) (le_of_not_gt hab)]
  let f (t : ℝ) := WithLp.toLp 2
    (‖curveVelocityWithin I α (Icc a b) t‖, ‖curveVelocityWithin J β (Icc a b) t‖)
  have hU := (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hf : ContinuousOn f (Icc a b) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp_continuousOn
      ((hα.continuousOn_norm_curveVelocityWithin hU).prodMk
        (hβ.continuousOn_norm_curveVelocityWithin hU))
  have hfint : IntegrableOn f (Ioo a b) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hnorm (t : ℝ) (ht : t ∈ Icc a b) :
      ‖f t‖ = ‖curveVelocityWithin (I.prod J) (fun r ↦ (α r, β r)) (Icc a b) t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, norm_curveVelocityWithin_prod_sq
      (hα.mdifferentiableOn one_ne_zero t ht) (hβ.mdifferentiableOn one_ne_zero t ht)]
    simp [f]
  have hbound := norm_integral_le_integral_norm (μ := volume.restrict (Ioo a b)) f
  have hnonneg (g : ℝ → ℝ) (hg : ∀ t ∈ Icc a b, 0 ≤ g t) :
      0 ≤ ∫ t in Ioo a b, g t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hg t (Ioo_subset_Icc_self ht)
  have hfst : (∫ t in Ioo a b, f t).fst = ∫ t in Ioo a b,
      ‖curveVelocityWithin I α (Icc a b) t‖ := by
    simpa only [f, WithLp.fstL_apply, WithLp.toLp_fst] using
      ((WithLp.fstL 2 ℝ ℝ ℝ).integral_comp_comm hfint).symm
  have hsnd : (∫ t in Ioo a b, f t).snd = ∫ t in Ioo a b,
      ‖curveVelocityWithin J β (Icc a b) t‖ := by
    simpa only [f, WithLp.sndL_apply, WithLp.toLp_snd] using
      ((WithLp.sndL 2 ℝ ℝ ℝ).integral_comp_comm hfint).symm
  rw [hα.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl,
    hβ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl,
    (hα.prodMk hβ).pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rw [← ENNReal.ofReal_pow (hnonneg _ fun _ _ ↦ norm_nonneg _) 2,
    ← ENNReal.ofReal_pow (hnonneg _ fun _ _ ↦ norm_nonneg _) 2,
    ← ENNReal.ofReal_pow (hnonneg _ fun _ _ ↦ norm_nonneg _) 2,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd] at hsq
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hnorm t (Ioo_subset_Icc_self ht)] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

end TauCeti.Manifold
