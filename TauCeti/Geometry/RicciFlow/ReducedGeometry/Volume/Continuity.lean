/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Continuity
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family

/-!
# Continuity of reduced volume on a positive compact slab

The exponential of minus the reduced distance is jointly continuous. The integral against the
evolving volume is continuous, with zero contribution from points at infinite reduced distance.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T A : ℝ}

/-- The exponential weight of the reduced distance is measurable on the manifold carrying the
metric at time `T - τ`. On an invalid slab the weight is identically zero. -/
theorem measurable_exp_neg_reducedDistance {τ : ℝ}
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (p : M) :
    Measurable (fun x : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)) := by
  by_cases h : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · have hc : Continuous (fun x : WithMetric (g (T - τ)) ↦
        reducedDistance I g S T p x.ofWithMetric τ) :=
      (continuousOn_reducedDistance (A := τ) hg hR h.2 p).comp_continuous
        (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
        (fun _ ↦ ⟨mem_univ _, h.1, le_rfl⟩)
    exact hc.neg.measurable.ereal_exp
  · simp only [reducedDistance_eq_top_of_invalid_slab h, EReal.neg_top, EReal.exp_bot]
    exact measurable_const

/-- For a smooth metric family on `[T - A, T] ⊆ S` on a compact boundaryless manifold,
the normalized reduced volume is continuous in backward time `τ ∈ (0, A]`. -/
theorem continuousOn_reducedVolume (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T))
    (hS : Icc (T - A) T ⊆ S) (p : M) : ContinuousOn (reducedVolume I g S T p) (Ioc 0 A) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let J := Ico (T - A) T
  let u (t : ℝ) (x : M) := (EReal.exp (-reducedDistance I g S T p x (T - t))).toReal
  have hback : MapsTo (fun t ↦ T - t) J (Ioc 0 A) := fun t ht ↦
    ⟨sub_pos.2 ht.2, sub_le_comm.mp ht.1⟩
  have hforward : MapsTo (fun τ ↦ T - τ) (Ioc 0 A) J := fun τ hτ ↦
    ⟨sub_le_sub_left hτ.2 T, sub_lt_self _ hτ.1⟩
  obtain ⟨K, _, hK⟩ := hg.exists_uniform_scalarCurvature_bound isCompact_univ
  have hfinite (q : M) {τ : ℝ} (hτ : τ ∈ Ioc 0 A) :
      EReal.exp (-reducedDistance I g S T p q τ) ≠ ⊤ :=
    exp_neg_reducedDistance_ne_top fun t ht x ↦
      (abs_le.mp (hK t (Icc_subset_Icc_left (sub_le_sub_left hτ.2 T) ht) x (mem_univ x))).1
  have htime : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have hL := (continuousOn_reducedDistance hg.isContinuousMetricFamilyOn
    (continuousOn_scalarCurvature_Icc g hg) hS p).comp
    (continuous_snd.prodMk (htime.comp continuous_fst)).continuousOn
    (show MapsTo (fun z : ℝ × M ↦ (z.2, T - z.1)) (J ×ˢ univ) (univ ×ˢ Ioc 0 A) from
      fun _ hz ↦ ⟨hz.2, hback hz.1⟩)
  have hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ) :=
    ENNReal.continuousOn_toReal.comp (ENNReal.continuous_exp.comp_continuousOn hL.neg)
      (fun z hz ↦ hfinite z.2 (hback hz.1))
  have hInt := (hg.mono Ico_subset_Icc_self).continuousOn_setIntegral_riemannianVolume
    (u := u) MeasurableSet.univ isCompact_univ MeasurableSet.univ subset_rfl hu
  let F (τ : ℝ) (x : WithMetric (g (T - τ))) :=
    (EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)).toReal
  have hInt' : ContinuousOn (fun τ ↦ ∫ x, F τ x ∂riemannianVolume I (WithMetric (g (T - τ))))
      (Ioc 0 A) := by
    simpa only [Function.comp_def, preimage_univ, setIntegral_univ, u, F, sub_sub_cancel] using
      hInt.comp htime.continuousOn hforward
  let W (τ : ℝ) := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hW : ContinuousOn W (Ioc 0 A) := by
    intro τ hτ
    have hpos : 0 < 4 * Real.pi * τ := by have := hτ.1; positivity
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).comp
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  refine (ENNReal.continuous_ofReal.comp_continuousOn (hW.mul hInt')).congr fun τ hτ ↦ ?_
  have hF : Continuous (F τ) := by
    simpa only [Function.comp_def, Function.uncurry, u, F, sub_sub_cancel] using
      hu.comp_continuous (continuous_const.prodMk WithMetric.continuous_ofWithMetric)
        (fun x : WithMetric (g (T - τ)) ↦ ⟨hforward hτ, mem_univ x.ofWithMetric⟩)
  have hW₀ : 0 ≤ W τ := by dsimp [W]; have := hτ.1; positivity
  simp only [reducedVolume_def, Function.comp_apply, Pi.mul_apply]
  rw [ENNReal.ofReal_mul hW₀]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun x ↦
    (ENNReal.ofReal_toReal (hfinite x.ofWithMetric hτ)).symm

end TauCeti.Manifold
