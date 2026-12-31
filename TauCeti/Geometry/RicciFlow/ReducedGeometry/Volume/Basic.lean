/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Reduced volume of an evolving Riemannian metric

The normalized reduced volume integrates the exponential of minus the reduced distance against
the volume of the metric at the earlier time. A point at infinite reduced distance contributes
zero. A reduced distance of minus infinity contributes infinite density. A uniform scalar
curvature lower bound on the backward slab ensures that the exponential weight is finite.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold ENNReal

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- A uniform scalar curvature lower bound ensures that the exponential reduced-distance weight
is finite, including when the time slab is invalid or the endpoints lie in different components. -/
theorem exp_neg_reducedDistance_ne_top {R : ℝ} {q : M}
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ x : M, R ≤ (g t).scalarCurvature x) :
    EReal.exp (-reducedDistance I g S T p q τ) ≠ ⊤ := by
  rw [ne_eq, EReal.exp_eq_top_iff, EReal.neg_eq_top_iff]
  exact reducedDistance_ne_bot_of_scalar_lower_bound hR

variable [LindelofSpace M]

variable (I g) in
/-- The normalized reduced volume is integrated in the metric at time `T - τ`. It vanishes
when the positive backward slab is outside the allowed time set. -/
def reducedVolume (S : Set ℝ) (T : ℝ) (p : M) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
    ∫⁻ x : WithMetric (g (T - τ)),
      EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)
        ∂riemannianVolume I (WithMetric (g (T - τ)))

/-- Reduced volume is the earlier slice integral times the dimensional normalization. -/
theorem reducedVolume_def :
    reducedVolume I g S T p τ =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric (g (T - τ)),
          EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)
            ∂riemannianVolume I (WithMetric (g (T - τ))) := by
  unfold reducedVolume
  rfl

/-- The reduced volume vanishes when the backward slab `Icc (T - τ) T` is outside the allowed
time set `S`, since every endpoint then has infinite reduced distance. -/
@[simp]
theorem reducedVolume_eq_zero_of_not_subset (h : ¬ Icc (T - τ) T ⊆ S) :
    reducedVolume I g S T p τ = 0 := by
  simp [reducedVolume, reducedDistance_eq_top_of_not_subset h]

/-- The reduced volume vanishes at nonpositive backward times. -/
@[simp]
theorem reducedVolume_eq_zero_of_nonpos (h : τ ≤ 0) :
    reducedVolume I g S T p τ = 0 := by
  simp [reducedVolume, reducedDistance_eq_top_of_nonpos h]

/-- Reduced volume depends only on the metric family on the backward time slab. -/
theorem reducedVolume_congr
    {h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hgh : EqOn g h (Icc (T - τ) T)) :
    reducedVolume I g S T p τ = reducedVolume I h S T p τ := by
  by_cases hτ : τ ≤ 0
  · simp only [reducedVolume_eq_zero_of_nonpos hτ]
  have hτ' : 0 < τ := lt_of_not_ge hτ
  have hmetric : g (T - τ) = h (T - τ) := hgh ⟨le_rfl, sub_le_self _ hτ'.le⟩
  simp only [reducedVolume_def, reducedDistance_congr hgh]
  rw [hmetric]

/-- A lower bound on reduced distance gives an upper bound on normalized reduced volume. -/
theorem reducedVolume_le_of_le_reducedDistance
    (f : WithMetric (g (T - τ)) → EReal)
    (hf : ∀ x, f x ≤ reducedDistance I g S T p x.ofWithMetric τ) :
    reducedVolume I g S T p τ ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x, EReal.exp (-f x) ∂riemannianVolume I (WithMetric (g (T - τ))) := by
  unfold reducedVolume
  exact mul_le_mul_right
    (lintegral_mono fun x ↦ EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hf x))) _

/-- An upper bound on reduced distance gives a lower bound on normalized reduced volume. -/
theorem le_reducedVolume_of_reducedDistance_le
    (f : WithMetric (g (T - τ)) → EReal)
    (hf : ∀ x, reducedDistance I g S T p x.ofWithMetric τ ≤ f x) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (∫⁻ x, EReal.exp (-f x) ∂riemannianVolume I (WithMetric (g (T - τ)))) ≤
      reducedVolume I g S T p τ := by
  unfold reducedVolume
  exact mul_le_mul_right
    (lintegral_mono fun x ↦ EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hf x))) _

end TauCeti.Manifold
