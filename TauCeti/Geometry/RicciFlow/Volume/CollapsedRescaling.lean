/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Ratio

/-!
# Normalizing collapsing balls in ancient Ricci flows

If terminal balls of fixed radius have volumes tending to zero, smaller balls
at the same centers attain a prescribed positive volume ratio below the Euclidean
ratio eventually along the filter. Rescaling these balls to unit radius fixes their volume
and sends the terminal scalar curvature at the centers to zero when it was normalized to one.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.66.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {A : Type*} {M : A → Type*}
  [∀ a, TopologicalSpace (M a)] [∀ a, ChartedSpace H (M a)] [∀ a, IsManifold I ∞ (M a)]
  [∀ a, T3Space (M a)] [∀ a, PreconnectedSpace (M a)] [∀ a, LindelofSpace (M a)]

/-- Collapsing fixed-radius terminal balls in scalar-normalized ancient flows admit a
secondary parabolic rescaling. Eventually along `l`, the selected radii are below `r` and the
rescaled unit balls have volume `c`. The radii and terminal base scalar curvatures tend to zero,
and every rescaled flow remains ancient and retains its all-scale noncollapse bound. -/
theorem exists_parabolicRescale_of_terminal_volume_tendsto_zero {l : Filter A}
    (g : ∀ a, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M a → Type _))
    (b : A → ℝ) (p : ∀ a, M a) {r : ℝ} (hr : 0 < r) {c κ : ℝ≥0∞} (hc : 0 < c)
    (hce : c < unitBallVolume (Module.finrank ℝ E))
    (hflow : ∀ a, IsRicciFlowOn (g a) (Iic (b a)))
    (hκ : ∀ a, IsKappaNoncollapsedOn (g a) (Iic (b a)) κ ∞)
    (hscalar : ∀ a, (g a (b a)).scalarCurvature (p a) = 1)
    (hcomplete : ∀ a, letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g a (b a)))
      CompleteSpace (WithMetric (g a (b a))))
    (hvolume : Tendsto (fun a ↦
      letI : EMetricSpace (WithMetric (g a (b a))) := .ofRiemannianMetric I _
      riemannianVolume I _ (Metric.eball (toWithMetric (g a (b a)) (p a)) (ENNReal.ofReal r)))
      l (𝓝 0)) :
    ∃ (ρ : A → ℝ) (hρ : ∀ a, 0 < ρ a),
      let G a := parabolicRescale (g a) (b a) (sq_pos_of_pos (inv_pos.mpr (hρ a)))
      Tendsto ρ l (𝓝 0) ∧ Tendsto (fun a ↦ (G a 0).scalarCurvature (p a)) l (𝓝 0) ∧
      (∀ a, IsRicciFlowOn (G a) (Iic 0) ∧ IsKappaNoncollapsedOn (G a) (Iic 0) κ ∞) ∧
      ∀ᶠ a in l,
        letI : EMetricSpace (WithMetric (G a 0)) := .ofRiemannianMetric I _
        ρ a < r ∧ riemannianVolume I _ (Metric.eball (toWithMetric (G a 0) (p a)) 1) = c := by
  obtain ⟨ρ, hρ, hlim, hvol⟩ := exists_riemannianVolume_eball_eq_mul_pow_of_tendsto_zero
    (fun a ↦ g a (b a)) p hr hc hce hcomplete hvolume
  refine ⟨ρ, hρ, hlim, ?_, fun a ↦ ⟨(hflow a).parabolicRescale_Iic_zero _,
    (hκ a).parabolicRescale_top _⟩, ?_⟩
  · simpa only [scalarCurvature_parabolicRescale, zero_div, add_zero, hscalar, mul_one, inv_pow,
      inv_inv, zero_pow (by decide : 2 ≠ 0)] using hlim.pow 2
  · filter_upwards [hvol] with a ha
    refine ⟨ha.1, ?_⟩
    rw [riemannianVolume_eball_parabolicRescale_zero, Real.sqrt_sq (inv_nonneg.mpr (hρ a).le)]
    have hrad : 1 / ENNReal.ofReal (ρ a)⁻¹ = ENNReal.ofReal (ρ a) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr (hρ a))]
      simp
    rw [hrad, ha.2, ENNReal.ofReal_pow (inv_nonneg.mpr (hρ a).le),
      ENNReal.ofReal_inv_of_pos (hρ a), ← ENNReal.inv_pow, mul_left_comm,
      ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (hρ a)).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), mul_one]

end TauCeti.Manifold
