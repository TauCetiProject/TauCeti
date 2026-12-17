/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Ratio
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Rescale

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

private theorem ofReal_inv_pow_mul_ofReal_pow {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ENNReal.ofReal (r⁻¹ ^ d) * ENNReal.ofReal r ^ d = 1 := by
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) _),
    ← mul_pow]
  simp [hr.ne']

omit [I.Boundaryless] [∀ a, PreconnectedSpace (M a)] in
private theorem riemannianVolume_eball_parabolicRescale_one (a : A)
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M a → Type _))
    (b : ℝ) (p : M a) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞}
    (hvol : letI : EMetricSpace (WithMetric (g b)) := .ofRiemannianMetric I _
      riemannianVolume I _ (Metric.eball (toWithMetric (g b) p) (ENNReal.ofReal r)) =
        c * ENNReal.ofReal r ^ Module.finrank ℝ E) :
    let G := parabolicRescale g b (sq_pos_of_pos (inv_pos.mpr hr))
    letI : EMetricSpace (WithMetric (G 0)) := .ofRiemannianMetric I _
    riemannianVolume I _ (Metric.eball (toWithMetric (G 0) p) 1) = c := by
  dsimp only
  rw [parabolicRescale_def, zero_div, add_zero,
    (g b).riemannianVolume_eball_rescale_const_sq (inv_pos.mpr hr)]
  have hrad : 1 / ENNReal.ofReal r⁻¹ = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hr)]
    simp
  rw [hrad, hvol, mul_left_comm, ofReal_inv_pow_mul_ofReal_pow hr, mul_one]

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
  · exact hvol.mono fun a ha ↦ ⟨ha.1,
      riemannianVolume_eball_parabolicRescale_one a (g a) (b a) (p a) (hρ a) ha.2⟩

end TauCeti.Manifold
