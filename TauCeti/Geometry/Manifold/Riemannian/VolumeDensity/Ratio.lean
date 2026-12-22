/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.GeodesicSpheres
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Data.ENNReal.Mul
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Exact intermediate Riemannian ball volume ratios

Continuity in the radius and the Euclidean volume ratio at small radii give a
smaller ball at the same center attaining a prescribed ratio. For collapsing
families the selected radii tend to zero. This is the radius selection used in
the direct basepoint argument for normalized ancient Ricci flows.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.66.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

section SingleMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Every coefficient strictly below the Euclidean unit-ball volume gives a strict lower bound
for the volume of all sufficiently small positive-radius balls about `p`. -/
theorem eventually_mul_pow_lt_riemannianVolume_ball (p : M) {c : ℝ≥0∞}
    (hc : c < unitBallVolume (Module.finrank ℝ E)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c * ENNReal.ofReal s ^ Module.finrank ℝ E < riemannianVolume I M (ball p s) := by
  let eucl := unitBallVolume (Module.finrank ℝ E)
  have hsep : c * 1 < 1 * eucl := by simpa only [one_mul, mul_one] using hc
  obtain ⟨a, hcoeff, ha⟩ := ENNReal.exists_rat_mul_lt_of_mul_lt_mul
    (hc.trans_le le_top).ne ENNReal.one_ne_top hsep
  have ha' : (a : ℝ) < 1 := ENNReal.ofReal_lt_one.mp (by simpa only [mul_one] using ha)
  filter_upwards [self_mem_nhdsWithin, Manifold.eventually_riemannianVolume_ball_bounds
    (I := I) p ha' (by norm_num : (1 : ℝ) < 2)] with s hs hb
  rw [volume_ball_eq_unitBallVolume_mul _ hs, finrank_euclideanSpace_fin, ← mul_assoc] at hb
  exact (ENNReal.mul_lt_mul_left (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hcoeff).trans_le hb.1

/-- A coefficient below the Euclidean unit-ball volume is attained at a smaller radius
whenever the volume at the given radius lies strictly below that power law. The strict
inequality makes the coefficient positive. -/
theorem exists_riemannianVolume_ball_eq_mul_pow [CompleteSpace M] (p : M)
    {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞}
    (hce : c < unitBallVolume (Module.finrank ℝ E))
    (hvol : riemannianVolume I M (ball p r) < c * ENNReal.ofReal r ^ Module.finrank ℝ E) :
    ∃ s ∈ Ioo 0 r, riemannianVolume I M (ball p s) = c * ENNReal.ofReal s ^ Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  let V (s : ℝ) := riemannianVolume I M (ball p s)
  let W (s : ℝ) := c * ENNReal.ofReal s ^ d
  have hcf : c ≠ ⊤ := (hce.trans_le le_top).ne
  have hV : ContinuousOn V (Ioc 0 r) := fun t ht ↦
    (continuousAt_riemannianVolume_ball_of_completeSpace (I := I) p ht.1).continuousWithinAt
  have hW : Continuous W := (ENNReal.continuous_const_mul hcf).comp
    ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal)
  have hev : W ≤ᶠ[𝓝[>] (0 : ℝ)] V :=
    (eventually_mul_pow_lt_riemannianVolume_ball (I := I) p hce).mono fun _ h ↦ h.le
  have hrmem : r ∈ Ioc 0 r := ⟨hr, le_rfl⟩
  obtain ⟨s, hs, heq⟩ := isPreconnected_Ioc.intermediate_value₂_eventually₁
    hrmem (le_principal_iff.mpr (Ioc_mem_nhdsGT hr))
    hV hW.continuousOn hvol.le hev
  exact ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 (fun h ↦ hvol.ne (h ▸ heq))⟩, heq⟩

end SingleMetric

namespace Manifold

open TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {A : Type*} {M : A → Type*}
  [∀ a, TopologicalSpace (M a)] [∀ a, ChartedSpace H (M a)] [∀ a, IsManifold I ∞ (M a)]
  [∀ a, T3Space (M a)] [∀ a, PreconnectedSpace (M a)] [∀ a, LindelofSpace (M a)]

/-- If the volumes of fixed-radius balls in a family of complete Riemannian metrics tend
to zero along `l`, there are positive radii tending to zero. Eventually each radius is
smaller than `r` and the corresponding ball has volume `c` times its radius to the
power `Module.finrank ℝ E`. -/
theorem exists_riemannianVolume_eball_eq_mul_pow_of_tendsto_zero {l : Filter A}
    (g : ∀ a, ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M a → Type _))
    (p : ∀ a, M a) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} (hc : 0 < c)
    (hce : c < unitBallVolume (Module.finrank ℝ E))
    (hcomplete : ∀ a, letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g a))
      CompleteSpace (WithMetric (g a)))
    (hvolume : Tendsto (fun a ↦
      letI : EMetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      riemannianVolume I _ (Metric.eball (toWithMetric (g a) (p a)) (ENNReal.ofReal r))) l (𝓝 0)) :
    ∃ (ρ : A → ℝ), (∀ a, 0 < ρ a) ∧ Tendsto ρ l (𝓝 0) ∧ ∀ᶠ a in l,
      letI : EMetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
      ρ a < r ∧
        riemannianVolume I _ (Metric.eball (toWithMetric (g a) (p a)) (ENNReal.ofReal (ρ a))) =
          c * ENNReal.ofReal (ρ a) ^ Module.finrank ℝ E := by
  let V (a : A) (s : ℝ) : ℝ≥0∞ :=
    letI : EMetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
    riemannianVolume I _ (Metric.eball (toWithMetric (g a) (p a)) (ENNReal.ofReal s))
  let d := Module.finrank ℝ E
  have : Nonempty (Ioo (0 : ℝ) r) := Set.nonempty_Ioo_subtype hr
  have hchoose (a : A) (ha : V a r < c * ENNReal.ofReal r ^ d) :
      ∃ s : Ioo (0 : ℝ) r, V a s = c * ENNReal.ofReal s ^ d := by
    let : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    let : CompleteSpace (WithMetric (g a)) := hcomplete a
    obtain ⟨s, hs, heq⟩ := exists_riemannianVolume_ball_eq_mul_pow (I := I)
      (toWithMetric (g a) (p a)) hr hce (by simpa only [V, ← Metric.eball_ofReal] using ha)
    exact ⟨⟨s, hs⟩, by simpa only [V, ← Metric.eball_ofReal] using heq⟩
  have hpos (s : ℝ) (hs : 0 < s) : 0 < c * ENNReal.ofReal s ^ d := by positivity
  obtain ⟨σ, hσ⟩ := Filter.skolem.mp ((hvolume.eventually_lt_const (hpos r hr)).mono hchoose)
  let ρ (a : A) : ℝ := σ a
  have hρ (a : A) : 0 < ρ a := (σ a).property.1
  have hgood : ∀ᶠ a in l, ρ a < r ∧ V a (ρ a) = c * ENNReal.ofReal (ρ a) ^ d :=
    hσ.mono fun a ha ↦ ⟨(σ a).property.2, ha⟩
  refine ⟨ρ, hρ, tendsto_order.2 ⟨fun s hs ↦ Eventually.of_forall fun a ↦ hs.trans (hρ a), ?_⟩,
    hgood⟩
  intro s hs
  filter_upwards [hgood, hvolume.eventually_lt_const (hpos s hs)] with a ha hb
  by_contra! hsa
  have hmul := mul_le_mul_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hsa) d) c
  have hmono : V a (ρ a) ≤ V a r := by
    let : EMetricSpace (WithMetric (g a)) := .ofRiemannianMetric I _
    exact measure_mono (Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal ha.1.le))
  exact hb.not_ge (hmul.trans (ha.2.symm.trans_le hmono))

end Manifold

end TauCeti
