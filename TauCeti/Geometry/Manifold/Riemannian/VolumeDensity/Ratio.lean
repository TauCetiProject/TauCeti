/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.GeodesicSpheres
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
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

/-- The smooth metric gives the continuity needed for the small-ball volume bounds. -/
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Every coefficient strictly below the Euclidean unit-ball volume gives a strict lower bound
for the volume of all sufficiently small positive-radius balls about `p`. -/
theorem eventually_mul_pow_lt_riemannianVolume_ball (p : M) {c : ℝ≥0∞}
    (hc : c < unitBallVolume (Module.finrank ℝ E)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c * ENNReal.ofReal s ^ Module.finrank ℝ E < riemannianVolume I M (ball p s) := by
  let eucl := unitBallVolume (Module.finrank ℝ E)
  have hefin : eucl ≠ ⊤ := unitBallVolume_ne_top _
  have hω : 0 < eucl.toReal :=
    ENNReal.toReal_pos (unitBallVolume_ne_zero _) hefin
  have hcf := (hc.trans_le le_top).ne
  have hlt := (ENNReal.toReal_lt_toReal hcf hefin).mpr hc
  have hratio : c.toReal / eucl.toReal < 1 :=
    (div_lt_iff₀ hω).2 (by simpa only [one_mul] using hlt)
  obtain ⟨a, hca, ha⟩ := exists_between hratio
  have hapos := (div_nonneg ENNReal.toReal_nonneg hω.le).trans_lt hca
  have hcoeff : c < ENNReal.ofReal a * eucl := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hapos hω)).2 ((div_lt_iff₀ hω).1 hca)
    simpa only [ENNReal.ofReal_mul hapos.le, ENNReal.ofReal_toReal hcf,
      ENNReal.ofReal_toReal hefin] using h
  filter_upwards [self_mem_nhdsWithin, Manifold.eventually_riemannianVolume_ball_bounds
    (I := I) p ha (by norm_num : (1 : ℝ) < 2)] with s hs hb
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
  let f (s : ℝ) := (V s).toReal - c.toReal * s ^ d
  let : ProperSpace M := Manifold.properSpace_of_completeSpace I
  have hf (s : ℝ) : V s ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall p s).measure_lt_top).ne
  have hcf : c ≠ ⊤ := (hce.trans_le le_top).ne
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < r ∧ 0 < f s := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds,
      eventually_mul_pow_lt_riemannianVolume_ball (I := I) p hce] with s hs hsr hb
    refine ⟨hs, hsr, sub_pos.mpr ?_⟩
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le] using
      (ENNReal.toReal_lt_toReal
        (ENNReal.mul_ne_top hcf (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (hf s)).mpr hb
  obtain ⟨s, hs, hsr, hfs⟩ := hev.exists
  have hfr : f r < 0 := by
    simpa only [f, sub_neg, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
      using (ENNReal.toReal_lt_toReal (hf r)
        (ENNReal.mul_ne_top hcf (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr hvol
  have hcont : ContinuousOn f (Icc s r) := by
    intro t ht
    have hV := (ENNReal.continuousAt_toReal (hf t)).comp
      (continuousAt_riemannianVolume_ball_of_completeSpace (I := I) p (hs.trans_le ht.1))
    exact (hV.sub (continuousAt_const.mul (continuousAt_id.pow d))).continuousWithinAt
  obtain ⟨ρ, hρ, heq⟩ := intermediate_value_Icc' hsr.le hcont ⟨hfr.le, hfs.le⟩
  have hρ0 := hs.trans_le hρ.1
  have hρr : ρ < r := lt_of_le_of_ne hρ.2 (fun h ↦ hfr.ne (h ▸ heq))
  refine ⟨ρ, ⟨hρ0, hρr⟩, ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (hf ρ)
    (ENNReal.mul_ne_top hcf (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0.le]
    using sub_eq_zero.mp heq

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
  have hchoose (a : A) (ha : V a r < c * ENNReal.ofReal r ^ d) :
      ∃ s ∈ Ioo 0 r, V a s = c * ENNReal.ofReal s ^ d := by
    let : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    let : CompleteSpace (WithMetric (g a)) := hcomplete a
    simpa only [V, ← Metric.eball_ofReal] using
      exists_riemannianVolume_ball_eq_mul_pow (I := I) (toWithMetric (g a) (p a)) hr hce
        (by simpa only [V, ← Metric.eball_ofReal] using ha)
  have hex (a : A) : ∃ s > 0, V a r < c * ENNReal.ofReal r ^ d →
      s < r ∧ V a s = c * ENNReal.ofReal s ^ d := by
    by_cases ha : V a r < c * ENNReal.ofReal r ^ d
    · obtain ⟨s, hs, hsv⟩ := hchoose a ha
      exact ⟨s, hs.1, fun _ ↦ ⟨hs.2, hsv⟩⟩
    · exact ⟨r, hr, fun h ↦ (ha h).elim⟩
  choose ρ hρ hρvol using hex
  have hpos (s : ℝ) (hs : 0 < s) : 0 < c * ENNReal.ofReal s ^ d := by positivity
  have hgood : ∀ᶠ a in l, ρ a < r ∧ V a (ρ a) = c * ENNReal.ofReal (ρ a) ^ d := by
    exact (hvolume.eventually_lt_const (hpos r hr)).mono hρvol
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
