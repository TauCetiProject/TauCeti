/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.MeasureTheory.Measure.Ball.Radius
import TauCeti.Topology.Instances.ENNReal

/-!
# Volume convergence of intrinsic Riemannian balls

A two-sided comparison of quadratic forms gives radius distortion by `c` and
volume distortion by `c ^ dim M`. These bounds give convergence of the volumes
of intrinsic balls at a radius whose reference distance level set is null,
provided some larger reference ball has finite volume.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RegularSpace M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ∞ω}

/-- If the metrics `g'` and `g` are each bounded by `c ^ 2` times the other, the volume of the
`g'`-ball of radius `r` is at most `c ^ dim M` times the volume of the `g`-ball of radius
`c * r`. -/
theorem riemannianVolume_eball_le_of_inner_le
    (g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ≥0} (hc : c ≠ 0)
    (hf : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (hb : ∀ x (v : TangentSpace I x), g.inner x v v ≤ c ^ 2 * g'.inner x v v)
    (x : M) (r : ℝ≥0∞) :
    let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
    let : PseudoEMetricSpace (WithMetric g') := PseudoEMetricSpace.ofRiemannianMetric I _
    riemannianVolume I (WithMetric g') (eball (WithMetric.toWithMetric g' x) r) ≤
      (c : ℝ≥0∞) ^ Module.finrank ℝ E *
        riemannianVolume I (WithMetric g) (eball (WithMetric.toWithMetric g x) (c * r)) := by
  let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
  let : PseudoEMetricSpace (WithMetric g') := PseudoEMetricSpace.ofRiemannianMetric I _
  let s := WithMetric.toWithMetric g ⁻¹' eball (WithMetric.toWithMetric g x) (c * r)
  have hs : MeasurableSet s :=
    (WithMetric.measurableEmbedding_toWithMetric g).measurable measurableSet_eball
  have hd : (WithMetric.ofWithMetric : WithMetric g → M) ⁻¹' s =
      eball (WithMetric.toWithMetric g x) (c * r) := by
    ext y
    simp [s]
  have hsub : eball (WithMetric.toWithMetric g' x) r ⊆
      (WithMetric.ofWithMetric : WithMetric g' → M) ⁻¹' s := by
    intro y hy
    have he := WithMetric.riemannianEDist_toWithMetric_le_mul_toWithMetric
      (g := g') (g' := g) hc hb y.ofWithMetric x
    rw [WithMetric.toWithMetric_ofWithMetric] at he
    exact he.trans_lt (ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top hy)
  refine (measure_mono hsub).trans ?_
  simpa only [hd, ENNReal.ofReal_coe_nnreal] using
    g.riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le g' hs
      c.coe_nonneg (fun y _ ↦ hf y)

/-- Uniform two-sided quadratic-form convergence to the reference metric gives convergence of
intrinsic ball volumes at radius `r` if the distance level `edist y x = ENNReal.ofReal r` in the
reference metric is null and some larger reference ball has finite volume. -/
theorem tendsto_riemannianVolume_eball_of_eventually_inner_le
    {A : Type*} {l : Filter A}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : A → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hcomp : ∀ c : ℝ, 1 < c → ∀ᶠ a in l, ∀ x (v : TangentSpace I x),
      (g' a).inner x v v ≤ c ^ 2 * g.inner x v v ∧
        g.inner x v v ≤ c ^ 2 * (g' a).inner x v v)
    (x : M) {r R : ℝ} (hr : r < R)
    (hR : let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
      riemannianVolume I (WithMetric g)
        (eball (WithMetric.toWithMetric g x) (ENNReal.ofReal R)) ≠ ⊤)
    (hs : let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
      riemannianVolume I (WithMetric g)
        {y | edist y (WithMetric.toWithMetric g x) = ENNReal.ofReal r} = 0) :
    let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
    Tendsto (fun a ↦
      let : PseudoEMetricSpace (WithMetric (g' a)) := PseudoEMetricSpace.ofRiemannianMetric I _
      riemannianVolume I (WithMetric (g' a))
        (eball (WithMetric.toWithMetric (g' a) x) (ENNReal.ofReal r))) l
      (𝓝 (riemannianVolume I (WithMetric g)
        (eball (WithMetric.toWithMetric g x) (ENNReal.ofReal r)))) := by
  let : PseudoEMetricSpace (WithMetric g) := PseudoEMetricSpace.ofRiemannianMetric I _
  refine ENNReal.tendsto_of_eventually_mul_bounds _ (Module.finrank ℝ E)
    (Measure.continuousAt_measure_eball_of_measure_sphere_eq_zero _ _ hr hR hs) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hpos : 0 < c := zero_lt_one.trans hc
  let C : ℝ≥0 := ⟨c, hpos.le⟩
  have hC : C ≠ 0 := NNReal.coe_ne_zero.1 hpos.ne'
  have hcoe : (C : ℝ) = c := rfl
  filter_upwards [hcomp c hc] with a ha
  have hup := g.riemannianVolume_eball_le_of_inner_le (g' a) hC
    (fun y v ↦ (ha y v).1) (fun y v ↦ (ha y v).2) x (ENNReal.ofReal r)
  have hlo := (g' a).riemannianVolume_eball_le_of_inner_le g hC
    (fun y v ↦ (ha y v).2) (fun y v ↦ (ha y v).1) x (ENNReal.ofReal (r / c))
  exact ⟨by simpa only [← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul hpos.le] using hup,
    by simpa only [← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul hpos.le,
      mul_div_cancel₀ _ hpos.ne'] using hlo⟩

end Bundle.ContMDiffRiemannianMetric
