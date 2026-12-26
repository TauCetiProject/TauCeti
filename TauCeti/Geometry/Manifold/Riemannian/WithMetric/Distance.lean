/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Manifold.Riemannian.Distance.LocalComparison
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Distance comparison and completeness for Riemannian metrics

If a Riemannian metric `g` uniformly dominates the given tangent norms on `M`, the
identification `ofWithMetric : WithMetric g → M` is Lipschitz for Riemannian extended distance.
When `M` is complete for that distance, the copy carrying `g` is complete as well. Symmetrically,
if the given tangent norms dominate `g`, then `toWithMetric g` is Lipschitz, and if `g` is a
constant multiple `C²` of the given squared norms, the Riemannian extended distance of the copy is
exactly `C` times that of `M` (`TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul`).
Extended distances allow points in distinct connected components to be infinitely far apart.
The Lipschitz comparisons allow a zero factor when the source is a pseudometric space.
Under two-sided uniform tangent comparison with factors `C` and `D`, a minimizing segment
of `g` stays within reference distance `C * D * t * dist x y` of its start at time `t ∈ [0, 1]`
(`TauCeti.IsGeodesicSegment.dist_ofWithMetric_le`).

`riemannianEDist_toWithMetric_le_mul_toWithMetric` compares the intrinsic distances of two
bundled metrics on the same manifold from a pointwise quadratic-form bound.
`continuousOn_riemannianEDist_of_le_exp_mul` gives joint continuity in time and both
endpoints under uniform exponential distance comparison.

The constant-rescaling law is adapted from the formalizations in
[frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).

The carrier and tangent-norm comparison are provided by `TauCeti.WithMetric`.
See M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §3, Lemma 3.3.
-/

public section

open Bundle Manifold MeasureTheory Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}

section TwoMetrics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n' : ℕ∞ω} {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)}

private theorem norm_mfderiv_diffeomorphWithMetric_le_mul {C : ℝ≥0}
    (z : WithMetric g) (v : TangentSpace I z)
    (h : g'.inner z.ofWithMetric v v ≤ (C : ℝ) ^ 2 * g.inner z.ofWithMetric v v) :
    ‖mfderiv I I (diffeomorphWithMetric g g' 1) z v‖ ≤ C * ‖v‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg C.coe_nonneg (norm_nonneg _)) two_ne_zero).1
  rw [mul_pow, norm_sq_mfderiv_diffeomorphWithMetric g' one_ne_zero, norm_sq_eq_inner,
    mfderiv_ofWithMetric_apply]
  exact h

/-- A pointwise quadratic-form comparison bounds intrinsic distances between the copies
carrying the two metrics. The factor is positive to allow infinitely distant components. -/
theorem riemannianEDist_toWithMetric_le_mul_toWithMetric {C : ℝ≥0} (hC0 : C ≠ 0)
    (hgg' : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ (C : ℝ) ^ 2 * g.inner x v v)
    (x y : M) :
    riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) ≤
      C * riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
  simpa only [diffeomorphWithMetric_apply, ofWithMetric_toWithMetric] using
    Manifold.riemannianEDist_le_mul (diffeomorphWithMetric g g' 1).contMDiff hC0
      (fun z v ↦ norm_mfderiv_diffeomorphWithMetric_le_mul z v (hgg' z.ofWithMetric v))
      (toWithMetric g x) (toWithMetric g y)

/-- A metric uniformly dominating a complete metric is complete, even when the metrics
have different differentiability orders. -/
theorem completeSpace_withMetric_of_inner_le [RegularSpace M] {D : ℝ≥0}
    (h : ∀ x (v : TangentSpace I x), g.inner x v v ≤ (D : ℝ) ^ 2 * g'.inner x v v) :
    letI : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    letI : PseudoEMetricSpace (WithMetric g') := .ofRiemannianMetric I _
    CompleteSpace (WithMetric g) → CompleteSpace (WithMetric g') := by
  let : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let : PseudoEMetricSpace (WithMetric g') := .ofRiemannianMetric I _
  intro hg
  have hD : (D : ℝ) ≤ (↑(D + 1) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_one]
    exact le_add_of_nonneg_right zero_le_one
  have hpos : D + 1 ≠ 0 := by positivity
  have hbound (x : M) (v : TangentSpace I x) :
      g.inner x v v ≤ (↑(D + 1) : ℝ) ^ 2 * g'.inner x v v := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
    have hinner : 0 ≤ g'.inner x v v := by
      rw [← g'.inner_riemannianBundle]
      exact real_inner_self_nonneg
    exact (h x v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.coe_nonneg hD 2) hinner)
  have hLip : LipschitzWith (D + 1) (fun x : WithMetric g' ↦ toWithMetric g x.ofWithMetric) :=
    fun x y ↦ by
      simpa only [IsRiemannianManifold.out (I := I), toWithMetric_ofWithMetric] using
        riemannianEDist_toWithMetric_le_mul_toWithMetric hpos hbound x.ofWithMetric y.ofWithMetric
  exact CompleteSpace.of_comp_eq_id (fun x : WithMetric g ↦ toWithMetric g' x.ofWithMetric)
    (fun x : WithMetric g' ↦ toWithMetric g x.ofWithMetric) (funext fun x ↦
      (congrArg (toWithMetric g') (ofWithMetric_toWithMetric g x.ofWithMetric)).trans
        (toWithMetric_ofWithMetric g' x))
    (continuous_toWithMetric.comp continuous_ofWithMetric) hLip.uniformContinuous

/-- Two metrics with uniform quadratic-form bounds in both directions have equivalent
completeness properties for their intrinsic extended distances. -/
theorem completeSpace_withMetric_iff_of_inner_le [RegularSpace M] {C D : ℝ≥0}
    (h₁ : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ (C : ℝ) ^ 2 * g.inner x v v)
    (h₂ : ∀ x (v : TangentSpace I x), g.inner x v v ≤ (D : ℝ) ^ 2 * g'.inner x v v) :
    letI : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    letI : PseudoEMetricSpace (WithMetric g') := .ofRiemannianMetric I _
    CompleteSpace (WithMetric g') ↔ CompleteSpace (WithMetric g) := by
  let : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let : PseudoEMetricSpace (WithMetric g') := .ofRiemannianMetric I _
  exact ⟨completeSpace_withMetric_of_inner_le h₁, completeSpace_withMetric_of_inner_le h₂⟩

/-- A quadratic-form comparison on an intrinsic ball of the source metric bounds
the distance between endpoints whose almost minimizing paths stay in that ball. -/
theorem riemannianEDist_toWithMetric_le_mul_toWithMetric_of_ball {C : ℝ≥0}
    {p x y : M} {r : ℝ≥0∞}
    (hxy : riemannianEDist I (toWithMetric g p) (toWithMetric g x) +
      riemannianEDist I (toWithMetric g x) (toWithMetric g y) < r)
    (hgg' : ∀ z : M, riemannianEDist I (toWithMetric g p) (toWithMetric g z) < r →
      ∀ v : TangentSpace I z, g'.inner z v v ≤ (C : ℝ) ^ 2 * g.inner z v v) :
    riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) ≤
      C * riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
  have hnorm (z : WithMetric g)
      (hz : riemannianEDist I (toWithMetric g p) z < r) (v : TangentSpace I z) :
      ‖mfderiv I I (diffeomorphWithMetric g g' 1) z v‖ ≤ C * ‖v‖ :=
    norm_mfderiv_diffeomorphWithMetric_le_mul z v
      (hgg' z.ofWithMetric (by simpa only [toWithMetric_ofWithMetric] using hz) v)
  simpa only [diffeomorphWithMetric_apply, ofWithMetric_toWithMetric] using
    TauCeti.Manifold.riemannianEDist_le_mul_of_norm_mfderiv_le_on_ball
      (diffeomorphWithMetric g g' 1).contMDiff hxy hnorm

/-- A quadratic-form bound on a ball of the target metric controls distances when the
starting point and the scaled source distance fit inside that ball. -/
theorem riemannianEDist_toWithMetric_le_mul_toWithMetric_of_target_ball {C : ℝ≥0}
    (hC : C ≠ 0) {p x y : M} {r : ℝ≥0∞}
    (hxy : riemannianEDist I (toWithMetric g' p) (toWithMetric g' x) +
      C * riemannianEDist I (toWithMetric g x) (toWithMetric g y) < r)
    (hgg' : ∀ z : M, riemannianEDist I (toWithMetric g' p) (toWithMetric g' z) < r →
      ∀ v : TangentSpace I z, g'.inner z v v ≤ (C : ℝ) ^ 2 * g.inner z v v) :
    riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) ≤
      C * riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
  let f := diffeomorphWithMetric g g' 1
  have hnorm (z : WithMetric g)
      (hz : riemannianEDist I (toWithMetric g' p) (f z) < r) (v : TangentSpace I z) :
      ‖mfderiv I I f z v‖ ≤ C * ‖v‖ := by
    apply norm_mfderiv_diffeomorphWithMetric_le_mul z v
    simpa only [mfderiv_ofWithMetric_apply] using
      hgg' z.ofWithMetric (by simpa only [f, diffeomorphWithMetric_apply] using hz)
        (mfderiv I I ofWithMetric z v)
  have h := TauCeti.Manifold.riemannianEDist_le_mul_of_norm_mfderiv_le_on_target_ball
    f.continuous f.contMDiff.contMDiffOn hC (p := toWithMetric g' p)
    (x := toWithMetric g x) (y := toWithMetric g y)
    (by simpa only [f, diffeomorphWithMetric_apply, ofWithMetric_toWithMetric] using hxy) hnorm
  simpa only [f, diffeomorphWithMetric_apply, ofWithMetric_toWithMetric] using h

end TwoMetrics

section Intrinsic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- If the given squared tangent norms are bounded by `C²` times `g`, forgetting the copy
carrying `g` increases Riemannian extended distance by at most the factor `C`.
The factor may vanish when the source distance is finite. -/
theorem riemannianEDist_ofWithMetric_le_mul {C : ℝ≥0}
    (hg : ∀ x (v : TangentSpace I x), ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * g.inner x v v)
    {x y : WithMetric g} (h : C ≠ 0 ∨ riemannianEDist I x y < ⊤) :
    riemannianEDist I x.ofWithMetric y.ofWithMetric ≤ C * riemannianEDist I x y :=
  Manifold.riemannianEDist_le_mul_of_ne_zero_or_lt_top contMDiff_ofWithMetric
    (fun z v ↦ norm_mfderiv_ofWithMetric_le_mul
      (hg z.ofWithMetric (mfderiv I I ofWithMetric z v))) h

/-- If `g` is bounded by `C²` times the given squared tangent norms, passing to the copy carrying
`g` increases Riemannian extended distance by at most the factor `C`.
The factor may vanish when the source distance is finite. -/
theorem riemannianEDist_toWithMetric_le_mul {C : ℝ≥0}
    (hg : ∀ x (v : TangentSpace I x), g.inner x v v ≤ (C : ℝ) ^ 2 * ‖v‖ ^ 2)
    {x y : M} (h : C ≠ 0 ∨ riemannianEDist I x y < ⊤) :
    riemannianEDist I (toWithMetric g x) (toWithMetric g y) ≤ C * riemannianEDist I x y :=
  Manifold.riemannianEDist_le_mul_of_ne_zero_or_lt_top contMDiff_toWithMetric
    (fun z v ↦ norm_mfderiv_toWithMetric_le_mul (hg z v)) h

/-- If `g` is `C²` times the given squared tangent norms, for a positive constant `C`, then the
Riemannian extended distance of the copy carrying `g` is `C` times that of `M`. For instance,
rescaling a metric by a constant `c > 0` multiplies its Riemannian distance by `√c`. -/
theorem riemannianEDist_toWithMetric_eq_mul {C : ℝ≥0} (hC0 : C ≠ 0)
    (hg : ∀ x (v : TangentSpace I x), g.inner x v v = (C : ℝ) ^ 2 * ‖v‖ ^ 2) (x y : M) :
    riemannianEDist I (toWithMetric g x) (toWithMetric g y) = C * riemannianEDist I x y := by
  refine le_antisymm (riemannianEDist_toWithMetric_le_mul (fun x v ↦ (hg x v).le) (Or.inl hC0)) ?_
  -- The reverse inequality is the comparison along `ofWithMetric`, with the factor `C⁻¹`.
  have hle := riemannianEDist_ofWithMetric_le_mul (g := g)
    (x := toWithMetric g x) (y := toWithMetric g y) (fun x v ↦ by
    rw [hg, NNReal.coe_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hC0),
      one_pow, one_mul]) (Or.inl (inv_ne_zero hC0))
  rw [ofWithMetric_toWithMetric, ofWithMetric_toWithMetric] at hle
  calc (C : ℝ≥0∞) * riemannianEDist I x y
      ≤ C * (C⁻¹ * riemannianEDist I (toWithMetric g x) (toWithMetric g y)) := by gcongr
    _ = riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
      rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hC0, ENNReal.coe_one, one_mul]

end Intrinsic

section MetricFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))

/-- An upper exponential comparison in one time direction gives a lower comparison in the
other, including when the intrinsic extended distances are infinite. -/
theorem exp_mul_riemannianEDist_le_of_le_exp_mul (K : ℝ) {s t : ℝ} {x y : M}
    (h : riemannianEDist I (toWithMetric (g s) x) (toWithMetric (g s) y) ≤
      ENNReal.ofReal (Real.exp (K * |s - t|)) *
        riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y)) :
    ENNReal.ofReal (Real.exp (-K * |t - s|)) *
        riemannianEDist I (toWithMetric (g s) x) (toWithMetric (g s) y) ≤
      riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) y) := by
  rw [abs_sub_comm s t] at h
  have he : ENNReal.ofReal (Real.exp (-K * |t - s|)) *
      ENNReal.ofReal (Real.exp (K * |t - s|)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  have h' := mul_le_mul_right h (ENNReal.ofReal (Real.exp (-K * |t - s|)))
  rwa [← mul_assoc, he, one_mul] at h'

variable [T2Space M]

/-- Uniform exponential distance comparison on a product of a time set and a set of
endpoint pairs implies joint continuity of the intrinsic extended distance there. -/
theorem continuousOn_riemannianEDist_of_le_exp_mul {S : Set ℝ} {U : Set (M × M)} (K : ℝ)
    (hcompare : ∀ s ∈ S, ∀ t ∈ S, ∀ q ∈ U,
      riemannianEDist I (toWithMetric (g t) q.1) (toWithMetric (g t) q.2) ≤
        ENNReal.ofReal (Real.exp (K * |t - s|)) *
          riemannianEDist I (toWithMetric (g s) q.1) (toWithMetric (g s) q.2)) :
    ContinuousOn (fun p : ℝ × M × M ↦
      riemannianEDist I (toWithMetric (g p.1) p.2.1) (toWithMetric (g p.1) p.2.2))
      (S ×ˢ U) := by
  rintro ⟨s, x, y⟩ hp
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : PseudoEMetricSpace (WithMetric (g s)) := .ofRiemannianMetric I (WithMetric (g s))
  have hd : Continuous (fun p : ℝ × M × M ↦
      riemannianEDist I (toWithMetric (g s) p.2.1) (toWithMetric (g s) p.2.2)) := by
    have hx : Continuous (fun p : ℝ × M × M ↦ toWithMetric (g s) p.2.1) :=
      continuous_toWithMetric.comp (continuous_fst.comp continuous_snd)
    have hy : Continuous (fun p : ℝ × M × M ↦ toWithMetric (g s) p.2.2) :=
      continuous_toWithMetric.comp (continuous_snd.comp continuous_snd)
    -- The chosen metric-space structure identifies edist with the intrinsic distance.
    simpa only [IsRiemannianManifold.out (I := I)] using hx.edist hy
  have he : Filter.Tendsto (fun p : ℝ × M × M ↦
      ENNReal.ofReal (Real.exp (K * |p.1 - s|))) (𝓝 (s, x, y)) (𝓝 1) := by
    have ht := (Real.tendsto_exp_mul_abs_sub_nhds K s).comp (continuous_fst.tendsto (s, x, y))
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp ht
  refine ENNReal.tendsto_of_eventually_le_mul_and_le_mul
    ((hd.tendsto (s, x, y)).mono_left nhdsWithin_le_nhds)
    (he.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp'
  have hreverse := hcompare p.1 hp'.1 s hp.1 p.2 hp'.2
  rw [abs_sub_comm s p.1] at hreverse
  exact ⟨hcompare s hp.1 p.1 hp'.1 p.2 hp'.2, hreverse⟩

end MetricFamily

section Ambient

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- If the given squared tangent norms are bounded by `C²` times `g` and the copy is equipped
with its Riemannian distance, `ofWithMetric` is `C`-Lipschitz for positive `C`. -/
theorem lipschitzWith_ofWithMetric [PseudoEMetricSpace (WithMetric g)]
    [IsRiemannianManifold I (WithMetric g)] {C : ℝ≥0} (hC0 : C ≠ 0)
    (hg : ∀ x (v : TangentSpace I x), ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * g.inner x v v) :
    LipschitzWith C (ofWithMetric : WithMetric g → M) := by
  intro x y
  rw [IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I)]
  exact riemannianEDist_ofWithMetric_le_mul hg (Or.inl hC0)

/-- A metric uniformly dominating a complete Riemannian metric is complete for its own
Riemannian extended distance. -/
theorem completeSpace_of_sq_norm_le_mul [CompleteSpace M] {C : ℝ≥0} (hC0 : C ≠ 0)
    (hg : ∀ x (v : TangentSpace I x), ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * g.inner x v v) :
    letI : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I (WithMetric g)
    CompleteSpace (WithMetric g) := by
  let : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I (WithMetric g)
  exact CompleteSpace.of_comp_eq_id (toWithMetric g) ofWithMetric rfl
    continuous_toWithMetric (lipschitzWith_ofWithMetric hC0 hg).uniformContinuous

end Ambient

section FiniteDistance

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- Forgetting the metric copy is `C`-Lipschitz under a squared tangent norm comparison.
The comparison factor may vanish because the source distance is finite. -/
theorem lipschitzWith_ofWithMetric_of_pseudoMetricSpace [PseudoMetricSpace (WithMetric g)]
    [IsRiemannianManifold I (WithMetric g)] {C : ℝ≥0}
    (hg : ∀ x (v : TangentSpace I x), ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * g.inner x v v) :
    LipschitzWith C (ofWithMetric : WithMetric g → M) := by
  apply IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le_of_pseudoMetricSpace
    (I := I) (J := I) (M := WithMetric g) (N := M) contMDiff_ofWithMetric
  intro z v
  exact norm_mfderiv_ofWithMetric_le_mul
    (hg z.ofWithMetric (mfderiv I I ofWithMetric z v))

/-- Passing to the metric copy is `C`-Lipschitz under a squared tangent norm comparison.
The comparison factor may vanish because the source distance is finite. -/
theorem lipschitzWith_toWithMetric_of_pseudoMetricSpace {M : Type*} [PseudoMetricSpace M]
    [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    [PseudoEMetricSpace (WithMetric g)] [IsRiemannianManifold I (WithMetric g)] {C : ℝ≥0}
    (hg : ∀ x (v : TangentSpace I x), g.inner x v v ≤ (C : ℝ) ^ 2 * ‖v‖ ^ 2) :
    LipschitzWith C (toWithMetric g) := by
  apply IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le_of_pseudoMetricSpace
    (I := I) (J := I) (M := M) (N := WithMetric g) contMDiff_toWithMetric
  intro z v
  exact norm_mfderiv_toWithMetric_le_mul (hg z v)

/-- A two-sided uniform tangent-metric comparison confines any minimizing segment of `g`
in the original metric. At time `t ∈ [0, 1]` its original distance from the start is at
most `C * D * t` times the original distance between the endpoints.
This is the confinement step used in the proof of Morgan and Tian,
*Ricci Flow and the Poincaré Conjecture*, Theorem 1.36. -/
theorem _root_.TauCeti.IsGeodesicSegment.dist_ofWithMetric_le
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    [PseudoMetricSpace (WithMetric g)] [IsRiemannianManifold I (WithMetric g)]
    {C D : ℝ≥0}
    (hlower : ∀ x (v : TangentSpace I x), ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * g.inner x v v)
    (hupper : ∀ x (v : TangentSpace I x), g.inner x v v ≤ (D : ℝ) ^ 2 * ‖v‖ ^ 2)
    {x y : M} {γ : ℝ → WithMetric g} {t : ℝ}
    (hseg : IsGeodesicSegment γ (toWithMetric g x) (toWithMetric g y))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t).ofWithMetric ≤ (C : ℝ) * D * t * dist x y := by
  have hle := (lipschitzWith_ofWithMetric_of_pseudoMetricSpace hlower).dist_le_mul
    (toWithMetric g x) (γ t)
  have hend := (lipschitzWith_toWithMetric_of_pseudoMetricSpace hupper).dist_le_mul x y
  rw [hseg.dist_source_apply ht, ofWithMetric_toWithMetric] at hle
  calc
    dist x (γ t).ofWithMetric ≤ (C : ℝ) * (t * dist (toWithMetric g x) (toWithMetric g y)) := hle
    _ ≤ (C : ℝ) * (t * (D * dist x y)) := by
      have ht₀ : 0 ≤ t := ht.1
      gcongr
    _ = (C : ℝ) * D * t * dist x y := by ring

end FiniteDistance

end TauCeti.WithMetric

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}

/-- The intrinsic extended distance in the metric copy agrees with the distance
on the manifold equipped with the same bundled metric. -/
theorem riemannianEDist_toWithMetric_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (x y : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    riemannianEDist I (toWithMetric g x) (toWithMetric g y) = riemannianEDist I x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [coe_riemannianIsometry_symm] using
    (riemannianIsometry g).symm.riemannianEDist_eq x y

section RealDistance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M]

/-- The real-valued distance in the metric copy is the intrinsic metric-space distance. -/
theorem toReal_riemannianEDist_toWithMetric_eq_dist
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x y : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff, g.inner_eq⟩
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
    letI : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    (riemannianEDist I (toWithMetric g x) (toWithMetric g y)).toReal = dist x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, g.inner_eq⟩
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  rw [riemannianEDist_toWithMetric_eq g, IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]

end RealDistance

/-- Multiplying a bundled metric by `c²`, for `c > 0`, multiplies its intrinsic extended
distances by `c`, including infinite distances between components. -/
theorem riemannianEDist_rescale_const_sq
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    riemannianEDist I
        (toWithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)) x)
        (toWithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)) y) =
      ENNReal.ofReal c * riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C : ℝ≥0 := NNReal.mk c hc.le
  have hC : C ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    simpa only [C, NNReal.coe_mk] using hc.ne'
  have hnew := riemannianEDist_toWithMetric_eq_mul
    (g := g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)) hC
    (fun x v ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner]
      simp only [C, NNReal.coe_mk]
      rw [← g.inner_riemannianBundle, real_inner_self_eq_norm_sq]) x y
  rw [riemannianEDist_toWithMetric_eq g, hnew]
  dsimp only [C]
  rw [ENNReal.ofReal_eq_coe_nnreal hc.le]

/-- Multiplying a bundled Riemannian metric by a positive constant preserves and reflects
completeness for its intrinsic extended distance. -/
@[simp] theorem completeSpace_rescale_const_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [RegularSpace M]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {c : ℝ} (hc : 0 < c) :
    letI : PseudoEMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    letI : PseudoEMetricSpace (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const
      (fun _ ↦ hc))) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) ↔
      CompleteSpace (WithMetric g) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let C : ℝ≥0 := NNReal.mk (Real.sqrt c) (Real.sqrt_nonneg c)
  let D : ℝ≥0 := NNReal.mk (Real.sqrt (c⁻¹)) (Real.sqrt_nonneg _)
  apply WithMetric.completeSpace_withMetric_iff_of_inner_le (g := g) (g' := g') (C := C) (D := D)
  · intro x v
    dsimp only [g', C, NNReal.coe_mk]
    rw [rescale_inner, Real.sq_sqrt hc.le]
  · intro x v
    dsimp only [g', D, NNReal.coe_mk]
    rw [rescale_inner, Real.sq_sqrt (inv_pos.2 hc).le, inv_mul_cancel_left₀ hc.ne']

end Bundle.ContMDiffRiemannianMetric

end
