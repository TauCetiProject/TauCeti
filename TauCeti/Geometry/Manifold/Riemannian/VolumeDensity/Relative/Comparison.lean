/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Volume comparison under a change of metric

A bound by `c` on the ratio of tangent norms gives a bound by `c ^ dim M`
on relative volume density, and a lower bound by `c > 0` gives the lower bound `c ^ dim M`
(`Bundle.ContMDiffRiemannianMetric.pow_le_relativeVolumeDensity_of_inner_le`).
Integrating the density compares volumes for the two metrics on a common measurable set.
On a compact manifold such a bound always exists, so the volume of one metric is at most a multiple
of the volume of another
(`Bundle.ContMDiffRiemannianMetric.exists_riemannianVolume_le_smul_riemannianVolume`).

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n n' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))

namespace Bundle.ContMDiffRiemannianMetric

/-- A pointwise quadratic-form comparison bounds the relative volume density by the
dimension power of the tangent norm factor. -/
theorem relativeVolumeDensity_le_pow_of_inner_le {x : M} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : TangentSpace I x, g'.inner x v v ≤ c ^ 2 * g.inner x v v) :
    relativeVolumeDensity g g' x ≤ c ^ Module.finrank ℝ E := by
  let y := WithMetric.toWithMetric g x
  let y' := WithMetric.toWithMetric g' x
  let b := stdOrthonormalBasis ℝ (TangentSpace I y)
  let ι := Fin (Module.finrank ℝ (TangentSpace I y))
  -- The tangent spaces at y, y', and x are definitionally E, so the same basis vectors
  -- can be used with each metric.
  let b₀ : Module.Basis ι ℝ (TangentSpace I x) := b.toBasis
  let v (i : ι) : TangentSpace I y' := b i
  have hg (i j : ι) : g.inner x (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
    have hb := b.inner_eq_ite i j
    exact (WithMetric.inner_toWithMetric g x (b i) (b j)).symm.trans hb
  have hg' (i j : ι) : ⟪v i, v j⟫_ℝ = g'.inner x (b₀ i) (b₀ j) :=
    WithMetric.inner_toWithMetric g' x (v i) (v j)
  have hnorm (i : ι) : ‖v i‖ ^ 2 ≤ c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hg']
    simpa only [hg i i, ite_true, mul_one] using h (b₀ i)
  have hGram : (Matrix.of fun i j ↦ g'.inner x (b₀ i) (b₀ j)) = Matrix.gram ℝ v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.gram_apply, hg']
  rw [b₀.relativeVolumeDensity_eq_sqrt_det_of_orthonormal (g := g) (g' := g') hg, hGram]
  apply (Real.sqrt_le_iff.2 ⟨pow_nonneg hc _, ?_⟩)
  have hdim : Fintype.card ι = Module.finrank ℝ E := by
    simpa only [ι, Fintype.card_fin] using (TauCeti.finrank_tangentSpace (I := I) y)
  simpa only [RCLike.re_to_real, hdim, ← pow_mul, Nat.mul_comm 2] using
    Matrix.re_det_gram_le_pow (𝕜 := ℝ) hnorm

/-- A pointwise lower bound for the quadratic form of `g'` by `c ^ 2` times that of `g` bounds the
relative volume density from below by the dimension power of `c`. -/
theorem pow_le_relativeVolumeDensity_of_inner_le {x : M} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : TangentSpace I x, c ^ 2 * g.inner x v v ≤ g'.inner x v v) :
    c ^ Module.finrank ℝ E ≤ relativeVolumeDensity g g' x := by
  have hle := g'.relativeVolumeDensity_le_pow_of_inner_le g (x := x) (inv_nonneg.mpr hc.le)
    fun v ↦ by
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hc 2)]
      exact h v
  rwa [← inv_relativeVolumeDensity g g', inv_pow,
    inv_le_inv₀ (relativeVolumeDensity_pos g g' x) (pow_pos hc _)] at hle

/-- **Comparison of the volumes of two metrics.** On a compact manifold the Riemannian volume of a
metric `g'` is at most a constant multiple of that of a metric `g`. -/
theorem exists_riemannianVolume_le_smul_riemannianVolume
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    ∃ C : ℝ≥0, 0 < C ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
       riemannianVolume I M) ≤
      C • (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       riemannianVolume I M) := by
  obtain ⟨A, hA, hle⟩ := g'.toContinuousRiemannianMetric.exists_inner_le_mul_inner
    g.toContinuousRiemannianMetric (isCompact_univ (X := M))
  have hJ (x : M) : relativeVolumeDensity g g' x ≤ √A ^ Module.finrank ℝ E :=
    g.relativeVolumeDensity_le_pow_of_inner_le g' (Real.sqrt_nonneg A) fun v ↦ by
      rw [Real.sq_sqrt hA.le]
      exact hle x (Set.mem_univ x) v
  refine ⟨(√A ^ Module.finrank ℝ E).toNNReal, by positivity, ?_⟩
  rw [g.riemannianVolume_eq_withDensity_relativeVolumeDensity g']
  refine (withDensity_mono (Filter.Eventually.of_forall fun x ↦
    ENNReal.ofReal_le_ofReal (hJ x))).trans (le_of_eq ?_)
  rw [withDensity_const, ENNReal.smul_def, ENNReal.ofReal]

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The volume of the same measurable set in two metric copies is compared by
any upper bound for the relative density on the set. -/
theorem riemannianVolume_preimage_ofWithMetric_le_mul_of_relativeVolumeDensity_le
    {s : Set M} (hs : MeasurableSet s) (C : ℝ≥0∞)
    (h : ∀ x ∈ s, ENNReal.ofReal (relativeVolumeDensity g g' x) ≤ C) :
    riemannianVolume I (WithMetric g') (WithMetric.ofWithMetric ⁻¹' s) ≤
      C * riemannianVolume I (WithMetric g) (WithMetric.ofWithMetric ⁻¹' s) := by
  let f : WithMetric g → WithMetric g' := fun x ↦ WithMetric.toWithMetric g' x.ofWithMetric
  have hf : Measurable f :=
    (WithMetric.measurableEmbedding_toWithMetric_ofWithMetric g g').measurable
  have hm : MeasurableSet ((WithMetric.ofWithMetric : WithMetric g' → M) ⁻¹' s) :=
    (WithMetric.measurableEmbedding_ofWithMetric g').measurable hs
  have hm' : MeasurableSet ((WithMetric.ofWithMetric : WithMetric g → M) ⁻¹' s) :=
    (WithMetric.measurableEmbedding_ofWithMetric g).measurable hs
  have hpre : f ⁻¹' (WithMetric.ofWithMetric ⁻¹' s) =
      (WithMetric.ofWithMetric : WithMetric g → M) ⁻¹' s := by
    ext x
    simp [f]
  rw [g.riemannianVolume_eq_map_withDensity_relativeVolumeDensity g', Measure.map_apply hf hm,
    hpre, withDensity_apply _ hm', ← setLIntegral_const]
  exact setLIntegral_mono' hm' fun x hx ↦ h x.ofWithMetric hx

/-- If the quadratic form of `g'` is pointwise bounded by `c ^ 2` times that of `g` on a
measurable set, its `g'`-volume is at most `c ^ finrank ℝ E` times its `g`-volume. -/
theorem riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le
    {s : Set M} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ∀ v : TangentSpace I x, g'.inner x v v ≤ c ^ 2 * g.inner x v v) :
    riemannianVolume I (WithMetric g') (WithMetric.ofWithMetric ⁻¹' s) ≤
      ENNReal.ofReal c ^ Module.finrank ℝ E *
        riemannianVolume I (WithMetric g) (WithMetric.ofWithMetric ⁻¹' s) := by
  apply g.riemannianVolume_preimage_ofWithMetric_le_mul_of_relativeVolumeDensity_le g' hs
  intro x hx
  rw [← ENNReal.ofReal_pow hc]
  exact ENNReal.ofReal_le_ofReal (g.relativeVolumeDensity_le_pow_of_inner_le g' hc (h x hx))

end Bundle.ContMDiffRiemannianMetric
