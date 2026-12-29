/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Maps close to an embedding in `C¹` are embeddings

Let `M` be a compact manifold and `u₀ : M → N` an injective immersion. This file proves that a map
`M → N` which is close to `u₀` in the `C¹` topology is again an injective immersion, hence a smooth
embedding if it is smooth.

Closeness is expressed by a family of maps `u i : M → N` and a filter `l` on the index set: the
`u i` converge to `u₀` in `C¹` along `l`. The convergence of values is the convergence of
`(i, x') ↦ u i x'` to `u₀ x` as `i` tends to `l` and `x'` to `x`, for every `x`. The convergence of
derivatives is read in one pair of charts around each point, in the same joint sense. For a compact
source this is uniform convergence of the maps and of their first derivatives, and no metric is
needed.

The proof compares pairs of points. Near a pair of distinct points `u i` separates them because the
values converge. Near a pair `(x, x)` it is injective by the mean value inequality, since in a chart
its derivative is close to one injective linear map
(`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`). Compactness of `M × M` makes both
uniform.

## Main results

* `TauCeti.eventually_injective_and_forall_injective_mfderiv`: maps `C¹`-close to an injective
  immersion of a compact manifold are injective immersions.
* `TauCeti.eventually_isSmoothEmbedding`: smooth maps `C¹`-close to a smooth embedding of a
  compact manifold are smooth embeddings.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Chapter 2, Theorem 1.4.
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- **Maps with derivative close to an injective linear map are uniformly locally injective.** Let
`f i` be maps between normed spaces which are differentiable near `z₀` for `i` near `l`, and whose
derivatives `D (f i) z` converge to an injective linear map as `i` tends to `l` and `z` to `z₀`.
Then `f i` is injective on one neighbourhood of `z₀` for all `i` near `l`. -/
theorem eventually_injOn_of_tendsto_fderiv {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {l : Filter ι} {f : ι → E → F} {z₀ : E} {A : E →L[ℝ] F} (hA : Injective A)
    (hd : ∀ᶠ q : ι × E in l ×ˢ 𝓝 z₀, DifferentiableAt ℝ (f q.1) q.2)
    (hf : Tendsto (fun q : ι × E ↦ fderiv ℝ (f q.1) q.2) (l ×ˢ 𝓝 z₀) (𝓝 A)) :
    ∃ t ∈ 𝓝 z₀, ∀ᶠ i in l, InjOn (f i) t := by
  obtain ⟨P, hP⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  let P' : F →L[ℝ] E := LinearMap.toContinuousLinearMap P
  have hPA : LeftInverse P' A := fun v ↦ LinearMap.congr_fun hP v
  have hclose : ∀ᶠ q : ι × E in l ×ˢ 𝓝 z₀, ‖P'‖ * ‖fderiv ℝ (f q.1) q.2 - A‖ ≤ 1 / 2 := by
    have h : Tendsto (fun q : ι × E ↦ ‖P'‖ * ‖fderiv ℝ (f q.1) q.2 - A‖) (l ×ˢ 𝓝 z₀) (𝓝 0) := by
      simpa using (hf.sub_const A).norm.const_mul ‖P'‖
    exact (h.eventually_lt_const (by norm_num)).mono fun _ ↦ le_of_lt
  obtain ⟨p, hp, r, hr, h⟩ := eventually_prod_iff.1 (hd.and hclose)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hr
  refine ⟨Metric.ball z₀ ε, Metric.ball_mem_nhds _ hε, hp.mono fun i hi ↦ ?_⟩
  exact ((convex_ball z₀ ε).injOn_and_injective_of_norm_hasFDerivWithin_sub_le hPA
    (fun z hz ↦ (h hi (hball z hz)).1.hasFDerivAt.hasFDerivWithinAt)
    fun z hz ↦ (h hi (hball z hz)).2).1

variable {ι E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {l : Filter ι} {u : ι → M → N} {u₀ : M → N}

section Local

variable [IsManifold I 1 M] [IsManifold I' 1 N] {x c : M} {A : E →L[ℝ] E'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The reading of a differentiable map `f` in the charts at `c` and `d` is differentiable, and its
derivative is injective exactly when the manifold derivative of `f` is. -/
private theorem differentiableAt_reading_and_injective_fderiv_iff {f : M → N}
    {d : N} {y : M} (hc : y ∈ (chartAt H c).source) (hd : f y ∈ (chartAt H' d).source)
    (hf : MDifferentiableAt I I' f y) :
    DifferentiableAt ℝ (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y) ∧
      (Injective (fderiv ℝ (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y)) ↔
        Injective (mfderiv I I' f y)) := by
  have hy : y ∈ (extChartAt I c).source := by rwa [extChartAt_source]
  have hinv : (extChartAt I c).symm (extChartAt I c y) = y := (extChartAt I c).left_inv hy
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I c).symm (extChartAt I c y) :=
    ((contMDiffOn_extChartAt_symm (n := 1) c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt I c).map_source hy))).mdifferentiableAt
        one_ne_zero
  have hext : MDifferentiableAt I' 𝓘(ℝ, E') (extChartAt I' d) (f y) :=
    mdifferentiableAt_extChartAt hd
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E')
      (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y) :=
    MDifferentiableAt.comp_of_eq (y := f y) _ hext
      (MDifferentiableAt.comp_of_eq (y := y) _ hf hsymm hinv) (congrArg f hinv)
  refine ⟨hR.differentiableAt, ?_⟩
  -- Near `y` the reading, composed with the chart at `c`, is the chart at `d` after `f`.
  have heq : (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) ∘ extChartAt I c =ᶠ[𝓝 y]
      extChartAt I' d ∘ f := by
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hy] with z hz
    simp only [comp_apply, (extChartAt I c).left_inv hz]
  have hcomp := (mfderiv_comp y hR (mdifferentiableAt_extChartAt hc)).symm.trans
    (heq.mfderiv_eq.trans (mfderiv_comp y hext hf))
  have hbij := (isInvertible_mfderiv_extChartAt (I := I) hy).bijective
  have hinj' := (isInvertible_mfderiv_extChartAt (I := I') (x := d) (y := f y)
    (by rwa [extChartAt_source])).injective
  have h1 : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E')
      (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y)) ↔
        Injective (mfderiv I I' f y) := by
    refine (Injective.of_comp_iff' _ hbij).symm.trans (Iff.trans ?_ (hinj'.of_comp_iff _))
    exact iff_of_eq (congrArg Injective (congrArg DFunLike.coe hcomp))
  refine Iff.trans ?_ h1
  rw [mfderiv_eq_fderiv]
  exact ((NormedSpace.fromTangentSpace _).symm.injective.of_comp_iff _).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Near `x`, for `i` near `l`, the reading of `u i` in the charts at `c` and at `u₀ x` is
differentiable, and its derivative is injective only if the manifold derivative of `u i` is. -/
private theorem eventually_differentiableAt_and_injective_mfderiv (hc : x ∈ (chartAt H c).source)
    (hu : Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hdiff : ∀ᶠ i in l, MDifferentiable I I' (u i)) :
    ∀ᶠ q : ι × M in l ×ˢ 𝓝 x, DifferentiableAt ℝ
        (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) (extChartAt I c q.2) ∧
      (Injective (fderiv ℝ (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm)
        (extChartAt I c q.2)) ↔ Injective (mfderiv I I' (u q.1) q.2)) := by
  filter_upwards [tendsto_snd.eventually ((chartAt H c).open_source.mem_nhds hc),
    hu.eventually ((chartAt H' (u₀ x)).open_source.mem_nhds (mem_chart_source H' (u₀ x))),
    tendsto_fst.eventually hdiff] with q hq hq' hd
  exact differentiableAt_reading_and_injective_fderiv_iff hq hq' (hd q.2)

/-- Near `x`, and for `i` near `l`, the maps `u i` are immersions and are injective on one
neighbourhood of `x`, if their readings in charts at `x` and `u₀ x` converge in `C¹` to a map with
injective derivative. -/
private theorem eventually_injective_mfderiv_and_eq (hc : x ∈ (chartAt H c).source)
    (hu : Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hdiff : ∀ᶠ i in l, MDifferentiable I I' (u i)) (hA : Injective A)
    (hd : Tendsto (fun q : ι × E ↦
      fderiv ℝ (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x)) (𝓝 A)) :
    (∀ᶠ q : ι × M in l ×ˢ 𝓝 x, Injective (mfderiv I I' (u q.1) q.2)) ∧
      ∀ᶠ q : ι × (M × M) in l ×ˢ 𝓝 (x, x), u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2 := by
  have hloc := eventually_differentiableAt_and_injective_mfderiv (I := I) (I' := I') hc hu hdiff
  have hx₀ : x ∈ (extChartAt I c).source := by rwa [extChartAt_source]
  -- Charts carry neighbourhoods of `x` to neighbourhoods of its image and back.
  have hmap : Tendsto (fun q : ι × M ↦ (q.1, extChartAt I c q.2)) (l ×ˢ 𝓝 x)
      (l ×ˢ 𝓝 (extChartAt I c x)) :=
    tendsto_id.prodMap (continuousAt_extChartAt' hx₀)
  have hback : Tendsto (fun q : ι × E ↦ (q.1, (extChartAt I c).symm q.2))
      (l ×ˢ 𝓝 (extChartAt I c x)) (l ×ˢ 𝓝 x) := by
    refine tendsto_id.prodMap ?_
    simpa only [ContinuousAt, (extChartAt I c).left_inv hx₀] using
      continuousAt_extChartAt_symm'' ((extChartAt I c).map_source hx₀)
  refine ⟨?_, ?_⟩
  · filter_upwards [hloc, (hd.comp hmap).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      hA)] with q hq hq'
    exact hq.2.1 hq'
  have hdiff' : ∀ᶠ q : ι × E in l ×ˢ 𝓝 (extChartAt I c x), DifferentiableAt ℝ
      (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2 := by
    filter_upwards [hback.eventually hloc, tendsto_snd.eventually
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt I c).map_source hx₀))] with q hq hqt
    simpa only [(extChartAt I c).right_inv hqt] using hq.1
  obtain ⟨t, ht, hinj⟩ := eventually_injOn_of_tendsto_fderiv
    (f := fun i ↦ extChartAt I' (u₀ x) ∘ u i ∘ (extChartAt I c).symm) hA hdiff' hd
  have hfst : Tendsto (fun q : ι × (M × M) ↦ q.2.1) (l ×ˢ 𝓝 (x, x)) (𝓝 x) :=
    continuousAt_fst.tendsto.comp tendsto_snd
  have hsnd : Tendsto (fun q : ι × (M × M) ↦ q.2.2) (l ×ˢ 𝓝 (x, x)) (𝓝 x) :=
    continuousAt_snd.tendsto.comp tendsto_snd
  have ht' := (continuousAt_extChartAt' hx₀).tendsto.eventually ht
  have hsrc := (isOpen_extChartAt_source (I := I) c).mem_nhds hx₀
  filter_upwards [tendsto_fst.eventually hinj, hfst.eventually ht', hsnd.eventually ht',
    hfst.eventually hsrc, hsnd.eventually hsrc] with q hq h₁ h₂ hs₁ hs₂ heq
  refine (extChartAt I c).injOn hs₁ hs₂ (hq h₁ h₂ ?_)
  simp only [comp_apply, (extChartAt I c).left_inv hs₁, (extChartAt I c).left_inv hs₂, heq]

end Local

variable [CompactSpace M] [T2Space N]

/-- **Injective immersions of compact manifolds are open in the `C¹` topology.** Let `u₀ : M → N` be
an injective immersion of a compact manifold and let the maps `u i` converge to `u₀` in `C¹` as `i`
tends to `l`: the values `u i x'` converge to `u₀ x` as `i → l` and `x' → x`, and around each `x`,
in a chart at some point `c` of `M` and the chart at `u₀ x`, the derivatives of the readings of the
`u i` converge in the same sense to the derivative of the reading of `u₀`. Then for all `i` near `l`
the map `u i` is injective and its differential is injective at every point. -/
theorem eventually_injective_and_forall_injective_mfderiv [IsManifold I 1 M] [IsManifold I' 1 N]
    (hu₀ : MDifferentiable I I' u₀) (hinj : Injective u₀)
    (himm₀ : ∀ x, Injective (mfderiv I I' u₀ x)) (hdiff : ∀ᶠ i in l, MDifferentiable I I' (u i))
    (hu : ∀ x, Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hd : ∀ x, ∃ c, x ∈ (chartAt H c).source ∧
      Tendsto (fun q : ι × E ↦ fderiv ℝ (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x))
        (𝓝 (fderiv ℝ (extChartAt I' (u₀ x) ∘ u₀ ∘ (extChartAt I c).symm) (extChartAt I c x)))) :
    ∀ᶠ i in l, Injective (u i) ∧ ∀ x, Injective (mfderiv I I' (u i) x) := by
  have himm (x : M) : (∀ᶠ q : ι × M in l ×ˢ 𝓝 x, Injective (mfderiv I I' (u q.1) q.2)) ∧
      ∀ᶠ q : ι × (M × M) in l ×ˢ 𝓝 (x, x), u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2 := by
    obtain ⟨c, hc, hc'⟩ := hd x
    exact eventually_injective_mfderiv_and_eq hc (hu x) hdiff
      ((differentiableAt_reading_and_injective_fderiv_iff hc (mem_chart_source H' (u₀ x))
        (hu₀ x)).2.2 (himm₀ x)) hc'
  have h₁ : ∀ᶠ i in l, ∀ x, Injective (mfderiv I I' (u i) x) := by
    have h : {q : ι × M | Injective (mfderiv I I' (u q.1) q.2)} ∈ l ×ˢ 𝓝ˢ (univ : Set M) :=
      isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ ↦ (himm x).1
    exact (Eventually.curry h).mono fun i hi x ↦ hi.self_of_nhdsSet x (mem_univ x)
  have h₂ : ∀ᶠ i in l, ∀ p : M × M, u i p.1 = u i p.2 → p.1 = p.2 := by
    have h : {q : ι × (M × M) | u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2} ∈
        l ×ˢ 𝓝ˢ (univ : Set (M × M)) := by
      refine isCompact_univ.mem_prod_nhdsSet_of_forall fun ⟨x, y⟩ _ ↦ ?_
      rcases eq_or_ne x y with rfl | hxy
      · exact (himm x).2
      -- Distinct points have distinct images under `u₀`, which are separated by open sets.
      have hx := (hu x).comp (tendsto_id.prodMap (continuousAt_fst (p := (x, y))).tendsto)
      have hy := (hu y).comp (tendsto_id.prodMap (continuousAt_snd (p := (x, y))).tendsto)
      filter_upwards [(hx.prodMk_nhds hy).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds (hinj.ne hxy))] with q hq heq
      exact absurd heq hq
    exact (Eventually.curry h).mono fun i hi p ↦ hi.self_of_nhdsSet p (mem_univ p)
  filter_upwards [h₁, h₂] with i hi hi'
  exact ⟨fun x y hxy ↦ hi' (x, y) hxy, hi⟩

/-- **Embeddings of compact manifolds are open in the `C¹` topology.** Let `u₀ : M → N` be a `Cⁿ`
embedding of a compact manifold, `1 ≤ n`, and let the `Cⁿ` maps `u i` converge to `u₀` in `C¹` as
`i` tends to `l`, in the sense of `TauCeti.eventually_injective_and_forall_injective_mfderiv`. Then
`u i` is a `Cⁿ` embedding for all `i` near `l`. -/
theorem eventually_isSmoothEmbedding [I'.Boundaryless] {n : ℕ∞ω} (hn : 1 ≤ n) [IsManifold I n M]
    [IsManifold I' n N] (hu₀ : IsSmoothEmbedding I I' n u₀)
    (hdiff : ∀ᶠ i in l, ContMDiff I I' n (u i))
    (hu : ∀ x, Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hd : ∀ x, ∃ c, x ∈ (chartAt H c).source ∧
      Tendsto (fun q : ι × E ↦ fderiv ℝ (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x))
        (𝓝 (fderiv ℝ (extChartAt I' (u₀ x) ∘ u₀ ∘ (extChartAt I c).symm) (extChartAt I c x)))) :
    ∀ᶠ i in l, IsSmoothEmbedding I I' n (u i) := by
  have : IsManifold I 1 M := .of_le hn
  have : IsManifold I' 1 N := .of_le hn
  have hn0 : n ≠ 0 := (one_pos.trans_le hn).ne'
  filter_upwards [hdiff, eventually_injective_and_forall_injective_mfderiv (I := I) (I' := I')
    (hu₀.isImmersion.contMDiff.mdifferentiable hn0) hu₀.isEmbedding.injective
    (hu₀.isImmersion.mfderiv_injective hn0) (hdiff.mono fun i hi ↦ hi.mdifferentiable hn0) hu hd]
    with i hi h
  exact ⟨hi.isImmersion_of_injective_mfderiv hn h.2,
    (hi.continuous.isClosedEmbedding h.1).isEmbedding⟩

end TauCeti
