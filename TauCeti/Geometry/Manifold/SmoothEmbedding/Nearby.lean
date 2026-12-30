/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Family
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Injective
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Injectivity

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
(`TauCeti.exists_mem_nhds_eventually_injOn_of_tendsto_fderiv`). Compactness of `M × M` makes both
uniform (`IsCompact.eventually_forall_eq_of_tendsto`).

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

variable {𝕜 ι E H M E' H' N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {l : Filter ι} {u : ι → M → N} {u₀ : M → N}

section Local

variable [IsManifold I 1 M] [IsManifold I' 1 N] {x c : M} {A : E →L[𝕜] E'}

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'] in
/-- Near `x`, for `i` near `l`, the derivative of the reading of `u i` in the charts at `c` and at
`u₀ x` is injective if and only if the manifold derivative of `u i` is. -/
private theorem eventually_injective_fderiv_iff_injective_mfderiv (hc : x ∈ (chartAt H c).source)
    (hu : Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hdiff : ∀ᶠ i in l, MDifferentiable I I' (u i)) :
    ∀ᶠ q : ι × M in l ×ˢ 𝓝 x,
      Injective (fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm)
        (extChartAt I c q.2)) ↔ Injective (mfderiv I I' (u q.1) q.2) := by
  filter_upwards [tendsto_snd.eventually ((chartAt H c).open_source.mem_nhds hc),
    hu.eventually ((chartAt H' (u₀ x)).open_source.mem_nhds (mem_chart_source H' (u₀ x))),
    tendsto_fst.eventually hdiff] with q hq hq' hd
  simpa only [I.range_eq_univ, fderivWithin_univ] using
    (hd q.2).continuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
      (I := I) (I' := I') (β := c) (α := u₀ x) (by rwa [extChartAt_source])
      (by rwa [extChartAt_source])

/-- Near `x`, and for `i` near `l`, the maps `u i` are immersions and are injective on one
neighbourhood of `x`, if their readings in charts at `x` and `u₀ x` converge in `C¹` to a map with
injective derivative. -/
private theorem eventually_injective_mfderiv_and_eq (hc : x ∈ (chartAt H c).source)
    (hu : Tendsto (fun q : ι × M ↦ u q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (u₀ x)))
    (hdiff : ∀ᶠ i in l, MDifferentiable I I' (u i)) (hA : Injective A)
    (hd : Tendsto (fun q : ι × E ↦
      fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x)) (𝓝 A)) :
    (∀ᶠ q : ι × M in l ×ˢ 𝓝 x, Injective (mfderiv I I' (u q.1) q.2)) ∧
      ∀ᶠ q : ι × (M × M) in l ×ˢ 𝓝 (x, x), u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2 := by
  have hloc := eventually_injective_fderiv_iff_injective_mfderiv (I := I) (I' := I') hc hu hdiff
  have hx₀ : x ∈ (extChartAt I c).source := by rwa [extChartAt_source]
  -- The chart carries neighbourhoods of `x` to neighbourhoods of its image.
  have hmap : Tendsto (fun q : ι × M ↦ (q.1, extChartAt I c q.2)) (l ×ˢ 𝓝 x)
      (l ×ˢ 𝓝 (extChartAt I c x)) :=
    tendsto_id.prodMap (continuousAt_extChartAt' hx₀)
  refine ⟨?_, ?_⟩
  · filter_upwards [hloc, (hd.comp hmap).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      hA)] with q hq hq'
    exact hq.1 hq'
  obtain ⟨t, ht, hinj⟩ := exists_mem_nhds_eventually_injOn_of_tendsto_fderiv
    (f := fun i ↦ extChartAt I' (u₀ x) ∘ u i ∘ (extChartAt I c).symm)
    (.of_injective_of_finiteDimensional hA) hd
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
      Tendsto (fun q : ι × E ↦ fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x))
        (𝓝 (fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u₀ ∘ (extChartAt I c).symm) (extChartAt I c x)))) :
    ∀ᶠ i in l, Injective (u i) ∧ ∀ x, Injective (mfderiv I I' (u i) x) := by
  have himm (x : M) : (∀ᶠ q : ι × M in l ×ˢ 𝓝 x, Injective (mfderiv I I' (u q.1) q.2)) ∧
      ∀ᶠ q : ι × (M × M) in l ×ˢ 𝓝 (x, x), u q.1 q.2.1 = u q.1 q.2.2 → q.2.1 = q.2.2 := by
    obtain ⟨c, hc, hc'⟩ := hd x
    have h := (hu₀ x).continuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
      (I := I) (β := c) (by rwa [extChartAt_source]) (mem_extChartAt_source (I := I') (u₀ x))
    rw [I.range_eq_univ, fderivWithin_univ] at h
    exact eventually_injective_mfderiv_and_eq hc (hu x) hdiff (h.2 (himm₀ x)) hc'
  have h₁ : ∀ᶠ i in l, ∀ x, Injective (mfderiv I I' (u i) x) :=
    (isCompact_univ.eventually_forall_of_forall_eventually_prod fun x _ ↦ (himm x).1).mono
      fun _ hi x ↦ hi x (mem_univ x)
  have h₂ : ∀ᶠ i in l, ∀ p : M × M, u i p.1 = u i p.2 → p.1 = p.2 :=
    (isCompact_univ.eventually_forall_eq_of_tendsto (fun q _ ↦ ⟨hu q.1, hu q.2⟩)
      fun ⟨x, y⟩ _ hxy ↦ by
        obtain rfl : x = y := hinj hxy
        exact ⟨rfl, (himm x).2⟩).mono fun i hi p ↦ hi p (mem_univ p)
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
      Tendsto (fun q : ι × E ↦ fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u q.1 ∘ (extChartAt I c).symm) q.2)
        (l ×ˢ 𝓝 (extChartAt I c x))
        (𝓝 (fderiv 𝕜 (extChartAt I' (u₀ x) ∘ u₀ ∘ (extChartAt I c).symm) (extChartAt I c x)))) :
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
