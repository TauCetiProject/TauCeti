/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Semicontinuity.ClosedGraph
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.NoetherianSpace

/-!
# Examples: closed graphs and upper hemicontinuity

The closed graph theorem for correspondences (`TauCeti.isClosed_graph_iff_upperHemicontinuous`)
says that into a compact regular space, in particular into a compact Hausdorff space, a
correspondence `φ : α → Set β` has a closed graph `{p | p.2 ∈ φ p.1}` if and only if it is upper
hemicontinuous with closed values. Upper hemicontinuity is Mathlib's topological
`UpperHemicontinuous`: for every open `G ⊇ φ x`, the values `φ x'` lie in `G` for `x'` near `x`.
This file tests the theorem and its hypotheses on correspondences of the real line and the plane.

* *An example.* The correspondence `x ↦ [0, x]` of `ℝ` has a closed graph and its values near
  each point lie in a fixed compact interval, so it is upper hemicontinuous
  (`upperHemicontinuous_Icc_zero`). Its values at negative points are empty, which the topological
  definition allows; under Berge's convention, which asks for nonempty compact values, it would
  not be upper hemicontinuous.
* *Compactness of the codomain is needed for a closed graph to give upper hemicontinuity.* The
  correspondence `x ↦ {x⁻¹}` of `ℝ`, with `φ 0 = {0}` since `0⁻¹ = 0` in Lean, has a closed graph
  and compact values, but the open set `(-1, 1) ⊇ φ 0` contains no `φ x` with `0 < |x| < 1`
  (`not_forall_upperHemicontinuous_of_isClosed_graph`).
* *Regularity of the codomain is needed for the converse, even in a compact `T1` space.* Give `ℕ`
  the cofinite topology, which is compact and `T1` but not Hausdorff, and send `x : ℝ` to the set
  of `n` with `n⁻¹ = x`: so `φ 0 = {0}`, `φ (1 / n) = {n}` for `n ≥ 1`, and every other value is
  empty. Its values are finite, hence closed, and it is upper hemicontinuous, because `n ↦ n⁻¹`
  maps the closed sets of the cofinite topology, the finite sets and `ℕ`, to closed subsets of `ℝ`.
  But `(1 / n, n)` converges to `(0, 1)`, as every cofinite set contains all large `n`, and
  `1 ∉ φ 0`, so the graph is not closed (`not_forall_isClosed_graph_of_upperHemicontinuous`).
* *A closed graph does not give lower hemicontinuity.* The correspondence with `φ 0 = [0, 1]` and
  `φ x = {0}` for `x ≠ 0` has a closed graph, made of a segment and a line, and values in `[0, 1]`;
  the open set `(1 / 2, ∞)` meets `φ 0` and no `φ x` with `x ≠ 0`
  (`not_forall_lowerHemicontinuous_of_isClosed_graph`).
* *The topological definition is stronger than the metric one.* The correspondence of `ℝ²` sending
  `x` to the quadrant `Iic x` of points below it in both coordinates satisfies the metric form of
  upper hemicontinuity: for every `ε > 0`, `φ x'` lies in the `ε`-thickening of `φ x` for `x'` near
  `x`. But the open set `{p | -1 < p.1 * p.2}` contains `φ 0` and no value at `(δ, δ)` with
  `δ > 0`, since that value contains `(-2 / δ, δ)`
  (`not_forall_upperHemicontinuous_of_eventually_subset_thickening`). The values here are
  unbounded.

## References

* Kim C. Border, *Introduction to Correspondences*, lecture notes, Caltech, 2016: Definition 14
  and Example 13 (pp. 5–6), Example 18 and Proposition 19 (p. 7).
-/

public section

open Set Filter Topology TauCeti

namespace TauCeti.Examples.ClosedGraph

/-- The correspondence `x ↦ [0, x]` of the real line is upper hemicontinuous: its graph
`{p | 0 ≤ p.2 ≤ p.1}` is closed, and near `x` its values lie in the compact interval
`[0, x + 1]`. Its values at negative points are empty. -/
theorem upperHemicontinuous_Icc_zero : UpperHemicontinuous fun x : ℝ ↦ Icc 0 x := by
  have hgraph : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc 0 p.1} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_fst)
  refine fun x ↦ upperHemicontinuousAt_of_isClosed_graph hgraph
    (isCompact_Icc (a := 0) (b := x + 1)) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (lt_add_one x))] with x' hx'
  exact Icc_subset_Icc_right hx'.le

/-- **Compactness of the codomain is needed for a closed graph to give upper hemicontinuity.** The
correspondence `x ↦ {x⁻¹}` of `ℝ`, whose value at `0` is `{0}`, has the closed graph
`{p | p.1 * p.2 = 1} ∪ {0}` and compact values, but is not upper hemicontinuous at `0`: no value
`φ x` with `0 < x < 1` lies in the open set `(-1, 1) ⊇ φ 0`. Compare
`TauCeti.upperHemicontinuous_of_isClosed_graph`, which assumes a compact codomain. -/
theorem not_forall_upperHemicontinuous_of_isClosed_graph :
    ¬ ∀ φ : ℝ → Set ℝ, IsClosed {p : ℝ × ℝ | p.2 ∈ φ p.1} → (∀ x, IsCompact (φ x)) →
      UpperHemicontinuous φ := by
  intro h
  have hgraph : {p : ℝ × ℝ | p.2 ∈ ({p.1⁻¹} : Set ℝ)} = {p | p.1 * p.2 = 1} ∪ {0} := by
    ext ⟨x, y⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Prod.ext_iff, eq_comm]
    · simp [hx, mul_eq_one_iff_inv_eq₀ hx, eq_comm (a := y)]
  have hφ := h (fun x ↦ {x⁻¹})
    (hgraph ▸ (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union
      isClosed_singleton) fun _ ↦ isCompact_singleton
  have hev := upperHemicontinuousAt_iff_forall_isOpen.1 (hφ 0) (Ioo (-1) 1) isOpen_Ioo (by simp)
  obtain ⟨x, hx, hx'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (tendsto_inv_nhdsGT_zero.eventually_ge_atTop 1)).exists (f := 𝓝[>] (0 : ℝ))
  exact (hx (mem_singleton _)).2.not_ge hx'

/-- **Regularity of the codomain is needed for upper hemicontinuity to give a closed graph, even in
a compact `T1` space.** In `ℕ` with the cofinite topology, the correspondence of `ℝ` sending `x` to
`{n | (n : ℝ)⁻¹ = x}` (so `0 ↦ {0}` and `1 / n ↦ {n}`) is upper hemicontinuous with finite, hence
closed, values, but its graph is not closed: `(1 / n, n) → (0, 1)` and `1 ∉ φ 0`. Compare
`UpperHemicontinuous.isClosed_graph`, which assumes a regular codomain. -/
theorem not_forall_isClosed_graph_of_upperHemicontinuous :
    ¬ ∀ (β : Type) [TopologicalSpace β] [CompactSpace β] [T1Space β] (φ : ℝ → Set β),
      UpperHemicontinuous φ → (∀ x, IsClosed (φ x)) → IsClosed {p : ℝ × β | p.2 ∈ φ p.1} := by
  intro h
  -- `φ x` is the fibre of `g : n ↦ n⁻¹` over `x`; it is upper hemicontinuous because `g` is a
  -- closed map, the closed sets of the cofinite topology being the finite sets and `univ`.
  let g : CofiniteTopology ℕ → ℝ := fun n ↦ ((CofiniteTopology.of.symm n : ℕ) : ℝ)⁻¹
  have hg : Function.Injective g := fun m n hmn ↦ by
    simpa [g] using hmn
  have hrange : range g = insert 0 (range fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [insert_eq_of_mem (mem_range.2 ⟨0, by simp⟩)]
    exact CofiniteTopology.of.symm.surjective.range_comp fun n : ℕ ↦ (n : ℝ)⁻¹
  have hclosed : IsClosedMap g := by
    intro s hs
    rcases CofiniteTopology.isClosed_iff.1 hs with rfl | hs
    · rw [image_univ, hrange]
      exact tendsto_inv_atTop_nhds_zero_nat.isCompact_insert_range.isClosed
    · exact (hs.image g).isClosed
  have hgraph := h (CofiniteTopology ℕ) (fun x ↦ g ⁻¹' {x})
    (isClosedMap_iff_upperHemicontinuous.1 hclosed)
    fun x ↦ ((finite_singleton x).preimage hg.injOn).isClosed
  have ht : Tendsto (fun n : ℕ ↦ (g (CofiniteTopology.of n), CofiniteTopology.of n)) atTop
      (𝓝 (0, CofiniteTopology.of 1)) := by
    refine (tendsto_inv_atTop_nhds_zero_nat.congr fun n ↦ by simp [g]).prodMk_nhds ?_
    rw [CofiniteTopology.nhds_eq, ← Nat.cofinite_eq_atTop]
    exact (CofiniteTopology.of.injective.tendsto_cofinite).mono_right le_sup_right
  have := hgraph.mem_of_tendsto ht (.of_forall fun n ↦ rfl)
  simp [g] at this

/-- **A closed graph does not give lower hemicontinuity.** The correspondence of `ℝ` with
`φ 0 = [0, 1]` and `φ x = {0}` for `x ≠ 0` has the closed graph `{0} × [0, 1] ∪ ℝ × {0}` and values
in the compact set `[0, 1]`, so it is upper hemicontinuous by
`TauCeti.upperHemicontinuousAt_of_isClosed_graph`; but it is not lower hemicontinuous at
`0`, since the open set `(1 / 2, ∞)` meets `φ 0` and no `φ x` with `x ≠ 0`. -/
theorem not_forall_lowerHemicontinuous_of_isClosed_graph :
    ¬ ∀ φ : ℝ → Set ℝ, IsClosed {p : ℝ × ℝ | p.2 ∈ φ p.1} → (∀ x, φ x ⊆ Icc 0 1) →
      LowerHemicontinuous φ := by
  intro h
  let φ : ℝ → Set ℝ := fun x ↦ if x = 0 then Icc 0 1 else {0}
  have hgraph : {p : ℝ × ℝ | p.2 ∈ φ p.1} = ({0} ×ˢ Icc 0 1) ∪ (univ ×ˢ {0}) := by
    ext ⟨x, y⟩
    by_cases hx : x = 0
    · simp only [φ, hx, ite_true, mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff,
        mem_univ, true_and]
      exact (or_iff_left_of_imp fun hy ↦ by norm_num [hy]).symm
    · simp [φ, hx]
  have hφ := h φ (hgraph ▸ (isClosed_singleton.prod isClosed_Icc).union
    (isClosed_univ.prod isClosed_singleton)) fun x ↦ by
      by_cases hx : x = 0 <;> simp [φ, hx]
  have hev := lowerHemicontinuousAt_iff.1 (hφ 0) (Ioi (1 / 2)) isOpen_Ioi
    ⟨1, by simp [φ], by norm_num⟩
  obtain ⟨x, ⟨y, hy, hy'⟩, hx⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  simp only [φ, ite_eq_right (show x ≠ 0 from hx), mem_singleton_iff] at hy
  norm_num [hy] at hy'

/-- **Upper hemicontinuity is stronger than its metric form.** The correspondence `x ↦ Iic x` of
`ℝ × ℝ`, sending a point to the points below it in both coordinates, satisfies the metric form of
upper hemicontinuity: for every `ε > 0`, `φ x'` lies in the `ε`-thickening of `φ x` for all `x'`
near `x`. It is not upper hemicontinuous at `0`: the open set `{p | -1 < p.1 * p.2}` contains
`Iic 0`, and for `δ > 0` the value `Iic (δ, δ)` contains `(-2 / δ, δ)`, which lies outside it. -/
theorem not_forall_upperHemicontinuous_of_eventually_subset_thickening :
    ¬ ∀ φ : ℝ × ℝ → Set (ℝ × ℝ),
      (∀ x, ∀ ε > 0, ∀ᶠ x' in 𝓝 x, φ x' ⊆ Metric.thickening ε (φ x)) →
        UpperHemicontinuous φ := by
  intro h
  have hφ := h Iic fun x ε hε ↦ by
    filter_upwards [Metric.ball_mem_nhds x hε] with x' hx' y hy
    -- Shifting `y ≤ x'` down by `dist x' x` in both coordinates lands below `x`.
    have h1 : x'.1 - x.1 ≤ dist x' x := (le_abs_self _).trans <| by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have h2 : x'.2 - x.2 ≤ dist x' x := (le_abs_self _).trans <| by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    refine Metric.mem_thickening_iff.2 ⟨y - (dist x' x, dist x' x), ⟨?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_sub]
      linarith [hy.1]
    · simp only [Prod.snd_sub]
      linarith [hy.2]
    · have hd : dist y (y - (dist x' x, dist x' x)) = dist x' x := by
        simp [Prod.dist_eq (x := y), Real.dist_eq, abs_of_nonneg dist_nonneg]
      exact hd.trans_lt hx'
  have hev := upperHemicontinuousAt_iff_forall_isOpen.1 (hφ 0) {p | -1 < p.1 * p.2}
    (isOpen_lt continuous_const (continuous_fst.mul continuous_snd)) fun p hp ↦ by
      have := mul_nonneg_of_nonpos_of_nonpos hp.1 hp.2
      simp only [mem_ofPred_eq]
      linarith
  have ht : Tendsto (fun δ : ℝ ↦ (δ, δ)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.prodMk continuous_id).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδpos⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
  have hmem : ((-2 / δ, δ) : ℝ × ℝ) ∈ Iic (δ, δ) :=
    ⟨(div_neg_of_neg_of_pos (by norm_num) hδpos).le.trans hδpos.le, le_rfl⟩
  have := hδ hmem
  simp only [mem_ofPred_eq, div_mul_cancel₀ _ (ne_of_gt hδpos)] at this
  norm_num at this

end TauCeti.Examples.ClosedGraph
