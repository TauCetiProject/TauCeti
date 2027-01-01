/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.PerronRoot
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Functional
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

/-!
# Examples of graph-directed systems

## The golden-mean system

The golden-mean system is the graph-directed system on `ℝ` with the vertices `0`, `1` and three
edges of ratio `1/2`: the edge `0 → 0` with the map `x ↦ x/2`, the edge `0 → 1` with the map
`x ↦ x/2 + 1/2`, and the edge `1 → 0` with the map `x ↦ x/2`. In a walk in its graph the
vertex `1` is always followed by `0`. The graph is strongly connected.

An attractor `K` satisfies `K 0 = K 0/2 ∪ (K 1/2 + 1/2)` and `K 1 = K 0/2`. Substituting the second
equation in the first shows that `K 0` is the attractor of the iterated function system
`x ↦ x/2`, `x ↦ x/4 + 1/2`, whose ratios `1/2` and `1/4` are different.

The matrix of edge counts is `!![1, 1; 1, 0]`, whose spectral radius is the golden ratio `φ`. Since
all ratios are `1/2`, the Perron root at the exponent `β` is `(1/2) ^ β * φ`, and it is `1` exactly
at the exponent `log φ / log 2`.

## A single edge

For the graph with two vertices and one edge between them, the Perron root is `0` at every exponent.
So the results on the exponent at which the Perron root is `1` need a hypothesis on the graph; here
the target of the edge is the source of no edge.

## A cycle of two edges

For a graph-directed system on the cycle `0 → 1 → 0`, whose edges have the ratios `r` and `t`, the
weighted incidence matrix at the exponent `β` is `!![0, r ^ β; t ^ β, 0]` and the Perron root is
`(r * t) ^ (β / 2)`. It is `1` exactly at the exponent `0`, as for every graph in which each vertex
is the source of exactly one edge. The system `TauCeti.Examples.twoCycle` on `ℝ` has the edge
`0 → 1` with the map `x ↦ x/2` and the edge `1 → 0` with the map `x ↦ (x + 1)/3`. Its attractor is
the pair of points `1/5` and `2/5`: the composite `x ↦ (x + 1)/6` of the two maps fixes `1/5`.
-/

public section

open Function Set
open scoped Matrix goldenRatio

namespace TauCeti.Examples

/-- The golden-mean graph-directed system: the edges `0`, `1`, `2` run `0 → 0`, `0 → 1`, `1 → 0` and
carry the maps `x ↦ x/2`, `x ↦ x/2 + 1/2`, `x ↦ x/2`, all of ratio `1/2`. -/
noncomputable def goldenMean : GraphIFS (Fin 2) (Fin 3) ℝ where
  toFun := ![fun x ↦ x / 2, fun x ↦ x / 2 + 1 / 2, fun x ↦ x / 2]
  ratio _ := 1 / 2
  ratio_pos _ := by positivity
  ratio_lt_one _ := NNReal.half_lt_self one_ne_zero
  lipschitz e := by
    refine .of_dist_le_mul fun x y ↦ le_of_eq ?_
    fin_cases e <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring
  src := ![0, 0, 1]
  tgt := ![0, 1, 0]

/-- The iterated function system `x ↦ x/2`, `x ↦ x/4 + 1/2` on `ℝ`, with the ratios `1/2`, `1/4`. -/
noncomputable def goldenMeanIFS : IFS (Fin 2) ℝ :=
  smulAddIFS (𝕜 := ℝ) ![1 / 2, 1 / 4] ![0, 1 / 2] (by simp [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two])

@[simp]
theorem coe_goldenMean :
    goldenMean = ![fun x : ℝ ↦ x / 2, fun x ↦ x / 2 + 1 / 2, fun x ↦ x / 2] :=
  (rfl)

@[simp]
theorem goldenMean_ratio (e : Fin 3) : goldenMean.ratio e = 1 / 2 :=
  (rfl)

@[simp]
theorem goldenMean_src : goldenMean.src = ![0, 0, 1] :=
  (rfl)

@[simp]
theorem goldenMean_tgt : goldenMean.tgt = ![0, 1, 0] :=
  (rfl)

/-- The golden-mean system is strongly connected: the vertex `0` has a loop, and there are edges
`0 → 1` and `1 → 0`. -/
theorem isSStronglyConnected_goldenMean : goldenMean.IsSStronglyConnected :=
  MultiDigraph.isSStronglyConnected_iff_forall_transGen.2 <| Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨.single ⟨0, by simp⟩, .single ⟨1, by simp⟩⟩,
      Fin.forall_fin_two.2
        ⟨.single ⟨2, by simp⟩, .tail (b := 0) (.single ⟨2, by simp⟩) ⟨1, by simp⟩⟩⟩

@[simp]
theorem coe_goldenMeanIFS : goldenMeanIFS = ![fun x : ℝ ↦ x / 2, fun x ↦ x / 4 + 1 / 2] := by
  ext i x
  fin_cases i <;> simp [goldenMeanIFS] <;> ring

@[simp]
theorem goldenMeanIFS_ratio : goldenMeanIFS.ratio = ![1 / 2, 1 / 4] := by
  ext i
  fin_cases i <;> simp [goldenMeanIFS]

/-- The maps `x ↦ x/2`, `x ↦ x/4 + 1/2` form a similarity system. -/
theorem isSimilarity_goldenMeanIFS : goldenMeanIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The golden-mean system is a similarity system. -/
theorem isSimilarity_goldenMean : goldenMean.IsSimilarity where
  dist_image e x y := by
    fin_cases e <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring

/-- The equations of the golden-mean system: `K` is an attractor exactly when `K 0` is the attractor
of `x ↦ x/2`, `x ↦ x/4 + 1/2` and `K 1` is the image of `K 0` under `x ↦ x/2`. -/
theorem isAttractor_goldenMean_iff {K : Fin 2 → Set ℝ} :
    goldenMean.IsAttractor K ↔ goldenMeanIFS.IsAttractor (K 0) ∧ K 1 = (· / 2) '' K 0 := by
  have h₀ : ⋃ (e : Fin 3) (_ : goldenMean.src e = 0), goldenMean e '' K (goldenMean.tgt e) =
      (· / 2) '' K 0 ∪ (· / 2 + 1 / 2) '' K 1 := by
    ext x
    simp [Fin.exists_fin_succ]
  have h₁ : ⋃ (e : Fin 3) (_ : goldenMean.src e = 1), goldenMean e '' K (goldenMean.tgt e) =
      (· / 2) '' K 0 := by
    ext x
    simp [Fin.exists_fin_succ]
  have h : ⋃ i, goldenMeanIFS i '' K 0 =
      (· / 2) '' K 0 ∪ (· / 2 + 1 / 2) '' ((· / 2) '' K 0) := by
    ext x
    simp [div_div]
    norm_num
  constructor
  · intro hK
    have hK₁ : K 1 = (· / 2) '' K 0 := (hK.iUnion_image_eq 1).symm.trans h₁
    refine ⟨⟨hK.isCompact 0, hK.nonempty 0, h.trans (.trans ?_ (hK.iUnion_image_eq 0))⟩, hK₁⟩
    rw [h₀, hK₁]
  · rintro ⟨hK, hK₁⟩
    have hcont : Continuous fun x : ℝ ↦ x / 2 := by fun_prop
    refine ⟨Fin.forall_fin_two.2 ⟨hK.isCompact, hK₁ ▸ hK.isCompact.image hcont⟩,
      Fin.forall_fin_two.2 ⟨hK.nonempty, hK₁ ▸ hK.nonempty.image _⟩,
      Fin.forall_fin_two.2 ⟨?_, h₁.trans hK₁.symm⟩⟩
    rw [h₀, hK₁, ← h, hK.iUnion_image_eq]

/-- The golden-mean system has exactly one attractor. -/
theorem existsUnique_isAttractor_goldenMean : ∃! K, goldenMean.IsAttractor K :=
  GraphIFS.existsUnique_isAttractor (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩)

/-- The set of the vertex `0` in the attractor of the golden-mean system lies in `[0, 2/3]`. -/
theorem subset_Icc_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ} (hK : goldenMean.IsAttractor K) :
    K 0 ⊆ Icc 0 (2 / 3) := by
  refine (isAttractor_goldenMean_iff.1 hK).1.subset_of_isClosed isClosed_Icc
    ⟨0, by norm_num⟩ fun i x hx ↦ ?_
  rw [mem_Icc] at hx ⊢
  fin_cases i <;> simp <;> constructor <;> linarith

/-- The weighted incidence matrices of the golden-mean system. -/
theorem weightMatrix_goldenMean (β : ℝ) :
    goldenMean.weightMatrix β = (1 / 2 : ℝ) ^ β • !![1, 1; 1, 0] := by
  ext u v
  rw [GraphIFS.weightMatrix_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases u <;> fin_cases v <;> simp

/-- The vector `(φ, 1)`, for the golden ratio `φ`, is an eigenvector of the weighted incidence
matrix of the golden-mean system at the exponent `β`, for the eigenvalue `(1/2) ^ β * φ`. -/
theorem weightMatrix_goldenMean_mulVec (β : ℝ) :
    goldenMean.weightMatrix β *ᵥ ![φ, 1] = ((1 / 2 : ℝ) ^ β * φ) • ![φ, 1] := by
  rw [weightMatrix_goldenMean, Matrix.smul_mulVec, mul_smul]
  congr 1
  ext v
  fin_cases v <;> simp [← sq, Real.goldenRatio_sq]

/-- The Perron root of the golden-mean system at the exponent `β` is `(1/2) ^ β * φ`, for the golden
ratio `φ`; an eigenvector is `(φ, 1)`. -/
theorem perronRoot_goldenMean (β : ℝ) : goldenMean.perronRoot β = (1 / 2 : ℝ) ^ β * φ :=
  GraphIFS.perronRoot_eq_of_mulVec_eq_smul
    (Fin.forall_fin_two.2 ⟨Real.goldenRatio_pos, one_pos⟩) (weightMatrix_goldenMean_mulVec β)

/-- The exponent of the golden-mean system is `log φ / log 2`, for the golden ratio `φ`. -/
theorem perronRoot_goldenMean_eq_one_iff {β : ℝ} :
    goldenMean.perronRoot β = 1 ↔ β = Real.logb 2 φ := by
  rw [perronRoot_goldenMean, one_div, Real.inv_rpow zero_le_two, inv_mul_eq_one₀ (by positivity),
    eq_comm (a := β), Real.logb_eq_iff_rpow_eq two_pos (by norm_num) Real.goldenRatio_pos]

/-- The graph-directed system with two vertices, one edge `0 → 1` and the map `x ↦ x/2`. -/
noncomputable def singleEdge : GraphIFS (Fin 2) Unit ℝ where
  toFun _ x := x / 2
  ratio _ := 1 / 2
  ratio_pos _ := by positivity
  ratio_lt_one _ := NNReal.half_lt_self one_ne_zero
  lipschitz _ := .of_dist_le_mul fun x y ↦ le_of_eq <| by
    simp [Real.dist_eq, ← sub_div, abs_div]
    ring
  src _ := 0
  tgt _ := 1

@[simp]
theorem coe_singleEdge : singleEdge = (fun _ x ↦ x / 2 : Unit → ℝ → ℝ) :=
  (rfl)

@[simp]
theorem singleEdge_ratio (e : Unit) : singleEdge.ratio e = 1 / 2 :=
  (rfl)

@[simp]
theorem singleEdge_src : singleEdge.src = fun _ ↦ 0 :=
  (rfl)

@[simp]
theorem singleEdge_tgt : singleEdge.tgt = fun _ ↦ 1 :=
  (rfl)

/-- The Perron root of the system with one edge is `0` at every exponent, so it is never `1`. -/
theorem perronRoot_singleEdge (β : ℝ) : singleEdge.perronRoot β = 0 := by
  obtain ⟨x, -, hx, h⟩ := singleEdge.exists_mulVec_eq_perronRoot_smul β
  have hrow (v : Fin 2) : ∑ _ ∈ singleEdge.outEdges v, (1 / 2 : ℝ) ^ β * x 1 =
      singleEdge.perronRoot β * x v := by
    simpa [GraphIFS.weightMatrix_mulVec_apply] using congrFun h v
  have ho₀ : singleEdge.outEdges 0 = Finset.univ := by
    ext
    simp
  have ho₁ : singleEdge.outEdges 1 = ∅ := by
    ext
    simp
  have h₁ : singleEdge.perronRoot β * x 1 = 0 := by
    rw [← hrow, ho₁, Finset.sum_empty]
  have h₀ : (1 / 2 : ℝ) ^ β * x 1 = singleEdge.perronRoot β * x 0 := by
    rw [← hrow, ho₀, Fintype.sum_unique]
  by_contra hr
  have hx₁ : x 1 = 0 := (mul_eq_zero.1 h₁).resolve_left hr
  rw [hx₁, mul_zero, eq_comm] at h₀
  exact hx (funext (Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 h₀).resolve_left hr, hx₁⟩))

/-! ### A cycle of two edges -/

/-- For a graph-directed system on the cycle `0 → 1 → 0`, with the edge `0` from `0` to `1` and the
edge `1` from `1` to `0`, the Perron root at the exponent `β` is `(r * t) ^ (β / 2)`, where `r` and
`t` are the ratios of the two edges. An eigenvector is `(r ^ (β / 2), t ^ (β / 2))`. -/
theorem perronRoot_eq_ratio_mul_ratio_rpow_of_src_eq_of_tgt_eq {X : Type*} [MetricSpace X]
    {G : GraphIFS (Fin 2) (Fin 2) X} (hs : G.src = ![0, 1]) (ht : G.tgt = ![1, 0]) (β : ℝ) :
    G.perronRoot β = ((G.ratio 0 : ℝ) * G.ratio 1) ^ (β / 2) := by
  have hpos (e : Fin 2) : (0 : ℝ) < G.ratio e := NNReal.coe_pos.2 (G.ratio_pos e)
  refine GraphIFS.perronRoot_eq_of_mulVec_eq_smul
    (x := ![(G.ratio 0 : ℝ) ^ (β / 2), (G.ratio 1 : ℝ) ^ (β / 2)])
    (Fin.forall_fin_two.2 ⟨Real.rpow_pos_of_pos (hpos 0) _, Real.rpow_pos_of_pos (hpos 1) _⟩) ?_
  have ho (v : Fin 2) : G.outEdges v = {v} := by
    ext e
    fin_cases v <;> fin_cases e <;> simp [hs]
  have hβ (e : Fin 2) :
      (G.ratio e : ℝ) ^ β = (G.ratio e : ℝ) ^ (β / 2) * (G.ratio e : ℝ) ^ (β / 2) := by
    rw [← Real.rpow_add (hpos e), add_halves]
  ext v
  fin_cases v <;>
  · simp [GraphIFS.weightMatrix_mulVec_apply, ho, ht, Real.mul_rpow, hβ]
    ring

/-- The graph-directed system on the cycle `0 → 1 → 0` with the map `x ↦ x/2`, of ratio `1/2`, on
the edge `0 → 1` and the map `x ↦ (x + 1)/3`, of ratio `1/3`, on the edge `1 → 0`. -/
noncomputable def twoCycle : GraphIFS (Fin 2) (Fin 2) ℝ where
  toFun := ![fun x ↦ x / 2, fun x ↦ (x + 1) / 3]
  ratio := ![1 / 2, 1 / 3]
  ratio_pos e := by fin_cases e <;> simp
  ratio_lt_one e := by
    fin_cases e
    exacts [NNReal.half_lt_self one_ne_zero, by simp [← NNReal.coe_lt_coe]; norm_num]
  lipschitz e := by
    refine .of_dist_le_mul fun x y ↦ le_of_eq ?_
    fin_cases e <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring
  src := ![0, 1]
  tgt := ![1, 0]

@[simp]
theorem coe_twoCycle : twoCycle = ![fun x : ℝ ↦ x / 2, fun x ↦ (x + 1) / 3] :=
  (rfl)

@[simp]
theorem twoCycle_ratio : twoCycle.ratio = ![1 / 2, 1 / 3] :=
  (rfl)

@[simp]
theorem twoCycle_src : twoCycle.src = ![0, 1] :=
  (rfl)

@[simp]
theorem twoCycle_tgt : twoCycle.tgt = ![1, 0] :=
  (rfl)

/-- Every vertex of the cycle `0 → 1 → 0` is the source of exactly one edge. -/
theorem twoCycle_src_bijective : Bijective twoCycle.src := by
  rw [twoCycle_src]
  decide

/-- The Perron root of `TauCeti.Examples.twoCycle` at the exponent `β` is `(1/6) ^ (β / 2)`. -/
theorem perronRoot_twoCycle (β : ℝ) : twoCycle.perronRoot β = (1 / 6 : ℝ) ^ (β / 2) := by
  rw [perronRoot_eq_ratio_mul_ratio_rpow_of_src_eq_of_tgt_eq twoCycle_src twoCycle_tgt]
  norm_num

/-- The exponent of `TauCeti.Examples.twoCycle` is `0`. -/
theorem perronRoot_twoCycle_eq_one_iff {β : ℝ} : twoCycle.perronRoot β = 1 ↔ β = 0 :=
  GraphIFS.perronRoot_eq_one_iff_of_bijective_src twoCycle_src_bijective

/-- The attractor of `TauCeti.Examples.twoCycle` is the pair of points `1/5`, `2/5`. -/
theorem isAttractor_twoCycle_iff {K : Fin 2 → Set ℝ} :
    twoCycle.IsAttractor K ↔ K = fun v ↦ {![1 / 5, 2 / 5] v} := by
  have hK : twoCycle.IsAttractor fun v ↦ {![1 / 5, 2 / 5] v} := by
    refine (GraphIFS.isAttractor_singleton_iff twoCycle_src_bijective.2).2 fun e ↦ ?_
    fin_cases e <;> norm_num
  exact ⟨fun h ↦ h.unique hK, fun h ↦ h ▸ hK⟩

end TauCeti.Examples
