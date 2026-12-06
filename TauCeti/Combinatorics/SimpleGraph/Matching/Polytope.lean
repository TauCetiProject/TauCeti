/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Analysis.Convex.MinkowskiCaratheodory
import TauCeti.Analysis.Convex.Polyhedron.HoffmanKruskal
import TauCeti.Combinatorics.SimpleGraph.IncMatrix
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.TotallyUnimodular
import TauCeti.Combinatorics.SimpleGraph.Matching.IncMatrix

/-!
# The matching polytopes of a bipartite graph

Let `G` be a simple graph on a finite vertex type. An edge vector `x : G.edgeSet → ℝ` has, at a
vertex `v`, the sum `∑ e, G.incMatrix ℝ v e * x e` of its values on the edges at `v`. The indicator
vector of a matching has sum `1` at the vertices it covers and `0` elsewhere
(`SimpleGraph.Subgraph.IsMatching.sum_incMatrix_mul_indicator`, in
`TauCeti.Combinatorics.SimpleGraph.Matching.IncMatrix`).

For a bipartite graph the matching vectors describe two polytopes completely:

* the nonnegative edge vectors with sum at most `1` at every vertex are exactly the convex hull of
  the indicator vectors of the matchings;
* the nonnegative edge vectors with sum exactly `1` at every vertex are exactly the convex hull of
  the indicator vectors of the perfect matchings.

Both sets are compact and convex, hence the convex hulls of their extreme points by Minkowski's
theorem, the finite-dimensional Krein–Milman theorem (`IsCompact.convexHull_extremePoints`).
They are cut out by the incidence matrix of `G` on the edge columns, which is totally unimodular
for bipartite `G`, so their extreme points are integral; an integral edge vector with sum at most
`1` at every vertex is the indicator vector of a matching.

Bipartiteness is needed: on a triangle, the vector with every coordinate `1/2` has sum `1` at
every vertex, while a triangle has no perfect matching and each of its matchings has at most one
edge.

## Main results

* `SimpleGraph.IsBipartite.setOf_incMatrix_le_one_eq_convexHull`: the matching polytope of a
  bipartite graph.
* `SimpleGraph.IsBipartite.setOf_incMatrix_eq_one_eq_convexHull`: the perfect matching polytope of
  a bipartite graph.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017),
  Corollaries 8.3d and 8.3e.
-/

public section

open Matrix Set

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A nonnegative edge vector with sum at most `1` at every vertex is at most `1` on each edge. -/
private theorem le_one_of_sum_incMatrix_mul_le_one {x : G.edgeSet → ℝ} (hx₀ : 0 ≤ x)
    (hx : ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1) (e : G.edgeSet) : x e ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  refine le_trans ?_ (hx v)
  calc x e = G.incMatrix ℝ v e * x e := by
        rw [(incMatrix_apply_eq_one_iff G).2 ⟨e.property, hv⟩, one_mul]
    _ ≤ ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e :=
        Finset.single_le_sum (f := fun e : G.edgeSet ↦ G.incMatrix ℝ v e * x e)
          (fun e _ ↦ mul_nonneg (G.incMatrix_apply_nonneg v e) (hx₀ e)) (Finset.mem_univ e)

/-- An integral nonnegative edge vector with sum at most `1` at every vertex is the indicator
vector of a matching. -/
private theorem exists_isMatching_eq_indicator {x : G.edgeSet → ℝ} (hx₀ : 0 ≤ x)
    (hx : ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1) (hint : ∀ e, ∃ k : ℤ, x e = k) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 := by
  -- every coordinate is `0` or `1`
  have h01 (e : G.edgeSet) : x e = 0 ∨ x e = 1 := by
    obtain ⟨k, hk⟩ := hint e
    have h₀ : (0 : ℝ) ≤ x e := hx₀ e
    have h₁ := le_one_of_sum_incMatrix_mul_le_one hx₀ hx e
    rw [hk] at h₀ h₁ ⊢
    have : k = 0 ∨ k = 1 := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast h₀
      have : k ≤ 1 := by exact_mod_cast h₁
      omega
    rcases this with rfl | rfl <;> simp
  let M : G.Subgraph :=
    { verts := {v | ∃ w, ∃ h : G.Adj v w, x ⟨s(v, w), h⟩ = 1}
      Adj v w := ∃ h : G.Adj v w, x ⟨s(v, w), h⟩ = 1
      adj_sub := fun ⟨h, _⟩ ↦ h
      edge_vert := fun ⟨h, hx⟩ ↦ ⟨_, h, hx⟩
      symm := ⟨fun v w ⟨h, hx⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hx⟩⟩ }
  have hM (e : G.edgeSet) : (e : Sym2 V) ∈ M.edgeSet ↔ x e = 1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩
  refine ⟨M, ?_, funext fun e ↦ ?_⟩
  · rintro v ⟨w, hvw, hxw⟩
    refine ⟨w, ⟨hvw, hxw⟩, fun u ⟨hvu, hxu⟩ ↦ by_contra fun hne ↦ ?_⟩
    -- two distinct edges of value `1` at `v` would give sum at least `2` there
    have hne' : (⟨s(v, u), hvu⟩ : G.edgeSet) ≠ ⟨s(v, w), hvw⟩ := fun h ↦
      hne (Sym2.congr_right.1 (congrArg Subtype.val h))
    have hle := Finset.add_le_sum (f := fun e : G.edgeSet ↦ G.incMatrix ℝ v e * x e)
      (fun e _ ↦ mul_nonneg (G.incMatrix_apply_nonneg v e) (hx₀ e)) (Finset.mem_univ ⟨s(v, u), hvu⟩)
      (Finset.mem_univ ⟨s(v, w), hvw⟩) hne'
    have hu : G.incMatrix ℝ v s(v, u) = 1 :=
      incMatrix_of_mem_incidenceSet (G := G) ⟨hvu, Sym2.mem_mk_left _ _⟩
    have hw : G.incMatrix ℝ v s(v, w) = 1 :=
      incMatrix_of_mem_incidenceSet (G := G) ⟨hvw, Sym2.mem_mk_left _ _⟩
    simp only [hu, hw, one_mul, hxu, hxw] at hle
    linarith [hx v]
  · rcases h01 e with h | h
    · rw [h, indicator_of_notMem (by simp [hM, h])]
    · rw [h, indicator_of_mem (by simp [hM, h]), Pi.one_apply]

/-- The nonnegative edge vectors with sum at most `1` at every vertex form a compact set. -/
private theorem isCompact_setOf_incMatrix_le_one :
    IsCompact {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1} := by
  refine (isCompact_Icc (a := (0 : G.edgeSet → ℝ)) (b := 1)).of_isClosed_subset ?_
    fun x hx ↦ ⟨hx.1, le_one_of_sum_incMatrix_mul_le_one hx.1 hx.2⟩
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun v ↦ isClosed_le (by fun_prop) continuous_const)

/-- For a bipartite graph, every extreme point of the set of nonnegative edge vectors with sum at
most `1` at every vertex is the indicator vector of a matching. -/
private theorem IsBipartite.extremePoints_setOf_incMatrix_le_one_subset (hG : G.IsBipartite) :
    extremePoints ℝ
        {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1} ⊆
      {x | ∃ M : G.Subgraph, M.IsMatching ∧
        x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1} := by
  intro x hx
  have hP : {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1} =
      {y | 0 ≤ y ∧ (G.unsignedIncMatrix ℤ).map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun _ ↦ ((1 : ℤ) : ℝ)} := by
    have hmap : (G.unsignedIncMatrix ℤ).map ((↑) : ℤ → ℝ) = G.unsignedIncMatrix ℝ :=
      map_unsignedIncMatrix G Int.cast_zero Int.cast_one
    ext y
    simp [hmap, unsignedIncMatrix_mulVec, Pi.le_def]
  rw [hP] at hx
  have hTU : (G.unsignedIncMatrix ℤ).IsTotallyUnimodular := by
    rw [unsignedIncMatrix_def]
    exact hG.isTotallyUnimodular_incMatrix.submatrix id Subtype.val
  have hint := hTU.integral_of_mem_extremePoints_nonneg hx
  rw [← hP] at hx
  exact exists_isMatching_eq_indicator hx.1.1 hx.1.2 hint

/-- **The matching polytope of a bipartite graph.** For a bipartite graph `G` on a finite vertex
type, the nonnegative edge vectors with sum at most `1` at every vertex are exactly the convex
combinations of the indicator vectors of the matchings of `G`. -/
theorem IsBipartite.setOf_incMatrix_le_one_eq_convexHull (hG : G.IsBipartite) :
    {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1} =
      convexHull ℝ {x | ∃ M : G.Subgraph, M.IsMatching ∧
        x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1} := by
  set Q := {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1}
  have hconv : Convex ℝ Q := by
    simp only [Q, ofPred_and, ofPred_forall]
    exact (convex_Ici 0).inter
      (convex_iInter fun v ↦ convex_halfSpace_le
        (dotProductBilin ℝ ℝ fun e : G.edgeSet ↦ G.incMatrix ℝ v e).isLinear 1)
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  · -- Minkowski: `Q` is the convex hull of its extreme points, all matching vectors
    exact (isCompact_setOf_incMatrix_le_one.convexHull_extremePoints hconv).symm.subset.trans
      (convexHull_mono hG.extremePoints_setOf_incMatrix_le_one_subset)
  · rintro _ ⟨M, hM, rfl⟩
    refine ⟨indicator_nonneg (fun _ _ ↦ zero_le_one), fun v ↦ ?_⟩
    rw [hM.sum_incMatrix_mul_indicator]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) v

/-- **The perfect matching polytope of a bipartite graph.** For a bipartite graph `G` on a finite
vertex type, the nonnegative edge vectors with sum exactly `1` at every vertex are exactly the
convex combinations of the indicator vectors of the perfect matchings of `G`. -/
theorem IsBipartite.setOf_incMatrix_eq_one_eq_convexHull (hG : G.IsBipartite) :
    {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e = 1} =
      convexHull ℝ {x | ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1} := by
  set Q := {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1}
  set Q' := {x : G.edgeSet → ℝ | 0 ≤ x ∧ ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e = 1}
  have hQ'Q : Q' ⊆ Q := fun x hx ↦ ⟨hx.1, fun v ↦ (hx.2 v).le⟩
  have hconv : Convex ℝ Q' := by
    simp only [Q', ofPred_and, ofPred_forall]
    exact (convex_Ici 0).inter
      (convex_iInter fun v ↦ convex_hyperplane
        (dotProductBilin ℝ ℝ fun e : G.edgeSet ↦ G.incMatrix ℝ v e).isLinear 1)
  have hcompact : IsCompact Q' := by
    refine isCompact_setOf_incMatrix_le_one.of_isClosed_subset ?_ hQ'Q
    simp only [Q', ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) continuous_const)
  -- `Q'` is a face of `Q`: a proper convex combination with sum `1` at `v` has both ends so
  have hext : IsExtreme ℝ Q Q' := by
    refine ⟨hQ'Q, fun x₁ hx₁ x₂ hx₂ x hx hxs ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxs
    have hsum (v : V) : a * ∑ e : G.edgeSet, G.incMatrix ℝ v e * x₁ e +
        b * ∑ e : G.edgeSet, G.incMatrix ℝ v e * x₂ e = 1 := by
      rw [← hx.2 v]
      simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
    refine ⟨hx₁.1, fun v ↦ ?_⟩
    nlinarith [hsum v, hx₁.2 v, hx₂.2 v]
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  · -- Minkowski: `Q'` is the convex hull of its extreme points, which are extreme points of `Q`,
    -- hence matching vectors, and cover every vertex
    refine (hcompact.convexHull_extremePoints hconv).symm.subset.trans
      (convexHull_mono fun x hx ↦ ?_)
    obtain ⟨M, hM, rfl⟩ :=
      hG.extremePoints_setOf_incMatrix_le_one_subset (hext.extremePoints_subset_extremePoints hx)
    refine ⟨M, ⟨hM, fun v ↦ by_contra fun hv ↦ ?_⟩, rfl⟩
    have := hx.1.2 v
    rw [hM.sum_incMatrix_mul_indicator, indicator_of_notMem hv] at this
    exact zero_ne_one this
  · rintro _ ⟨M, hM, rfl⟩
    refine ⟨indicator_nonneg (fun _ _ ↦ zero_le_one), fun v ↦ ?_⟩
    rw [hM.1.sum_incMatrix_mul_indicator, indicator_of_mem (hM.2 v), Pi.one_apply]

end SimpleGraph
