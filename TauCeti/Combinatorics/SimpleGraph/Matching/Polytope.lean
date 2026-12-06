/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Analysis.Convex.Polyhedron.HoffmanKruskal
import TauCeti.Combinatorics.SimpleGraph.IncMatrix
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.TotallyUnimodular

/-!
# The matching polytopes of a bipartite graph

Let `G` be a simple graph on a finite vertex type. An edge vector `x : G.edgeSet → ℝ` has, at a
vertex `v`, the sum `∑ e, G.incMatrix ℝ v e * x e` of its values on the edges at `v`. The indicator
vector of a matching has sum `1` at the vertices it covers and `0` elsewhere
(`SimpleGraph.Subgraph.IsMatching.sum_incMatrix_mul_indicator`).

For a bipartite graph the matching vectors describe two polytopes completely:

* the nonnegative edge vectors with sum at most `1` at every vertex are exactly the convex hull of
  the indicator vectors of the matchings;
* the nonnegative edge vectors with sum exactly `1` at every vertex are exactly the convex hull of
  the indicator vectors of the perfect matchings.

Both sets are compact and convex, hence the closed convex hulls of their extreme points by the
Krein–Milman theorem. They are cut out by the incidence matrix of `G` on the edge columns, which is
totally unimodular for bipartite `G`, so their extreme points are integral; an integral edge
vector with sum at most `1` at every vertex is the indicator vector of a matching.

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

/-- The indicator vector of a matching has sum `1` at each vertex the matching covers and sum `0`
at every other vertex. -/
theorem Subgraph.IsMatching.sum_incMatrix_mul_indicator {R : Type*} [NonAssocSemiring R]
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    ∑ e : G.edgeSet, G.incMatrix R v e * {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
      M.verts.indicator 1 v := by
  classical
  have hterm (e : G.edgeSet) : G.incMatrix R v e *
      {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
        if (e : Sym2 V) ∈ M.edgeSet ∧ v ∈ (e : Sym2 V) then 1 else 0 := by
    simp [← unsignedIncMatrix_apply_eq_incMatrix, Set.indicator_apply, ← ite_and]
  simp only [hterm]
  by_cases hv : v ∈ M.verts
  · rw [indicator_of_mem hv, Pi.one_apply]
    obtain ⟨w, hvw, -⟩ := hM hv
    rw [Finset.sum_eq_single ⟨s(v, w), M.adj_sub hvw⟩]
    · simp [hvw]
    · rintro ⟨e, he⟩ - hne
      refine ite_eq_right_iff.2 fun ⟨heM, hve⟩ ↦ absurd ?_ hne
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
      obtain rfl := hM.eq_of_adj_left hvw heM
      rfl
    · simp
  · rw [indicator_of_notMem hv]
    exact Finset.sum_eq_zero fun e _ ↦
      ite_eq_right_iff.2 fun h ↦ absurd (M.mem_verts_of_mem_edge h.1 h.2) hv

/-- The unsigned incidence matrix of `G` over `ℤ`, read in `ℝ`, sends an edge vector to its sums
at the vertices. -/
private theorem map_unsignedIncMatrix_mulVec (x : G.edgeSet → ℝ) :
    (G.unsignedIncMatrix ℤ).map ((↑) : ℤ → ℝ) *ᵥ x =
      fun v ↦ ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e := by
  ext v
  simp [mulVec, dotProduct, ← unsignedIncMatrix_apply_eq_incMatrix, apply_ite]

omit [Fintype V] in
/-- The terms of the sum at a vertex of a nonnegative edge vector are nonnegative. -/
private theorem incMatrix_mul_nonneg {x : G.edgeSet → ℝ} (hx₀ : 0 ≤ x) (v : V) (e : G.edgeSet) :
    0 ≤ G.incMatrix ℝ v e * x e := by
  rw [← unsignedIncMatrix_apply_eq_incMatrix, unsignedIncMatrix_apply]
  exact mul_nonneg (by split_ifs <;> norm_num) (hx₀ e)

/-- The sum at a vertex is linear in the edge vector. -/
private theorem isLinearMap_sum_incMatrix_mul (v : V) :
    IsLinearMap ℝ fun x : G.edgeSet → ℝ ↦ ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e :=
  ⟨fun x y ↦ by simp [mul_add, Finset.sum_add_distrib],
    fun c x ↦ by simp [Finset.mul_sum, mul_left_comm]⟩

/-- A nonnegative edge vector with sum at most `1` at every vertex is at most `1` on each edge. -/
private theorem le_one_of_sum_incMatrix_mul_le_one {x : G.edgeSet → ℝ} (hx₀ : 0 ≤ x)
    (hx : ∀ v, ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e ≤ 1) (e : G.edgeSet) : x e ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  refine le_trans ?_ (hx v)
  calc x e = G.incMatrix ℝ v e * x e := by
        rw [(incMatrix_apply_eq_one_iff G).2 ⟨e.property, hv⟩, one_mul]
    _ ≤ ∑ e : G.edgeSet, G.incMatrix ℝ v e * x e :=
        Finset.single_le_sum (f := fun e : G.edgeSet ↦ G.incMatrix ℝ v e * x e)
          (fun e _ ↦ incMatrix_mul_nonneg hx₀ v e) (Finset.mem_univ e)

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
      (fun e _ ↦ incMatrix_mul_nonneg hx₀ v e) (Finset.mem_univ ⟨s(v, u), hvu⟩)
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
    ext y
    simp [map_unsignedIncMatrix_mulVec, Pi.le_def]
  rw [hP] at hx
  have hTU : (G.unsignedIncMatrix ℤ).IsTotallyUnimodular := by
    rw [unsignedIncMatrix_def]
    exact hG.isTotallyUnimodular_incMatrix.submatrix id Subtype.val
  have hint := hTU.integral_of_mem_extremePoints_nonneg hx
  rw [← hP] at hx
  exact exists_isMatching_eq_indicator hx.1.1 hx.1.2 hint

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The indicator vectors of the subgraphs of `G` satisfying a property form a finite set. -/
private theorem finite_setOf_indicator [Finite V] (p : G.Subgraph → Prop) :
    {x : G.edgeSet → ℝ | ∃ M : G.Subgraph, p M ∧
      x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1}.Finite :=
  (finite_range fun s : Set G.edgeSet ↦ s.indicator (1 : G.edgeSet → ℝ)).subset
    fun _ ⟨_, _, hx⟩ ↦ ⟨_, hx.symm⟩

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
      (convex_iInter fun v ↦ convex_halfSpace_le (isLinearMap_sum_incMatrix_mul v) 1)
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  · -- Krein–Milman: `Q` is the closed convex hull of its extreme points, all matching vectors
    refine (closure_convexHull_extremePoints (s := Q) isCompact_setOf_incMatrix_le_one
      hconv).symm.subset.trans ?_
    exact closure_minimal (convexHull_mono hG.extremePoints_setOf_incMatrix_le_one_subset)
      ((finite_setOf_indicator _).isClosed_convexHull ℝ)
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
      (convex_iInter fun v ↦ convex_hyperplane (isLinearMap_sum_incMatrix_mul v) 1)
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
  · -- Krein–Milman: `Q'` is the closed convex hull of its extreme points, which are extreme
    -- points of `Q`, hence matching vectors, and cover every vertex
    refine (closure_convexHull_extremePoints hcompact hconv).symm.subset.trans ?_
    refine closure_minimal (convexHull_mono fun x hx ↦ ?_)
      ((finite_setOf_indicator _).isClosed_convexHull ℝ)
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
