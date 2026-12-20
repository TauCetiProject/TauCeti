/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Combinatorics.Tree.Cutset
import Mathlib.Algebra.BigOperators.Field

/-!
# Max-flow min-cut to infinity on a locally finite plane tree

A *flow* on a locally finite plane tree `T` is a function `θ ≥ 0` on words such that at every
non-root vertex `x` the value `θ x`, the flow through the edge from `x` to its parent, is the sum
of the values at the children of `x`. Its *strength* is the total flow out of the root. Flows are
the dual objects to cutsets: the branching number of `T` can be read off either from cutset sums
or from flows bounded by `t⁻¹ ^ |x|`, and a flow is the input of the second-moment estimate for
percolation on `T`.

The main result is the max-flow min-cut theorem to infinity on `T`: for capacities `c ≥ 0` on the
non-root vertices, the strengths of the flows bounded by `c` have a largest element, equal to the
infimum over cutsets `C` of `∑_{x ∈ C} c x`.

## Main definitions

* `TauCeti.LocallyFiniteTree.IsFlow T θ`: `θ` is a flow on `T`.
* `TauCeti.LocallyFiniteTree.strength T θ`: its strength.

## Main statements

* `TauCeti.LocallyFiniteTree.IsFlow.tsum_setOf_isVertex_length_eq_strength`: a flow sends its
  whole strength through every generation `n ≥ 1`.
* `TauCeti.LocallyFiniteTree.IsFlow.strength_le_tsum`: weak duality, the strength of a flow
  bounded by `c` is at most the capacity of every cutset.
* `TauCeti.LocallyFiniteTree.IsFlow.not_isFinite`: a tree with a flow of positive strength is
  infinite.
* `TauCeti.LocallyFiniteTree.isGreatest_strength`: max-flow min-cut to infinity.

## Implementation notes

Weak duality is proved by induction over the depth at which a cutset cuts off a generation
(`TauCeti.LocallyFiniteTree.IsCutset.exists_level`), splitting the tree at the children of the
root. For attainment, let `K_0 x = c x` and `K_{m+1} x = min (c x) (∑ K_m (children of x))`, the
capacity of cutting either at `x` or recursively below its children: some set of vertices below `x`
separating it from the vertices `m` generations below has capacity at most `K_m x`. The `K_m`
decrease in `m`; their limit `K` satisfies the same recursion, and splitting the inflow of every
vertex among its children in proportion to `K` gives a flow below `c` of strength `∑_j K [j]`,
which is at least the infimum over cutsets.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.1 and Exercise 3.3.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace TauCeti

namespace LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-- A flow on `T`: a function `θ ≥ 0` on words that, at every non-root vertex `x`, equals its sum
over the children of `x`, so that it vanishes at non-root leaves. The value `θ x` is the flow
through the edge from `x` to its parent; values at words that are not vertices play no role. -/
def IsFlow (θ : List ℕ → ℝ≥0) : Prop :=
  ∀ x, T.IsVertex x → x ≠ [] → θ x = ∑ j ∈ Finset.Icc 1 (T.val x), θ (x ++ [j])

/-- The strength of a flow: its total over the children of the root. -/
def strength (θ : List ℕ → ℝ≥0) : ℝ≥0 :=
  ∑ j ∈ Finset.Icc 1 T.rootDegree, θ [j]

variable {T} {θ c : List ℕ → ℝ≥0}

/-- Unfolding `TauCeti.LocallyFiniteTree.IsFlow`. -/
theorem isFlow_iff :
    T.IsFlow θ ↔ ∀ x, T.IsVertex x → x ≠ [] → θ x = ∑ j ∈ Finset.Icc 1 (T.val x), θ (x ++ [j]) := by
  rw [IsFlow]

/-- Unfolding `TauCeti.LocallyFiniteTree.strength`. -/
theorem strength_eq : T.strength θ = ∑ j ∈ Finset.Icc 1 T.rootDegree, θ [j] := by
  rw [strength]

/-- The flow condition at a non-root vertex. -/
theorem IsFlow.apply_eq_sum (hθ : T.IsFlow θ) {x : List ℕ} (hx : T.IsVertex x) (hx0 : x ≠ []) :
    θ x = ∑ j ∈ Finset.Icc 1 (T.val x), θ (x ++ [j]) :=
  isFlow_iff.1 hθ x hx hx0

/-- A flow restricts to a flow on the subtree at a child `[j]` of the root. -/
theorem IsFlow.child (hθ : T.IsFlow θ) (j : ℕ) : (T.child j).IsFlow fun u ↦ θ (j :: u) := by
  refine isFlow_iff.2 fun u hu hu0 ↦ ?_
  obtain ⟨k, u, rfl⟩ := List.exists_cons_of_ne_nil hu0
  -- the subtree has a non-root vertex, so `[j]` is a child of the root
  have hj : T.IsVertex [j] := by
    have hk1 := (isVertex_cons.1 hu).1
    have hk := (isVertex_cons.1 hu).2.1
    rw [rootDegree_child] at hk
    exact isVertex_of_val_ne_zero (by omega)
  have hju : T.IsVertex (j :: k :: u) :=
    isVertex_cons.2 ⟨(isVertex_cons.1 hj).1, (isVertex_cons.1 hj).2.1, hu⟩
  rw [hθ.apply_eq_sum hju (List.cons_ne_nil _ _), val_child_apply]
  simp

/-- The restriction of a flow to the subtree at a child `[j]` of the root has strength `θ [j]`. -/
theorem IsFlow.strength_child (hθ : T.IsFlow θ) {j : ℕ} (hj : T.IsVertex [j]) :
    (T.child j).strength (fun u ↦ θ (j :: u)) = θ [j] := by
  rw [strength_eq, rootDegree_child, hθ.apply_eq_sum hj (List.cons_ne_nil _ _)]
  simp

/-! ### Sums over generations -/

/-- A sum over the generation `n + 1` of `T` is the sum over the children `[j]` of the root of the
sums over the generation `n` of their subtrees. -/
theorem tsum_setOf_isVertex_length_succ (f : List ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' x : {x | T.IsVertex x ∧ x.length = n + 1}, f x =
      ∑ j ∈ Finset.Icc 1 T.rootDegree,
        ∑' u : {u | (T.child j).IsVertex u ∧ u.length = n}, f (j :: u) := by
  -- the sum over all words, of a function vanishing at the root, splits by the first letter
  have hinj : Function.Injective fun p : ℕ × List ℕ ↦ p.1 :: p.2 := fun p q h ↦ by
    simpa [Prod.ext_iff] using h
  rw [tsum_subtype, ← hinj.tsum_eq fun x hx ↦ ?_,
    tsum_prod (f := fun j u ↦ {x | T.IsVertex x ∧ x.length = n + 1}.indicator f (j :: u)),
    tsum_eq_sum (s := Finset.Icc 1 T.rootDegree)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    refine Eq.trans (tsum_congr fun u ↦ ?_) (tsum_subtype _ (fun u ↦ f (j :: u))).symm
    simp only [Set.indicator, Set.mem_ofPred_eq, isVertex_cons, hj.1, hj.2, true_and,
      List.length_cons, Nat.add_right_cancel_iff]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine tsum_eq_zero_iff.2 fun u ↦ Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, isVertex_cons]
    rintro ⟨⟨h1, h2, -⟩, -⟩
    exact hj ⟨h1, h2⟩
  · rcases x with _ | ⟨j, u⟩
    · exact absurd (Set.indicator_of_notMem (by simp) _) hx
    · exact ⟨(j, u), rfl⟩

/-- **Flows conserve their strength through every generation.** For `n ≥ 1`, the total flow
through the vertices of depth `n` is the strength. -/
theorem IsFlow.tsum_setOf_isVertex_length_eq_strength (hθ : T.IsFlow θ) {n : ℕ} (hn : n ≠ 0) :
    ∑' x : {x | T.IsVertex x ∧ x.length = n}, (θ x : ℝ≥0∞) = T.strength θ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  clear hn
  induction n generalizing T θ with
  | zero =>
    rw [tsum_setOf_isVertex_length_succ (fun x ↦ (θ x : ℝ≥0∞)), strength_eq,
      ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setOf_isVertex_length_zero, tsum_singleton [] (fun u ↦ (θ (j :: u) : ℝ≥0∞))]
  | succ n ih =>
    rw [tsum_setOf_isVertex_length_succ (fun x ↦ (θ x : ℝ≥0∞)), strength_eq,
      ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih (hθ.child j), hθ.strength_child]
    rw [Finset.mem_Icc] at hj
    exact isVertex_cons.2 ⟨hj.1, hj.2, isVertex_nil⟩

/-! ### Weak duality -/

/-- Weak duality, with the cutset replaced by the property that every vertex of depth `N` has a
non-root prefix of length at most `N` in `C`; the induction on `N` splits the tree at the
children of the root. -/
private theorem strength_le_tsum_of_level (N : ℕ) :
    ∀ (T : LocallyFiniteTree) (θ c : List ℕ → ℝ≥0) (C : Set (List ℕ)), T.IsFlow θ →
      (∀ x, T.IsVertex x → x ≠ [] → θ x ≤ c x) →
      (∀ y, T.IsVertex y → y.length = N → ∃ k, 1 ≤ k ∧ k ≤ N ∧ y.take k ∈ C) →
      (T.strength θ : ℝ≥0∞) ≤ ∑' x : C, (c x : ℝ≥0∞) := by
  induction N with
  | zero =>
    intro T θ c C _ _ hC
    obtain ⟨k, hk1, hk0, -⟩ := hC [] isVertex_nil rfl
    omega
  | succ N ih =>
    intro T θ c C hθ hc hC
    -- the parts of `C` below the children of the root have total capacity at most that of `C`
    have hsplit : ∑ j ∈ Finset.Icc 1 T.rootDegree, ∑' u : (j :: ·) ⁻¹' C, (c (j :: u) : ℝ≥0∞) ≤
        ∑' x : C, (c x : ℝ≥0∞) := by
      have hinj : Function.Injective fun p : ℕ × List ℕ ↦ p.1 :: p.2 := fun p q h ↦ by
        simpa [Prod.ext_iff] using h
      set f : List ℕ → ℝ≥0∞ := fun x ↦ c x
      calc ∑ j ∈ Finset.Icc 1 T.rootDegree, ∑' u : (j :: ·) ⁻¹' C, f (j :: u)
          = ∑ j ∈ Finset.Icc 1 T.rootDegree, ∑' u, C.indicator f (j :: u) :=
            Finset.sum_congr rfl fun j _ ↦ (tsum_subtype _ (fun u ↦ f (j :: u))).trans
              (tsum_congr fun u ↦ Set.indicator_comp_right (g := f) (x := u) (j :: ·))
        _ ≤ ∑' (j : ℕ) (u : List ℕ), C.indicator f (j :: u) := sum_le_tsum _
        _ = ∑' p : ℕ × List ℕ, C.indicator f (p.1 :: p.2) :=
            (tsum_prod (f := fun j u ↦ C.indicator f (j :: u))).symm
        _ ≤ ∑' x, C.indicator f x := tsum_comp_le_tsum_of_injective hinj _
        _ = ∑' x : C, f x := (tsum_subtype C f).symm
    rw [strength_eq, ENNReal.ofNNReal_finsetSum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hsplit
    rw [Finset.mem_Icc] at hj
    have hjv : T.IsVertex [j] := isVertex_cons.2 ⟨hj.1, hj.2, isVertex_nil⟩
    by_cases hjC : [j] ∈ C
    · -- the cutset contains the child `[j]` itself
      exact (ENNReal.coe_le_coe.2 (hc [j] hjv (List.cons_ne_nil _ _))).trans
        (le_tsum (fun u : (j :: ·) ⁻¹' C ↦ (c (j :: u) : ℝ≥0∞)) ⟨[], hjC⟩)
    · -- otherwise the part of the cutset below `[j]` cuts the subtree at depth `N`
      rw [← hθ.strength_child hjv]
      refine ih (T.child j) _ (fun u ↦ c (j :: u)) _ (hθ.child j)
        (fun u hu _ ↦ hc _ (isVertex_cons.2 ⟨hj.1, hj.2, hu⟩) (List.cons_ne_nil _ _))
        fun y hy hyl ↦ ?_
      obtain ⟨k, hk1, hkN, hk⟩ := hC (j :: y) (isVertex_cons.2 ⟨hj.1, hj.2, hy⟩) (by simp [hyl])
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd hk hjC
      · exact ⟨k, hk0, by omega, by simpa using hk⟩

/-- **Weak duality.** The strength of a flow bounded by the capacities `c` at the non-root
vertices is at most the total capacity of every cutset. -/
theorem IsFlow.strength_le_tsum (hθ : T.IsFlow θ) (hc : ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ c x)
    {C : Set (List ℕ)} (hC : T.IsCutset C) :
    (T.strength θ : ℝ≥0∞) ≤ ∑' x : C, (c x : ℝ≥0∞) :=
  let ⟨N, hN⟩ := hC.exists_level
  strength_le_tsum_of_level N T θ c C hθ hc hN

/-- A tree carrying a flow of positive strength is infinite: on a finite tree the empty set is a
cutset. -/
theorem IsFlow.not_isFinite (hθ : T.IsFlow θ) (hpos : 0 < T.strength θ) : ¬T.IsFinite := by
  intro hfin
  have := hθ.strength_le_tsum (c := θ) (fun _ _ _ ↦ le_rfl) ((isCutset_empty_iff T).2 hfin)
  simp only [tsum_empty, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at this
  exact hpos.ne' this

/-! ### Attainment -/

variable (T) in
/-- `minCutAt T c m x` is `c x` for `m = 0`, and otherwise the smaller of `c x` and the total of
`minCutAt T c (m - 1)` over the children of `x`: the capacity of cutting at `x`, or of cutting
recursively below each child. Some set of vertices below `x` meeting every path from `x` down `m`
generations has capacity at most `minCutAt T c m x` (`exists_separating`). -/
private def minCutAt (c : List ℕ → ℝ≥0) : ℕ → List ℕ → ℝ≥0
  | 0, x => c x
  | m + 1, x => min (c x) (∑ j ∈ Finset.Icc 1 (T.val x), minCutAt c m (x ++ [j]))

private theorem minCutAt_zero (x : List ℕ) : T.minCutAt c 0 x = c x := by
  rw [minCutAt]

private theorem minCutAt_succ (m : ℕ) (x : List ℕ) :
    T.minCutAt c (m + 1) x =
      min (c x) (∑ j ∈ Finset.Icc 1 (T.val x), T.minCutAt c m (x ++ [j])) := by
  rw [minCutAt]

private theorem minCutAt_succ_le (m : ℕ) (x : List ℕ) :
    T.minCutAt c (m + 1) x ≤ T.minCutAt c m x := by
  induction m generalizing x with
  | zero => rw [minCutAt_succ, minCutAt_zero]; exact min_le_left _ _
  | succ m ih =>
    rw [minCutAt_succ, minCutAt_succ (m := m)]
    exact min_le_min_left _ (Finset.sum_le_sum fun j _ ↦ ih _)

private theorem antitone_minCutAt (x : List ℕ) : Antitone fun m ↦ T.minCutAt c m x :=
  antitone_nat_of_succ_le fun m ↦ minCutAt_succ_le m x

variable (T) in
/-- The limit of `minCutAt T c m x` as `m → ∞`. -/
private noncomputable def minCut (c : List ℕ → ℝ≥0) (x : List ℕ) : ℝ≥0 :=
  ⨅ m, T.minCutAt c m x

private theorem tendsto_minCutAt (x : List ℕ) :
    Tendsto (fun m ↦ T.minCutAt c m x) atTop (nhds (T.minCut c x)) :=
  tendsto_atTop_ciInf (antitone_minCutAt x) (OrderBot.bddBelow _)

/-- The limit `minCut` satisfies the recursion of `minCutAt`. -/
private theorem minCut_eq (x : List ℕ) :
    T.minCut c x = min (c x) (∑ j ∈ Finset.Icc 1 (T.val x), T.minCut c (x ++ [j])) := by
  refine tendsto_nhds_unique ((tendsto_minCutAt x).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, minCutAt_succ]
  exact tendsto_const_nhds.min (tendsto_finsetSum _ fun j _ ↦ tendsto_minCutAt _)

/-- A set of vertices below a vertex `x` that meets every path from `x` down `m` generations and
has capacity at most `minCutAt T c m x`. -/
private theorem exists_separating (c : List ℕ → ℝ≥0) (m : ℕ) :
    ∀ x, T.IsVertex x → ∃ S : Set (List ℕ), (∀ s ∈ S, T.IsVertex s ∧ x <+: s) ∧
      (∀ y, T.IsVertex y → x <+: y → y.length = x.length + m → ∃ s ∈ S, s <+: y) ∧
      ∑' s : S, (c s : ℝ≥0∞) ≤ T.minCutAt c m x := by
  induction m with
  | zero =>
    intro x hx
    refine ⟨{x}, by simp [hx], fun y _ hxy _ ↦ ⟨x, rfl, hxy⟩, ?_⟩
    rw [tsum_singleton x (fun s ↦ (c s : ℝ≥0∞)), minCutAt_zero]
  | succ m ih =>
    intro x hx
    by_cases hle : c x ≤ ∑ j ∈ Finset.Icc 1 (T.val x), T.minCutAt c m (x ++ [j])
    · -- cut at `x` itself
      refine ⟨{x}, by simp [hx], fun y _ hxy _ ↦ ⟨x, rfl, hxy⟩, ?_⟩
      rw [tsum_singleton x (fun s ↦ (c s : ℝ≥0∞)), minCutAt_succ, min_eq_left hle]
    · -- cut below the children of `x`
      have hch : ∀ j ∈ Finset.Icc 1 (T.val x), T.IsVertex (x ++ [j]) := fun j hj ↦
        isVertex_append_singleton.2 ⟨hx, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩
      choose! S hS using fun j hj ↦ ih (x ++ [j]) (hch j hj)
      refine ⟨⋃ j ∈ Finset.Icc 1 (T.val x), S j, ?_, ?_, ?_⟩
      · simp only [Set.mem_iUnion, exists_prop]
        rintro s ⟨j, hj, hs⟩
        exact ⟨((hS j hj).1 s hs).1, (List.prefix_append x [j]).trans ((hS j hj).1 s hs).2⟩
      · rintro y hy ⟨z, rfl⟩ hyl
        have hz : z ≠ [] := by rintro rfl; simp at hyl
        obtain ⟨j, z, rfl⟩ := List.exists_cons_of_ne_nil hz
        have hv : T.IsVertex (x ++ [j]) := IsVertex.of_append (v := z) (by simpa using hy)
        have hj : j ∈ Finset.Icc 1 (T.val x) :=
          Finset.mem_Icc.2 ⟨(isVertex_append_singleton.1 hv).2.1,
            (isVertex_append_singleton.1 hv).2.2⟩
        obtain ⟨s, hs, hsy⟩ := (hS j hj).2.1 (x ++ j :: z) hy ⟨z, by simp⟩
          (by simp at hyl ⊢; omega)
        exact ⟨s, Set.mem_biUnion hj hs, hsy⟩
      · rw [minCutAt_succ, min_eq_right (not_le.1 hle).le, ENNReal.ofNNReal_finsetSum]
        exact (tsum_biUnion_le (fun s ↦ (c s : ℝ≥0∞)) _ S).trans
          (Finset.sum_le_sum fun j hj ↦ (hS j hj).2.2)

/-- The infimum of the cutset capacities is at most `∑_j minCutAt T c m [j]` for every `m`. -/
private theorem iInf_le_sum_minCutAt (c : List ℕ → ℝ≥0) (m : ℕ) :
    ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, (c x : ℝ≥0∞) ≤
      ∑ j ∈ Finset.Icc 1 T.rootDegree, (T.minCutAt c m [j] : ℝ≥0∞) := by
  have hch : ∀ j ∈ Finset.Icc 1 T.rootDegree, T.IsVertex [j] := fun j hj ↦
    isVertex_cons.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, isVertex_nil⟩
  choose! S hS using fun j hj ↦ T.exists_separating c m [j] (hch j hj)
  refine (iInf₂_le (⋃ j ∈ Finset.Icc 1 T.rootDegree, S j) (isCutset_iff.2 ⟨?_, ?_⟩)).trans
    ((tsum_biUnion_le (fun s ↦ (c s : ℝ≥0∞)) _ S).trans
      (Finset.sum_le_sum fun j hj ↦ (hS j hj).2.2))
  · simp only [Set.mem_iUnion, exists_prop]
    rintro s ⟨j, hj, hs⟩
    obtain ⟨hsv, hjs⟩ := (hS j hj).1 s hs
    refine ⟨hsv, ?_⟩
    rintro rfl
    simpa using hjs.length_le
  · intro r hr
    obtain ⟨j, hj⟩ := hr.exists_apply_succ 0
    rw [hr.apply_zero, List.nil_append] at hj
    have hjv : T.IsVertex [j] := hj ▸ hr.isVertex 1
    have hjm : j ∈ Finset.Icc 1 T.rootDegree :=
      Finset.mem_Icc.2 ⟨(isVertex_cons.1 hjv).1, (isVertex_cons.1 hjv).2.1⟩
    obtain ⟨s, hs, hsr⟩ := (hS j hjm).2.1 (r (m + 1)) (hr.isVertex _)
      (hj ▸ hr.prefix_apply (by omega)) (by simp [hr.length_apply, add_comm])
    have hlen : s.length ≤ m + 1 := by simpa [hr.length_apply] using hsr.length_le
    refine ⟨s.length, Set.mem_biUnion hjm ?_⟩
    rwa [← hr.take_apply hlen, ← List.prefix_iff_eq_take.1 hsr]

variable (T) in
/-- The total of `K` over the children of `x`. -/
private def childSum (K : List ℕ → ℝ≥0) (x : List ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.Icc 1 (T.val x), K (x ++ [j])

variable (T) in
/-- The function obtained from `K` by sending `childSum T K []` out of the root and splitting the
inflow of every vertex `x` among its children in proportion to `K`. -/
private noncomputable def splitFlow (K : List ℕ → ℝ≥0) (x : List ℕ) : ℝ≥0 :=
  T.childSum K [] * ∏ k ∈ Finset.range x.length, (K (x.take (k + 1)) / T.childSum K (x.take k))

private theorem splitFlow_nil (K : List ℕ → ℝ≥0) : T.splitFlow K [] = T.childSum K [] := by
  simp [splitFlow]

private theorem splitFlow_append (K : List ℕ → ℝ≥0) (x : List ℕ) (j : ℕ) :
    T.splitFlow K (x ++ [j]) = T.splitFlow K x * (K (x ++ [j]) / T.childSum K x) := by
  simp only [splitFlow, List.length_append, List.length_singleton, Finset.prod_range_succ,
    ← mul_assoc]
  rw [List.take_of_length_le (by simp), List.take_append_of_le_length le_rfl, List.take_length]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-- Splitting proportionally: a function `K` dominated at every non-root vertex by its sum over
the children dominates a flow of strength `∑_j K [j]`, namely `splitFlow T K`. -/
private theorem exists_isFlow_le (K : List ℕ → ℝ≥0)
    (hK : ∀ x, T.IsVertex x → x ≠ [] → K x ≤ ∑ j ∈ Finset.Icc 1 (T.val x), K (x ++ [j])) :
    ∃ θ, T.IsFlow θ ∧ (∀ x, T.IsVertex x → x ≠ [] → θ x ≤ K x) ∧
      T.strength θ = ∑ j ∈ Finset.Icc 1 T.rootDegree, K [j] := by
  -- `a * (k / s) ≤ k` once `a ≤ s`
  have hdiv : ∀ a k s : ℝ≥0, a ≤ s → a * (k / s) ≤ k := by
    intro a k s has
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · calc a * (k / s) ≤ s * (k / s) := mul_le_mul_left has _
        _ = k := mul_div_cancel₀ k hs
  have hθK : ∀ x, T.IsVertex x → x ≠ [] → T.splitFlow K x ≤ K x := by
    intro x
    induction x using List.reverseRecOn with
    | nil => intro _ h; exact absurd rfl h
    | append_singleton y j ih =>
      intro hv _
      have hy : T.splitFlow K y ≤ T.childSum K y := by
        rcases eq_or_ne y [] with rfl | hy0
        · exact (splitFlow_nil K).le
        · exact (ih hv.of_append hy0).trans ((hK y hv.of_append hy0).trans_eq (by rw [childSum]))
      rw [splitFlow_append]
      exact hdiv _ _ _ hy
  -- the flow out of `x` is `splitFlow T K x * (childSum T K x / childSum T K x)`
  have hsplit : ∀ x, ∑ j ∈ Finset.Icc 1 (T.val x), T.splitFlow K (x ++ [j]) =
      T.splitFlow K x * (T.childSum K x / T.childSum K x) := by
    intro x
    simp only [splitFlow_append, ← Finset.mul_sum, ← Finset.sum_div, childSum]
  refine ⟨T.splitFlow K, isFlow_iff.2 fun x hx hx0 ↦ ?_, hθK, ?_⟩
  · rw [hsplit]
    rcases eq_or_ne (T.childSum K x) 0 with hS | hS
    · have hle : T.splitFlow K x ≤ 0 :=
        (hθK x hx hx0).trans ((hK x hx hx0).trans_eq (by rw [← hS, childSum]))
      simp [le_antisymm hle zero_le]
    · rw [div_self hS, mul_one]
  · have h := hsplit []
    have hS0 : T.childSum K [] = ∑ j ∈ Finset.Icc 1 (T.val []), K [j] := by simp [childSum]
    simp only [List.nil_append, splitFlow_nil] at h
    rw [strength_eq, rootDegree_eq, h, ← hS0]
    rcases eq_or_ne (T.childSum K []) 0 with hS | hS
    · simp [hS]
    · rw [div_self hS, mul_one]

variable (T) in
/-- **Max-flow min-cut to infinity.** For capacities `c ≥ 0` on the non-root vertices of `T`, the
strengths of the flows bounded by `c` have a largest element, and it is the infimum over cutsets
`C` of the total capacity `∑_{x ∈ C} c x`. -/
theorem isGreatest_strength (c : List ℕ → ℝ≥0) :
    IsGreatest ((fun θ ↦ (T.strength θ : ℝ≥0∞)) ''
        {θ | T.IsFlow θ ∧ ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ c x})
      (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, (c x : ℝ≥0∞)) := by
  obtain ⟨θ, hθ, hθK, hstr⟩ := T.exists_isFlow_le (T.minCut c) fun x _ _ ↦
    (minCut_eq x).trans_le (min_le_right _ _)
  have hθc : ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ c x := fun x hx hx0 ↦
    (hθK x hx hx0).trans ((minCut_eq x).trans_le (min_le_left _ _))
  refine ⟨⟨θ, ⟨hθ, hθc⟩, le_antisymm (le_iInf₂ fun C hC ↦ hθ.strength_le_tsum hθc hC) ?_⟩, ?_⟩
  · -- the strength of `θ` is the limit of the bounds `∑_j minCutAt T c m [j]`
    dsimp only
    rw [hstr, ENNReal.ofNNReal_finsetSum]
    refine ge_of_tendsto' (x := atTop) (tendsto_finsetSum _ fun j _ ↦ ?_) (T.iInf_le_sum_minCutAt c)
    exact ENNReal.tendsto_coe.2 (tendsto_minCutAt [j])
  · rintro _ ⟨θ', ⟨hθ', hc'⟩, rfl⟩
    exact le_iInf₂ fun C hC ↦ hθ'.strength_le_tsum hc' hC

end LocallyFiniteTree

end TauCeti
