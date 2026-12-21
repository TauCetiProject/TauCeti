/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.Tree.BranchingNumber
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.NashWilliams

/-!
# Biased electrical networks on locally finite trees

For a locally finite plane tree `T` and bias parameter `λ : ℝ≥0`, the *`λ`-biased network*
`T.biasedNetwork lam` has vertex type `T.Vertex := {u : List ℕ // T.IsVertex u}` and assigns
conductance `λ ^ (-|x|)` to the edge between each non-root vertex `x` and its parent.

We establish the electrical half of Lyons's theorem (Lyons 1990; Lyons–Peres Theorem 3.5):
* for `λ < T.branchingNumber`, the effective resistance to infinity from the root is finite
  (`resistanceToInfty_biasedNetwork_lt_top`);
* for `T` infinite and `T.branchingNumber < λ`, the effective resistance to infinity from the root
  is infinite (`resistanceToInfty_biasedNetwork_eq_top`).

## Main definitions

* `TauCeti.LocallyFiniteTree.Vertex`: the subtype of vertices of `T`.
* `TauCeti.LocallyFiniteTree.root`: the root vertex `[]`.
* `TauCeti.LocallyFiniteTree.biasedNetwork`: the `λ`-biased electrical network on `T.Vertex`.

## Main statements

* `TauCeti.LocallyFiniteTree.biasedNetwork_isLocallyFinite`: `T.biasedNetwork lam` is locally
  finite.
* `TauCeti.LocallyFiniteTree.biasedNetwork_graph_connected`: `(T.biasedNetwork lam).graph` is
  connected whenever `0 < lam`.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_lt_top`: finite resistance to
  infinity for `lam < T.branchingNumber`.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_eq_top`: infinite resistance to
  infinity on an infinite tree for `T.branchingNumber < lam`.

## References

* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-- The vertex type of a locally finite tree `T`. -/
abbrev Vertex : Type := {u : List ℕ // T.IsVertex u}

/-- The root vertex `[]` of `T`. -/
def root : T.Vertex := ⟨[], isVertex_nil⟩

/-- The underlying word of `T.root` is `[]`. -/
@[simp]
theorem val_root : (T.root : List ℕ) = [] := by rw [root]

/-- `T.Vertex` is infinite if and only if `T` is not finite. -/
theorem infinite_vertex_iff : Infinite T.Vertex ↔ ¬T.IsFinite := by
  rw [isFinite_iff]
  exact Set.infinite_coe_iff (s := {u | T.IsVertex u})

/-- The `λ`-biased electrical network on `T`: the edge between a non-root vertex `x` and its
parent has conductance `(lam : ℝ) ^ (-|x|)`, and all other pairs have conductance `0`. -/
noncomputable def biasedNetwork (lam : ℝ≥0) : ElectricalNetwork T.Vertex where
  cond x y :=
    if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
      ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
    else 0
  symm x y := by simp only [or_comm, max_comm]
  nonneg x y := by
    split_ifs
    · exact inv_nonneg.2 (pow_nonneg lam.coe_nonneg _)
    · exact le_rfl

/-- Definitional characterization of the conductance of `T.biasedNetwork lam`. -/
theorem biasedNetwork_cond_def (lam : ℝ≥0) (x y : T.Vertex) :
    (T.biasedNetwork lam).cond x y =
      if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
        ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
      else 0 := (rfl)

/-- The `j`-th child of `x` in `T.Vertex`, defaulting to `T.root` when `x ++ [j]` is not a
vertex. -/
private def childVertex (x : T.Vertex) (j : ℕ) : T.Vertex :=
  if hj : T.IsVertex (x.val ++ [j]) then ⟨x.val ++ [j], hj⟩ else T.root

private theorem childVertex_of_mem {T : LocallyFiniteTree} (x : T.Vertex) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (T.val x.val)) :
    (T.childVertex x j).val = x.val ++ [j] := by
  have hjv : T.IsVertex (x.val ++ [j]) :=
    isVertex_append_singleton.2 ⟨x.property, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩
  simp only [childVertex, dite_eq_left hjv]

private theorem childVertex_injOn {T : LocallyFiniteTree} (x : T.Vertex) :
    Set.InjOn (T.childVertex x) (Finset.Icc 1 (T.val x.val)) := by
  intro a ha b hb hEq
  have hval : x.val ++ [a] = x.val ++ [b] := by
    rw [← childVertex_of_mem x ha, ← childVertex_of_mem x hb, hEq]
  simpa using List.append_inj_right' hval rfl

/-- The parent-child and child-parent relations on `T.Vertex` are mutually exclusive. -/
private theorem not_parent_and_child {T : LocallyFiniteTree} {x y : T.Vertex}
    (h1 : y.val ≠ [] ∧ y.val.dropLast = x.val) (h2 : x.val ≠ [] ∧ x.val.dropLast = y.val) :
    False := by
  have hl1 : x.val.length = y.val.length - 1 := by rw [← h1.2, List.length_dropLast]
  have hl2 : y.val.length = x.val.length - 1 := by rw [← h2.2, List.length_dropLast]
  have hp1 : 0 < y.val.length := List.length_pos_iff.2 h1.1
  omega

/-- If `y` is a child of `x`, the conductance between `x` and `y` is `(lam ^ |y|)⁻¹`. -/
private theorem biasedNetwork_cond_child (lam : ℝ≥0) {x y : T.Vertex}
    (h : y.val ≠ [] ∧ y.val.dropLast = x.val) :
    (T.biasedNetwork lam).cond x y = ((lam : ℝ) ^ y.val.length)⁻¹ := by
  rw [biasedNetwork_cond_def, ite_eq_left (Or.inl h)]
  have hle : x.val.length ≤ y.val.length := by
    rw [← h.2, List.length_dropLast]; exact Nat.sub_le _ _
  rw [max_eq_right hle]

/-- Every child of `x` equals `T.childVertex x j` for some `j ∈ Finset.Icc 1 (T.val x.val)`. -/
private theorem exists_childVertex_eq {T : LocallyFiniteTree} {x y : T.Vertex}
    (h : y.val ≠ [] ∧ y.val.dropLast = x.val) :
    ∃ j ∈ Finset.Icc 1 (T.val x.val), T.childVertex x j = y := by
  have hyEq : y.val = x.val ++ [y.val.getLast h.1] :=
    (List.dropLast_append_getLast h.1).symm.trans (congrArg (· ++ _) h.2)
  have hjv : T.IsVertex (x.val ++ [y.val.getLast h.1]) := hyEq ▸ y.property
  obtain ⟨_, hj1, hj2⟩ := isVertex_append_singleton.1 hjv
  have hj : y.val.getLast h.1 ∈ Finset.Icc 1 (T.val x.val) := Finset.mem_Icc.2 ⟨hj1, hj2⟩
  exact ⟨y.val.getLast h.1, hj, Subtype.ext ((childVertex_of_mem x hj).trans hyEq.symm)⟩

/-- The `λ`-biased network on any locally finite tree is locally finite. -/
theorem biasedNetwork_isLocallyFinite (lam : ℝ≥0) :
    (T.biasedNetwork lam).IsLocallyFinite := by
  rw [ElectricalNetwork.isLocallyFinite_def]
  intro x
  have hsub : {y : T.Vertex | (T.biasedNetwork lam).cond x y ≠ 0} ⊆
      ({⟨x.val.dropLast, x.property.of_prefix x.val.dropLast_prefix⟩} : Set T.Vertex) ∪
      (Finset.Icc 1 (T.val x.val) : Set ℕ).image (T.childVertex x) := by
    intro y hy
    rw [Set.mem_ofPred_eq, biasedNetwork_cond_def] at hy
    have hcond : (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) := by
      by_contra h
      exact hy (ite_eq_right h)
    rcases hcond with h1 | ⟨_, hxd⟩
    · exact Or.inr (exists_childVertex_eq h1)
    · exact Or.inl (Set.mem_singleton_iff.2 (Subtype.ext hxd.symm))
  exact ((Set.finite_singleton _).union
    ((Finset.Icc 1 (T.val x.val)).finite_toSet.image _)).subset hsub

/-- For `0 < lam`, the graph of `T.biasedNetwork lam` is connected. -/
theorem biasedNetwork_graph_connected {lam : ℝ≥0} (hlam : 0 < lam) :
    (T.biasedNetwork lam).graph.Connected := by
  have hreach : ∀ (n : ℕ) (x : T.Vertex), x.val.length = n →
      (T.biasedNetwork lam).graph.Reachable T.root x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have : x = T.root := Subtype.ext (by rw [val_root]; exact List.eq_nil_of_length_eq_zero hx)
      rw [this]
    | succ n ih =>
      intro x hx
      have hx0 : x.val ≠ [] := by intro h; simp [h] at hx
      let p : T.Vertex := ⟨x.val.dropLast, x.property.of_prefix x.val.dropLast_prefix⟩
      have hp : p.val.length = n := by simp only [p, List.length_dropLast, hx, Nat.add_sub_cancel]
      have hadj : (T.biasedNetwork lam).graph.Adj p x := by
        rw [ElectricalNetwork.graph_adj]
        refine ⟨fun hEq ↦ ?_, ?_⟩
        · have hl := congrArg (fun v : T.Vertex ↦ v.val.length) hEq
          omega
        · rw [biasedNetwork_cond_child T lam ⟨hx0, rfl⟩]
          exact inv_pos.2 (pow_pos (NNReal.coe_pos.2 hlam) _)
      exact (ih p hp).trans hadj.reachable
  have : Nonempty T.Vertex := ⟨T.root⟩
  exact ⟨fun x y ↦ (hreach x.val.length x rfl).symm.trans (hreach y.val.length y rfl)⟩

/-! ### Transience below the branching number: finite resistance to infinity -/

/-- The normalized antisymmetric edge flow on `T.Vertex` induced by a tree flow `θ`. -/
private noncomputable def treeEdgeFlow (θ : List ℕ → ℝ≥0) : T.Vertex → T.Vertex → ℝ :=
  fun x y ↦
    if y.val ≠ [] ∧ y.val.dropLast = x.val then (θ y.val : ℝ) / (T.strength θ : ℝ)
    else if x.val ≠ [] ∧ x.val.dropLast = y.val then -((θ x.val : ℝ) / (T.strength θ : ℝ))
    else 0

/-- `treeEdgeFlow T θ` is antisymmetric. -/
private theorem treeEdgeFlow_antisymm (θ : List ℕ → ℝ≥0) (x y : T.Vertex) :
    T.treeEdgeFlow θ x y = -T.treeEdgeFlow θ y x := by
  unfold treeEdgeFlow
  by_cases h1 : y.val ≠ [] ∧ y.val.dropLast = x.val
  · have h2 : ¬(x.val ≠ [] ∧ x.val.dropLast = y.val) := fun h2 ↦ not_parent_and_child h1 h2
    simp only [ite_eq_left h1, ite_eq_right h2, neg_neg]
  · by_cases h2 : x.val ≠ [] ∧ x.val.dropLast = y.val
    · simp only [ite_eq_right h1, ite_eq_left h2]
    · simp only [ite_eq_right h1, ite_eq_right h2, neg_zero]

/-- Net outflow of `treeEdgeFlow T θ` at a non-root vertex vanishes. -/
private theorem treeEdgeFlow_node {T : LocallyFiniteTree} {θ : List ℕ → ℝ≥0}
    (hθ : T.IsFlow θ) {x : T.Vertex} (hx : x ≠ T.root) :
    ∑ᶠ y, T.treeEdgeFlow θ x y = 0 := by
  have hx0 : x.val ≠ [] := fun h ↦ hx (Subtype.ext (by rw [val_root]; exact h))
  let p : T.Vertex := ⟨x.val.dropLast, x.property.of_prefix x.val.dropLast_prefix⟩
  let S : Finset T.Vertex := insert p ((Finset.Icc 1 (T.val x.val)).image (T.childVertex x))
  have hsupp : Function.support (T.treeEdgeFlow θ x) ⊆ (S : Set T.Vertex) := by
    intro y hy
    simp only [Function.mem_support, treeEdgeFlow] at hy
    by_cases h1 : y.val ≠ [] ∧ y.val.dropLast = x.val
    · obtain ⟨j, hj, rfl⟩ := exists_childVertex_eq h1
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
    · by_cases h2 : x.val ≠ [] ∧ x.val.dropLast = y.val
      · exact Finset.mem_coe.2 ((Subtype.ext h2.2.symm : y = p) ▸ Finset.mem_insert_self p _)
      · rw [ite_eq_right h1, ite_eq_right h2] at hy; exact (hy rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hpNotMem : p ∉ (Finset.Icc 1 (T.val x.val)).image (T.childVertex x) := by
    intro hp
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.1 hp
    have hl := congrArg (fun v : T.Vertex ↦ v.val.length) hEq
    rw [childVertex_of_mem x hj] at hl
    simp only [p, List.length_append, List.length_singleton, List.length_dropLast] at hl
    omega
  -- Split the outflow into parent `p` and children `childVertex x j`, then apply `hθ`
  rw [Finset.sum_insert hpNotMem, Finset.sum_image (childVertex_injOn x)]
  have hpVal : T.treeEdgeFlow θ x p = -((θ x.val : ℝ) / (T.strength θ : ℝ)) := by
    have h1 : ¬(p.val ≠ [] ∧ p.val.dropLast = x.val) := fun h ↦ not_parent_and_child h ⟨hx0, rfl⟩
    have h2 : x.val ≠ [] ∧ x.val.dropLast = p.val := ⟨hx0, rfl⟩
    simp only [treeEdgeFlow, ite_eq_right h1, ite_eq_left h2]
  have hcVal : ∀ j ∈ Finset.Icc 1 (T.val x.val),
      T.treeEdgeFlow θ x (T.childVertex x j) = (θ (x.val ++ [j]) : ℝ) / (T.strength θ : ℝ) := by
    intro j hj
    have hval := childVertex_of_mem x hj
    have hcond : (T.childVertex x j).val ≠ [] ∧ (T.childVertex x j).val.dropLast = x.val := by
      rw [hval]
      exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil]⟩
    rw [treeEdgeFlow, ite_eq_left hcond, hval]
  rw [hpVal, Finset.sum_congr rfl hcVal, ← Finset.sum_div]
  have hflow : ∑ j ∈ Finset.Icc 1 (T.val x.val), (θ (x.val ++ [j]) : ℝ) = (θ x.val : ℝ) := by
    exact_mod_cast (hθ.apply_eq_sum x.property hx0).symm
  rw [hflow, neg_add_cancel]

/-- Net outflow of `treeEdgeFlow T θ` at `T.root` equals `1`. -/
private theorem treeEdgeFlow_root {T : LocallyFiniteTree} {θ : List ℕ → ℝ≥0}
    (hpos : 0 < T.strength θ) :
    ∑ᶠ y, T.treeEdgeFlow θ T.root y = 1 := by
  let S : Finset T.Vertex := (Finset.Icc 1 (T.val T.root.val)).image (T.childVertex T.root)
  have hsupp : Function.support (T.treeEdgeFlow θ T.root) ⊆ (S : Set T.Vertex) := by
    intro y hy
    simp only [Function.mem_support, treeEdgeFlow, val_root, ne_eq, not_true_eq_false,
      false_and, ↓reduceIte] at hy
    split_ifs at hy with h1
    · obtain ⟨j, hj, rfl⟩ := exists_childVertex_eq (x := T.root) (by simpa [val_root] using h1)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj)
    · exact (hy rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image (childVertex_injOn T.root)]
  have hcVal : ∀ j ∈ Finset.Icc 1 (T.val T.root.val),
      T.treeEdgeFlow θ T.root (T.childVertex T.root j) = (θ [j] : ℝ) / (T.strength θ : ℝ) := by
    intro j hj
    have hval : (T.childVertex T.root j).val = [j] := by
      simpa [val_root] using childVertex_of_mem T.root hj
    have hcond : (T.childVertex T.root j).val ≠ [] ∧
        (T.childVertex T.root j).val.dropLast = T.root.val := by
      rw [hval, val_root]; exact ⟨List.cons_ne_nil _ _, rfl⟩
    rw [treeEdgeFlow, ite_eq_left hcond, hval]
  rw [Finset.sum_congr rfl hcVal, ← Finset.sum_div]
  have hstr : ∑ j ∈ Finset.Icc 1 (T.val T.root.val), (θ [j] : ℝ) = (T.strength θ : ℝ) := by
    rw [val_root, ← rootDegree_eq]
    exact_mod_cast (T.strength_eq (θ := θ)).symm
  rw [hstr, div_self (NNReal.coe_pos.2 hpos).ne']

/-- `treeEdgeFlow T θ` is a unit flow from `T.root` to infinity in `T.biasedNetwork lam`. -/
private theorem isUnitFlowToInfty_treeEdgeFlow {T : LocallyFiniteTree} {lam : ℝ≥0}
    (hlam : 0 < lam) {θ : List ℕ → ℝ≥0} (hθ : T.IsFlow θ) (hpos : 0 < T.strength θ) :
    (T.biasedNetwork lam).IsUnitFlowToInfty T.root (T.treeEdgeFlow θ) where
  antisymm := T.treeEdgeFlow_antisymm θ
  support x y hc := by
    rw [biasedNetwork_cond_def] at hc
    have hfalse : ¬((y.val ≠ [] ∧ y.val.dropLast = x.val) ∨
        (x.val ≠ [] ∧ x.val.dropLast = y.val)) := by
      intro h
      rw [ite_eq_left h] at hc
      exact (inv_pos.2 (pow_pos (NNReal.coe_pos.2 hlam) _)).ne' hc
    rw [not_or] at hfalse
    simp [treeEdgeFlow, hfalse.1, hfalse.2]
  node _ hx := treeEdgeFlow_node hθ hx
  strength := treeEdgeFlow_root hpos

/-- Summing a child-parent edge function over all pairs `(x, y) : T.Vertex × T.Vertex` recovers
the sum over non-root vertices. -/
private theorem tsum_treeEdge_eq {T : LocallyFiniteTree}
    (g : {u : List ℕ // T.IsVertex u ∧ u ≠ []} → ℝ≥0∞) :
    ∑' x : T.Vertex, ∑' y : T.Vertex,
      (if h : x.val ≠ [] ∧ x.val.dropLast = y.val then g ⟨x.val, x.property, h.1⟩ else 0) =
      ∑' z : {u : List ℕ // T.IsVertex u ∧ u ≠ []}, g z := by
  have hinner : ∀ x : T.Vertex,
      (∑' y : T.Vertex, if h : x.val ≠ [] ∧ x.val.dropLast = y.val then
        g ⟨x.val, x.property, h.1⟩ else 0) =
      if h : x.val ≠ [] then g ⟨x.val, x.property, h⟩ else 0 := fun x ↦ by
    by_cases hx : x.val ≠ []
    · let p : T.Vertex := ⟨x.val.dropLast, x.property.of_prefix x.val.dropLast_prefix⟩
      rw [tsum_eq_single p]
      · simp [p, hx]
      · intro y hy
        rw [dite_eq_right]
        rintro ⟨_, hEq⟩
        exact hy (Subtype.ext hEq.symm)
    · simp [hx]
  simp_rw [hinner]
  let e : {u : List ℕ // T.IsVertex u ∧ u ≠ []} → T.Vertex := fun z ↦ ⟨z.val, z.property.1⟩
  have he : Function.Injective e := fun a b h ↦
    Subtype.ext (by simpa [e] using congrArg Subtype.val h)
  rw [← he.tsum_eq (f := fun x : T.Vertex ↦ if h : x.val ≠ [] then g ⟨x.val, x.property, h⟩ else 0)]
  · exact tsum_congr fun z ↦ by simp [e, z.property.2]
  · intro x hx
    by_cases hx0 : x.val ≠ []
    · exact ⟨⟨x.val, x.property, hx0⟩, rfl⟩
    · simp [hx0] at hx

/-- The flow energy of `treeEdgeFlow T θ` in `T.biasedNetwork lam` is bounded by the tree flow
energy divided by `(T.strength θ)²`. -/
private theorem flowEnergyToInfty_treeEdgeFlow_le {T : LocallyFiniteTree} {lam : ℝ≥0}
    (hlam : 0 < lam) {θ : List ℕ → ℝ≥0} (hpos : 0 < T.strength θ) :
    (T.biasedNetwork lam).flowEnergyToInfty (T.treeEdgeFlow θ) ≤
      (∑' z : {u : List ℕ // T.IsVertex u ∧ u ≠ []},
        ((θ z.val : ℝ≥0∞) ^ 2 / (((lam ^ z.val.length)⁻¹ : ℝ≥0) : ℝ≥0∞))) /
        ((T.strength θ : ℝ≥0∞) ^ 2) := by
  rw [ElectricalNetwork.flowEnergyToInfty_def]
  let f : T.Vertex → T.Vertex → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (T.treeEdgeFlow θ x y ^ 2 / (T.biasedNetwork lam).cond x y)
  let g : {u : List ℕ // T.IsVertex u ∧ u ≠ []} → ℝ≥0∞ := fun z ↦
    ((θ z.val : ℝ≥0∞) ^ 2 / (((lam ^ z.val.length)⁻¹ : ℝ≥0) : ℝ≥0∞)) / ((T.strength θ : ℝ≥0∞) ^ 2)
  have hval : ∀ {a b : T.Vertex} (h : b.val ≠ [] ∧ b.val.dropLast = a.val),
      f a b = g ⟨b.val, b.property, h.1⟩ := fun {a b} h ↦ by
    simp only [f, g, treeEdgeFlow, ite_eq_left h, biasedNetwork_cond_child T lam h]
    rw [div_pow, div_right_comm]
    have hS0 : (T.strength θ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hpos).ne'
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero hS0),
      ENNReal.ofReal_div_of_pos (inv_pos.2 (pow_pos (NNReal.coe_pos.2 hlam) _)),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    congr 2
    rw [← NNReal.coe_pow, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  have hterm : ∀ x y : T.Vertex, f x y =
      (if h : y.val ≠ [] ∧ y.val.dropLast = x.val then g ⟨y.val, y.property, h.1⟩ else 0) +
      (if h : x.val ≠ [] ∧ x.val.dropLast = y.val then g ⟨x.val, x.property, h.1⟩ else 0) := by
    intro x y
    by_cases h1 : y.val ≠ [] ∧ y.val.dropLast = x.val
    · have h2 : ¬(x.val ≠ [] ∧ x.val.dropLast = y.val) := fun h2 ↦ not_parent_and_child h1 h2
      rw [dite_eq_left h1, dite_eq_right h2, add_zero, hval h1]
    · by_cases h2 : x.val ≠ [] ∧ x.val.dropLast = y.val
      · have hsymm : f x y = f y x := by
          simp only [f, (T.biasedNetwork lam).symm x y, T.treeEdgeFlow_antisymm θ x y, neg_sq]
        rw [dite_eq_right h1, dite_eq_left h2, zero_add, hsymm, hval h2]
      · rw [dite_eq_right h1, dite_eq_right h2, add_zero]
        simp [f, treeEdgeFlow, h1, h2]
  -- Decompose the double sum into parent→child and child→parent halves
  have hsum : ∑' x : T.Vertex, ∑' y : T.Vertex, f x y = 2 * ∑' z, g z := by
    simp_rw [hterm, tsum_add]
    rw [tsum_comm (f := fun x y : T.Vertex ↦
      if h : y.val ≠ [] ∧ y.val.dropLast = x.val then g ⟨y.val, y.property, h.1⟩ else 0)]
    rw [tsum_treeEdge_eq g, two_mul]
  rw [hsum, mul_comm, mul_div_assoc, ENNReal.div_self (by norm_num) (by norm_num), mul_one]
  simp only [g, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact le_rfl

/-- When `lam = 0`, every conductance of `T.biasedNetwork 0` vanishes, so the resistance to
infinity from `T.root` is `0`. -/
private theorem resistanceToInfty_biasedNetwork_zero (T : LocallyFiniteTree) :
    (T.biasedNetwork 0).resistanceToInfty T.root = 0 := by
  have hcond0 : ∀ x y : T.Vertex, (T.biasedNetwork 0).cond x y = 0 := fun x y ↦ by
    rw [biasedNetwork_cond_def]
    split_ifs with h
    · have hpos : 0 < max x.val.length y.val.length := by
        rcases h with ⟨hy, _⟩ | ⟨hx, _⟩
        · exact lt_of_lt_of_le (List.length_pos_iff.2 hy) (le_max_right _ _)
        · exact lt_of_lt_of_le (List.length_pos_iff.2 hx) (le_max_left _ _)
      simp [NNReal.coe_zero, zero_pow hpos.ne']
    · rfl
  rw [ElectricalNetwork.resistanceToInfty_def]
  refine le_antisymm (iSup_le fun S ↦ ?_) zero_le
  simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  by_cases ha : T.root ∈ S
  · rw [(T.biasedNetwork 0).wiredResistance_of_mem ha]
    refine le_of_eq
      (ElectricalNetwork.effResistance_eq_zero_of_not_connected _ (fun hconn ↦ ?_) _ _)
    obtain ⟨p⟩ := hconn.preconnected (some ⟨T.root, ha⟩) none
    cases p with
    | @cons _ v _ huv _ =>
      have hpos := ElectricalNetwork.cond_pos_of_adj _ huv
      cases v
      · simp [ElectricalNetwork.wired_cond_some_none, hcond0] at hpos
      · simp [ElectricalNetwork.wired_cond_some_some, hcond0] at hpos
  · simp [(T.biasedNetwork 0).wiredResistance_of_notMem ha]

/-- **Electrical transience below the branching number** (Lyons 1990; Lyons–Peres Theorem 3.5):
for `lam < T.branchingNumber`, the effective resistance from `T.root` to infinity in
`T.biasedNetwork lam` is finite. -/
theorem resistanceToInfty_biasedNetwork_lt_top {T : LocallyFiniteTree} {lam : ℝ≥0}
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) :
    (T.biasedNetwork lam).resistanceToInfty T.root < ⊤ := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · rw [resistanceToInfty_biasedNetwork_zero]; exact ENNReal.zero_lt_top
  have hlam : 0 < lam := pos_iff_ne_zero.2 hlam0
  -- Extract a tree flow bounded by `(t ^ |x|)⁻¹` for some `lam < t`
  rw [T.branchingNumber_eq_sSup_flow, lt_sSup_iff] at hbr
  obtain ⟨_, ⟨t, ⟨θ, hθ, hpos, hle⟩, rfl⟩, hlt⟩ := hbr
  have hlamt : lam < t := ENNReal.coe_lt_coe.1 hlt
  have ht0 : 0 < t := hlam.trans hlamt
  -- Apply Lyons–Peres Proposition 3.4 with geometric profile `w n = (lam / t) ^ n`
  let c : List ℕ → ℝ≥0 := fun x ↦ (lam ^ x.length)⁻¹
  let w : ℕ → ℝ≥0 := fun n ↦ (lam / t) ^ n
  have hdom : ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ w x.length * c x := by
    intro x hx hx0
    refine (hle x hx hx0).trans_eq ?_
    simp only [w, c, div_pow]
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hlam.ne'), one_mul]
  have henergy := hθ.tsum_sq_div_le_tsum_mul_strength c w hdom
  have hgeom : ∑' n, (w n : ℝ≥0∞) < ⊤ := by
    have hq : ((lam / t : ℝ≥0) : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact (div_lt_one ht0).2 hlamt
    have hEq : (∑' n, (w n : ℝ≥0∞)) = ∑' n, ((lam / t : ℝ≥0) : ℝ≥0∞) ^ n := by
      refine tsum_congr fun n ↦ by simp [w]
    rw [hEq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq)
  have hfin : ∑' z : {u : List ℕ // T.IsVertex u ∧ u ≠ []},
      ((θ z.val : ℝ≥0∞) ^ 2 / (c z.val : ℝ≥0∞)) < ⊤ :=
    lt_of_le_of_lt henergy (ENNReal.mul_lt_top hgeom ENNReal.coe_lt_top)
  -- Convert the tree flow to a unit flow to infinity and apply Thomson's bound
  have hunit := isUnitFlowToInfty_treeEdgeFlow hlam hθ hpos
  have hR := ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty
    (T.biasedNetwork_isLocallyFinite lam) hunit
  have hE := flowEnergyToInfty_treeEdgeFlow_le hlam hpos
  exact lt_of_le_of_lt (hR.trans hE)
    (ENNReal.div_lt_top hfin.ne (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hpos.ne')))

/-! ### Recurrence above the branching number: infinite resistance to infinity -/

/-- Any injective walk in `(T.biasedNetwork lam).graph` starting at `T.root` is a ray of `T`. -/
private theorem isRay_of_injective_adj {T : LocallyFiniteTree} {lam : ℝ≥0}
    {p : ℕ → T.Vertex} (hp0 : p 0 = T.root) (hinj : Function.Injective p)
    (hadj : ∀ n, (T.biasedNetwork lam).graph.Adj (p n) (p (n + 1))) :
    T.IsRay (fun n ↦ (p n).val) := by
  have hstep : ∀ n, ∃ j, (p (n + 1)).val = (p n).val ++ [j] := by
    intro n
    induction n with
    | zero =>
      have hpos : 0 < (T.biasedNetwork lam).cond (p 0) (p 1) :=
        ElectricalNetwork.cond_pos_of_adj _ (hadj 0)
      rw [biasedNetwork_cond_def] at hpos
      have hcond : ((p 1).val ≠ [] ∧ (p 1).val.dropLast = (p 0).val) ∨
          ((p 0).val ≠ [] ∧ (p 0).val.dropLast = (p 1).val) := by
        by_contra h; rw [ite_eq_right h] at hpos; exact lt_irrefl 0 hpos
      rcases hcond with h1 | ⟨h1, _⟩
      · exact ⟨(p 1).val.getLast h1.1,
          (List.dropLast_append_getLast h1.1).symm.trans (congrArg (· ++ _) h1.2)⟩
      · exact (h1 (by rw [hp0, val_root])).elim
    | succ n ih =>
      obtain ⟨j₀, hj₀⟩ := ih
      have hpos : 0 < (T.biasedNetwork lam).cond (p (n + 1)) (p (n + 2)) :=
        ElectricalNetwork.cond_pos_of_adj _ (hadj (n + 1))
      rw [biasedNetwork_cond_def] at hpos
      have hcond : ((p (n + 2)).val ≠ [] ∧ (p (n + 2)).val.dropLast = (p (n + 1)).val) ∨
          ((p (n + 1)).val ≠ [] ∧ (p (n + 1)).val.dropLast = (p (n + 2)).val) := by
        by_contra h; rw [ite_eq_right h] at hpos; exact lt_irrefl 0 hpos
      rcases hcond with h1 | ⟨_, h2⟩
      · exact ⟨(p (n + 2)).val.getLast h1.1,
          (List.dropLast_append_getLast h1.1).symm.trans (congrArg (· ++ _) h1.2)⟩
      · have hEq : p (n + 2) = p n := Subtype.ext (by
          rw [← h2, hj₀, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil])
        have := hinj hEq
        omega
  exact isRay_iff.2 ⟨by rw [hp0, val_root], fun n ↦ ⟨(p (n + 1)).property, hstep n⟩⟩

/-- Lifting a finite tree cutset `D` to a finite edge cutset in `(T.biasedNetwork lam).graph`. -/
private noncomputable def cutsetEdges {D : Set (List ℕ)} (hDfin : D.Finite) :
    Finset (Sym2 T.Vertex) :=
  hDfin.toFinset.image fun u ↦
    if hu : T.IsVertex u then s(⟨u.dropLast, hu.of_prefix u.dropLast_prefix⟩, ⟨u, hu⟩)
    else s(T.root, T.root)

/-- Every injective walk from `T.root` in `(T.biasedNetwork lam).graph` crosses
`T.cutsetEdges hDfin`. -/
private theorem exists_mem_cutsetEdges {T : LocallyFiniteTree} {lam : ℝ≥0}
    {D : Set (List ℕ)} (hDfin : D.Finite) (hD : T.IsCutset D) {p : ℕ → T.Vertex}
    (hp0 : p 0 = T.root) (hinj : Function.Injective p)
    (hadj : ∀ n, (T.biasedNetwork lam).graph.Adj (p n) (p (n + 1))) :
    ∃ n, s(p n, p (n + 1)) ∈ T.cutsetEdges hDfin := by
  have hray := isRay_of_injective_adj hp0 hinj hadj
  obtain ⟨n, hn⟩ := hD.exists_pos_apply_mem hray
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  obtain ⟨j, hj⟩ := hray.exists_apply_succ m
  refine ⟨m, Finset.mem_image.2 ⟨(p (m + 1)).val, hDfin.mem_toFinset.2 hn.2, ?_⟩⟩
  simp only [dite_eq_left (p (m + 1)).property]
  have hdrop : (p (m + 1)).val.dropLast = (p m).val := by
    rw [hj, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  have hsub : (⟨(p (m + 1)).val.dropLast,
      (p (m + 1)).property.of_prefix (p (m + 1)).val.dropLast_prefix⟩ : T.Vertex) = p m :=
    Subtype.ext hdrop
  rw [hsub]

/-- Total edge conductance of `T.cutsetEdges hDfin` is bounded by the cutset sum over any
superset `C ⊇ D`. -/
private theorem sum_edgeCond_cutsetEdges_le {T : LocallyFiniteTree} {lam : ℝ≥0} (hlam : 0 < lam)
    {C D : Set (List ℕ)} (hDC : D ⊆ C) (hDfin : D.Finite) (hD : T.IsCutset D) :
    ∑ e ∈ T.cutsetEdges hDfin, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond e) ≤
      ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
  calc ∑ e ∈ T.cutsetEdges hDfin, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond e)
      ≤ ∑ u ∈ hDfin.toFinset, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond
          (if hu : T.IsVertex u then s(⟨u.dropLast, hu.of_prefix u.dropLast_prefix⟩, ⟨u, hu⟩)
          else s(T.root, T.root))) := Finset.sum_image_le_of_nonneg (fun _ _ ↦ zero_le)
    _ = ∑ u ∈ hDfin.toFinset, (lam : ℝ≥0∞)⁻¹ ^ u.length := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huD : u ∈ D := hDfin.mem_toFinset.1 hu
        simp only [dite_eq_left (hD.isVertex huD), ElectricalNetwork.edgeCond_mk]
        rw [biasedNetwork_cond_child T lam ⟨hD.ne_nil huD, rfl⟩, ← NNReal.coe_pow,
          ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_inv (pow_ne_zero _ hlam.ne'), ENNReal.coe_pow, ENNReal.inv_pow]
    _ ≤ ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
        let s : Finset C := hDfin.toFinset.attach.image fun u ↦
          ⟨u.val, hDC (hDfin.mem_toFinset.1 u.property)⟩
        have hEq : ∑ u ∈ hDfin.toFinset, (lam : ℝ≥0∞)⁻¹ ^ u.length =
            ∑ x ∈ s, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach hDfin.toFinset]
          · rintro ⟨a, _⟩ _ ⟨b, _⟩ _ h
            exact Subtype.ext (by simpa using congrArg Subtype.val h)
        rw [hEq]
        exact sum_le_tsum s

/-- **Electrical recurrence above the branching number** (Lyons 1990; Lyons–Peres Theorem 3.5):
on an infinite locally finite tree, for `T.branchingNumber < lam`, the effective resistance from
`T.root` to infinity in `T.biasedNetwork lam` is `⊤`. -/
theorem resistanceToInfty_biasedNetwork_eq_top {T : LocallyFiniteTree} (hT : ¬T.IsFinite)
    {lam : ℝ≥0} (hbr : T.branchingNumber < lam) :
    (T.biasedNetwork lam).resistanceToInfty T.root = ⊤ := by
  have : Infinite T.Vertex := (infinite_vertex_iff T).2 hT
  have hlam : 0 < lam :=
    ENNReal.coe_pos.1 (lt_trans zero_lt_one (lt_of_le_of_lt (one_le_branchingNumber hT) hbr))
  have hinf0 : (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
      ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length) = 0 := by
    by_contra hne
    rw [branchingNumber_def] at hbr
    exact not_le_of_gt hbr (le_sSup (Set.mem_ofPred_eq.mpr (pos_iff_ne_zero.2 hne)))
  refine eq_top_iff.2 (le_of_forall_lt fun r hr ↦ ?_)
  have hε : 0 < (r + 1)⁻¹ := ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨hr.ne, ENNReal.one_ne_top⟩)
  have hex : ∃ C, T.IsCutset C ∧ ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length < (r + 1)⁻¹ := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (hinf0 ▸ le_iInf₂ hall) hε
  obtain ⟨C, hC, hCsum⟩ := hex
  obtain ⟨D, hDC, hDfin, hD⟩ := hC.exists_finite_subset
  have hNW := ElectricalNetwork.tsum_inv_le_resistanceToInfty
    (T.biasedNetwork_isLocallyFinite lam) (T.biasedNetwork_graph_connected hlam)
    (ι := Unit) (cuts := fun _ ↦ T.cutsetEdges hDfin) (fun _ _ h ↦ (h rfl).elim)
    (fun _ _ hp0 hinj hadj ↦ exists_mem_cutsetEdges hDfin hD hp0 hinj hadj)
  rw [tsum_fintype, Fintype.sum_unique] at hNW
  have hEsum : ∑ e ∈ T.cutsetEdges hDfin, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond e) <
      (r + 1)⁻¹ :=
    lt_of_le_of_lt (sum_edgeCond_cutsetEdges_le hlam hDC hDfin hD) hCsum
  have h1 : r + 1 ≤ (∑ e ∈ T.cutsetEdges hDfin,
      ENNReal.ofReal ((T.biasedNetwork lam).edgeCond e))⁻¹ := by
    rw [← inv_inv (r + 1)]
    exact ENNReal.inv_le_inv.2 hEsum.le
  exact lt_of_lt_of_le (lt_of_lt_of_le (ENNReal.lt_add_right hr.ne one_ne_zero) h1) hNW

end TauCeti.LocallyFiniteTree
