/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Basic
public import TauCeti.Combinatorics.Tree.BranchingNumber
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.NashWilliams
import TauCeti.Data.List.DropLastEdge
import TauCeti.Data.List.Infix

/-!
# Biased networks on trees

The `λ`-biased network of a locally finite plane tree `T` has conductance `λ ^ (-|x|)` on the edge
between a non-root vertex `x` and its parent. For `0 < λ < br T`, where `br T` is the branching
number, its resistance from the root to infinity is finite. On an infinite tree the reciprocal of
this resistance is at most `∑ λ ^ (-|x|)` over every cutset, so the resistance is infinite for
`br T < λ`. These are the electrical parts of the two halves of Lyons's theorem; the random walk is
not treated here.

## Main definitions

* `TauCeti.LocallyFiniteTree.biasedNetwork`: the `λ`-biased network of a locally finite tree.

## Main results

* `TauCeti.LocallyFiniteTree.biasedNetwork_cond_dropLast`: the edge between a vertex `x ≠ []` and
  its parent has conductance `λ ^ (-|x|)`.
* `TauCeti.LocallyFiniteTree.graph_biasedNetwork_adj`: for `0 < λ`, two vertices are adjacent if
  and only if one is the parent of the other.
* `TauCeti.LocallyFiniteTree.connected_graph_biasedNetwork`: for `0 < λ`, the graph of the
  `λ`-biased network is connected.
* `TauCeti.LocallyFiniteTree.isLocallyFiniteNetwork_biasedNetwork`: the `λ`-biased network is
  locally finite, for every `λ ≥ 0`.
* `TauCeti.LocallyFiniteTree.exists_isUnitFlowToInfty_biasedNetwork_and_flowEnergyToInfty_lt_top`:
  for `0 < λ < br T`, the `λ`-biased network has a unit flow of finite energy from the root to
  infinity.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_lt_top`: for `0 < λ < br T`, the
  resistance of the `λ`-biased network from the root to infinity is finite.
* `TauCeti.LocallyFiniteTree.tsum_inv_tsum_le_resistanceToInfty_biasedNetwork`: on an infinite
  tree, the Nash-Williams lower bound for the resistance to infinity by disjoint cutsets.
* `TauCeti.LocallyFiniteTree.tsum_pow_div_generationSize_le_resistanceToInfty_biasedNetwork`: on an
  infinite tree, the resistance to infinity is at least the sum of `λ ^ n` divided by the size of
  the generation `n`, over `n ≥ 1`.
* `TauCeti.LocallyFiniteTree.IsCutset.inv_resistanceToInfty_biasedNetwork_le_tsum`: on an infinite
  tree, the reciprocal of the resistance to infinity is at most the sum over a cutset.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_eq_top`: on an infinite tree, for
  `br T < λ`, the resistance from the root to infinity is infinite.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 3.2 and Theorem 3.5.
-/

public section

open scoped ENNReal Function NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree) {lam : ℝ≥0}

/-- The `λ`-biased network on the vertices of `T`: the edge between a vertex `x ≠ []` and its
parent has conductance `λ ^ (-|x|)`, and other pairs have conductance `0`. For `λ = 0` all
conductances are `0`, since `0⁻¹ = 0`. -/
noncomputable def biasedNetwork (lam : ℝ≥0) : ElectricalNetwork {u : List ℕ // T.IsVertex u} where
  cond x y :=
    if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
      ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
    else 0
  symm x y := by simp only [or_comm, max_comm]
  nonneg x y := by split_ifs <;> positivity

/-- The conductance between two vertices of `T` in the `λ`-biased network. -/
@[simp]
theorem biasedNetwork_cond (lam : ℝ≥0) (x y : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).cond x y =
      if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
        ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
      else 0 := (rfl)

/-- In the `λ`-biased network, the conductance between the parent of a vertex `x ≠ []` and `x` is
`λ ^ (-|x|)`. For `λ = 0` this is `0`, since `0⁻¹ = 0`. -/
theorem biasedNetwork_cond_dropLast (lam : ℝ≥0) {x : {u : List ℕ // T.IsVertex u}}
    (hx : x.val ≠ []) :
    (T.biasedNetwork lam).cond ⟨x.val.dropLast, x.property.dropLast⟩ x =
      ((lam : ℝ) ^ x.val.length)⁻¹ := by
  simp [hx]

/-- For `0 < λ`, two vertices are adjacent in the graph of the `λ`-biased network if and only if
one of them is the parent of the other. -/
theorem graph_biasedNetwork_adj (hlam : 0 < lam) {x y : {u : List ℕ // T.IsVertex u}} :
    (T.biasedNetwork lam).graph.Adj x y ↔
      (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) := by
  rw [ElectricalNetwork.graph_adj, biasedNetwork_cond]
  refine ⟨fun h ↦ of_not_not fun h' ↦ h.2.ne' (ite_eq_right h'), fun h ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    obtain ⟨h0, h1⟩ := or_self_iff.1 h
    exact List.dropLast_ne_self h0 h1
  · rw [ite_eq_left h]
    exact inv_pos.2 (pow_pos (NNReal.coe_pos.2 hlam) _)

/-- For `0 < λ`, the graph of the `λ`-biased network is connected. -/
theorem connected_graph_biasedNetwork (hlam : 0 < lam) :
    (T.biasedNetwork lam).graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨[], isVertex_nil⟩, ?_⟩
  rintro ⟨u, hu⟩
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u j ih =>
    refine (ih hu.of_append).trans (SimpleGraph.Adj.reachable ?_)
    exact (T.graph_biasedNetwork_adj hlam).2 (.inl (by simp))

/-- The `λ`-biased network of a locally finite tree is locally finite, for every `λ ≥ 0`. -/
theorem isLocallyFiniteNetwork_biasedNetwork (lam : ℝ≥0) :
    (T.biasedNetwork lam).IsLocallyFiniteNetwork := by
  refine (ElectricalNetwork.isLocallyFiniteNetwork_def _).2 fun x ↦
    ((T.finite_setOf_isVertex_length_le (x.val.length + 1)).preimage
      Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.property, ?_⟩
  by_contra h
  refine hy ?_
  rw [biasedNetwork_cond, ite_eq_right]
  rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;>
  · have := congrArg List.length h1
    rw [List.length_dropLast] at this
    omega

variable {T}

/-- **Finite energy below the branching number**: for `0 < λ < br T`, the `λ`-biased network of a
locally finite tree `T` has a unit flow of finite energy from the root to infinity. -/
theorem exists_isUnitFlowToInfty_biasedNetwork_and_flowEnergyToInfty_lt_top (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) :
    ∃ Θ, (T.biasedNetwork lam).IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧
      (T.biasedNetwork lam).flowEnergyToInfty Θ < ⊤ := by
  obtain ⟨t, hlt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbr
  rw [ENNReal.coe_lt_coe] at hlt
  have ht0 : 0 < t := hlam.trans hlt
  obtain ⟨θ, hθ, hs, hle⟩ := exists_isFlow_of_lt_branchingNumber ht0 ht
  let c (x : List ℕ) : ℝ≥0 := (lam ^ x.length)⁻¹
  have hc (x : List ℕ) : c x ≠ 0 := inv_ne_zero (pow_ne_zero _ hlam.ne')
  obtain ⟨Θ, hΘ, hE⟩ := hθ.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq (c := c) hs
    (N := T.biasedNetwork lam) (fun x y j h ↦ by simp [c, h])
    fun x _ _ h ↦ absurd h (hc x)
  -- `θ x ≤ (λ / t) ^ |x| * c x`, and `∑ (λ / t) ^ n` converges.
  have hw (n : ℕ) : (t ^ n)⁻¹ = (lam / t) ^ n * (lam ^ n)⁻¹ := by
    have := hlam.ne'
    rw [div_pow]
    field_simp
  have hsum : ∑' n, (((lam / t) ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_geometric ((div_lt_one ht0).2 hlt))
  have hfin := (hθ.tsum_sq_div_le_tsum_mul_strength (w := fun n ↦ (lam / t) ^ n) (c := c)
    fun x hx hx0 ↦ (hle x hx hx0).trans_eq (hw x.length)).trans_lt
      (ENNReal.mul_lt_top hsum.lt_top ENNReal.coe_lt_top)
  refine ⟨Θ, hΘ, ?_⟩
  rw [hE]
  exact ENNReal.div_lt_top hfin.ne (by simp [hs.ne'])

/-- **Finite resistance below the branching number**: for `0 < λ < br T`, the resistance of the
`λ`-biased network of a locally finite tree `T` from the root to infinity is finite. -/
theorem resistanceToInfty_biasedNetwork_lt_top (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ := by
  obtain ⟨Θ, hΘ, hE⟩ :=
    exists_isUnitFlowToInfty_biasedNetwork_and_flowEnergyToInfty_lt_top hlam hbr
  exact (ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty
    (T.isLocallyFiniteNetwork_biasedNetwork lam) hΘ).trans_lt hE

/-- The `0`-biased network has no edges, so its resistance to infinity is `0`, a junk value: all
wired networks with at least two vertices are disconnected. -/
@[simp]
theorem resistanceToInfty_biasedNetwork_zero (x : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork 0).resistanceToInfty x = 0 := by
  classical
  refine nonpos_iff_eq_zero.1 ((T.biasedNetwork 0).resistanceToInfty_le_iff.2 fun S ↦ ?_)
  by_cases hx : x ∈ S
  swap
  · simp [hx]
  have hcond (y z) : (T.biasedNetwork 0).cond y z = 0 := by
    rw [biasedNetwork_cond, ite_eq_right_iff]
    intro h
    have hyz : max y.val.length z.val.length ≠ 0 := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> have := List.length_pos_iff.2 h <;> omega
    simp [hyz]
  rw [ElectricalNetwork.wiredResistance_of_mem _ hx,
    ElectricalNetwork.effResistance_eq_zero_of_not_connected, ENNReal.ofReal_zero]
  intro h
  have : Nonempty S := ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy⟩ := h.preconnected.exists_adj_of_nontrivial (some ⟨x, hx⟩)
  rw [ElectricalNetwork.graph_adj] at hy
  cases y <;> simp [hcond, -biasedNetwork_cond] at hy

/-- For `0 < λ`, of two adjacent vertices of the `λ`-biased network, one is a child of the other. -/
private theorem exists_eq_append_singleton_of_adj (hlam : 0 < lam) {x y : {u // T.IsVertex u}}
    (h : (T.biasedNetwork lam).graph.Adj x y) :
    (∃ j, y.val = x.val ++ [j]) ∨ ∃ j, x.val = y.val ++ [j] := by
  obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ := (T.graph_biasedNetwork_adj hlam).1 h
  · exact .inl ((exists_eq_append_singleton_iff h0).2 (Subtype.ext h1.symm))
  · exact .inr ((exists_eq_append_singleton_iff h0).2 (Subtype.ext h1.symm))

/-- For `0 < λ`, an injective path from the root in the `λ`-biased network is a ray of the tree. -/
private theorem isRay_of_injective (hlam : 0 < lam) {p : ℕ → {u // T.IsVertex u}}
    (hp0 : (p 0).val = []) (hinj : Function.Injective p)
    (hadj : ∀ n, (T.biasedNetwork lam).graph.Adj (p n) (p (n + 1))) :
    T.IsRay fun n ↦ (p n).val := by
  refine isRay_iff.2 ⟨hp0, fun n ↦ ⟨(p (n + 1)).property, ?_⟩⟩
  induction n with
  | zero =>
    exact (exists_eq_append_singleton_of_adj hlam (hadj 0)).resolve_right fun ⟨j, hj⟩ ↦ by
      simp [hp0] at hj
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    refine (exists_eq_append_singleton_of_adj hlam (hadj (n + 1))).resolve_right fun ⟨j, hj⟩ ↦ ?_
    have := hinj (Subtype.ext (List.append_inj_left' (hi.symm.trans hj) rfl))
    omega

/-- **The Nash-Williams inequality on a tree**: on an infinite locally finite tree, for every
`λ ≥ 0` and all pairwise disjoint cutsets `C k`, finite or not, the resistance of the `λ`-biased
network from the root to infinity is at least the sum over `k` of the reciprocals of
`∑ λ ^ (-|x|)`, `x ∈ C k`, computed in `[0, ∞]`. -/
theorem tsum_inv_tsum_le_resistanceToInfty_biasedNetwork {ι : Type*} {C : ι → Set (List ℕ)}
    (hC : ∀ k, T.IsCutset (C k)) (hdisj : Pairwise (Disjoint on C)) (hT : ¬T.IsFinite)
    (lam : ℝ≥0) :
    ∑' k, (∑' x : C k, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length)⁻¹ ≤
      (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ := by
  classical
  obtain rfl | hlam := eq_zero_or_pos lam
  · obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hT
    refine (tsum_eq_zero_iff.2 fun k ↦ ENNReal.inv_eq_zero.2 ?_).trans_le zero_le
    obtain ⟨n, hn⟩ := (hC k).exists_apply_mem hr
    exact tsum_eq_top_of_eq_top ⟨⟨_, hn⟩, by simp [(hC k).ne_nil hn]⟩
  have : Infinite {u // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
  choose D hDC hDfin hD using fun k ↦ (hC k).exists_finite_subset
  have hfin (k) : {y : {u // T.IsVertex u} | y.val ∈ D k}.Finite :=
    (hDfin k).preimage Subtype.val_injective.injOn
  -- The edge from the parent of `y` to `y`.
  let e (y : {u // T.IsVertex u}) : Sym2 {u // T.IsVertex u} :=
    s(⟨y.val.dropLast, y.property.dropLast⟩, y)
  have he : Function.Injective e := fun y z h ↦ Subtype.ext <| List.sym2_dropLast_injective <| by
    simpa [e, Sym2.eq_swap] using congrArg (Sym2.map Subtype.val) h
  refine le_trans (tsum_le_tsum fun k ↦ ENNReal.inv_le_inv.2 ?_)
    (ElectricalNetwork.tsum_inv_le_resistanceToInfty (T.isLocallyFiniteNetwork_biasedNetwork lam)
      (connected_graph_biasedNetwork T hlam).preconnected (a := ⟨[], isVertex_nil⟩)
      (fun k ↦ (hfin k).toFinset.image e) (fun i j hij ↦ ?_) fun k p hp0 hinj hadj ↦ ?_)
  · let G : List ℕ → ℝ≥0∞ := (C k).indicator fun u ↦ (lam : ℝ≥0∞)⁻¹ ^ u.length
    calc ∑ z ∈ (hfin k).toFinset.image e, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond z)
        = ∑ y ∈ (hfin k).toFinset, ENNReal.ofReal ((T.biasedNetwork lam).edgeCond (e y)) :=
          Finset.sum_image he.injOn
      _ = ∑ y ∈ (hfin k).toFinset, G y.val := Finset.sum_congr rfl fun y hy ↦ by
          have hy : y.val ∈ D k := (hfin k).mem_toFinset.1 hy
          have hc : (T.biasedNetwork lam).edgeCond (e y) = ((lam ^ y.val.length)⁻¹ : ℝ≥0) := by
            simp [e, (hD k).ne_nil hy]
          rw [hc, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (pow_ne_zero _ hlam.ne')]
          simp [G, hDC k hy, ENNReal.inv_pow]
      _ ≤ ∑' y : {u // T.IsVertex u}, G y.val := sum_le_tsum _
      _ ≤ ∑' u, G u := tsum_comp_le_tsum_of_injective Subtype.val_injective G
      _ = _ := (tsum_subtype _ _).symm
  · refine (Finset.disjoint_image he).2 (Finset.disjoint_left.2 fun y hi hj ↦ ?_)
    exact Set.disjoint_left.1 (hdisj hij) (hDC i ((hfin i).mem_toFinset.1 hi))
      (hDC j ((hfin j).mem_toFinset.1 hj))
  · have hray := isRay_of_injective hlam (congrArg Subtype.val hp0) hinj hadj
    obtain ⟨n, hn0, hn⟩ := (hD k).exists_pos_apply_mem hray
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn0
    exact ⟨n, Finset.mem_image.2 ⟨p (n + 1), (hfin k).mem_toFinset.2 hn, congrArg (s(·, p (n + 1)))
      ((exists_eq_append_singleton_iff (x := p n) (y := p (n + 1)) ((hD k).ne_nil hn)).1
        (hray.exists_apply_succ n)).symm⟩⟩

/-- **The cutset bound**: on an infinite locally finite tree, for every `λ ≥ 0` and every cutset
`C`, finite or not, the reciprocal of the resistance of the `λ`-biased network from the root to
infinity is at most the sum of `λ ^ (-|x|)` over `x ∈ C`, computed in `[0, ∞]`. -/
theorem IsCutset.inv_resistanceToInfty_biasedNetwork_le_tsum {C : Set (List ℕ)}
    (hC : T.IsCutset C) (hT : ¬T.IsFinite) (lam : ℝ≥0) :
    ((T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩)⁻¹ ≤
      ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
  simpa [ENNReal.inv_le_iff_inv_le] using tsum_inv_tsum_le_resistanceToInfty_biasedNetwork
    (fun _ : Unit ↦ hC) Subsingleton.pairwise hT lam

/-- **The level bound**: on an infinite locally finite tree with generations `T_n`, the resistance
of the `λ`-biased network from the root to infinity is at least `∑ λ ^ n / |T_n|` over `n ≥ 1`. -/
theorem tsum_pow_div_generationSize_le_resistanceToInfty_biasedNetwork (hT : ¬T.IsFinite)
    (lam : ℝ≥0) :
    ∑' n : ℕ, (lam : ℝ≥0∞) ^ (n + 1) / T.generationSize (n + 1) ≤
      (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ := by
  refine le_of_eq_of_le (tsum_congr fun n ↦ ?_) <| tsum_inv_tsum_le_resistanceToInfty_biasedNetwork
    (C := fun n ↦ {x | T.IsVertex x ∧ x.length = n + 1})
    (fun n ↦ T.isCutset_setOf_isVertex_length n.succ_ne_zero)
    (fun i j hij ↦ Set.disjoint_left.2 fun x hi hj ↦
      hij (Nat.succ_injective (hi.2.symm.trans hj.2))) hT lam
  have hn : T.generationSize (n + 1) ≠ 0 := fun h ↦
    hT (isFinite_iff_exists_generationSize_eq_zero.2 ⟨_, h⟩)
  rw [tsum_setOf_isVertex_length_comp_length ((lam : ℝ≥0∞)⁻¹ ^ ·), nsmul_eq_mul,
    ENNReal.mul_inv (.inl (Nat.cast_ne_zero.2 hn)) (.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.inv_pow, inv_inv, mul_comm, div_eq_mul_inv]

/-- **Infinite resistance above the branching number**: on an infinite locally finite tree, if
`br T < λ`, then the resistance of the `λ`-biased network from the root to infinity is infinite. -/
theorem resistanceToInfty_biasedNetwork_eq_top (hT : ¬T.IsFinite)
    (hbr : T.branchingNumber < lam) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ = ⊤ := by
  rw [← ENNReal.inv_eq_zero, ← nonpos_iff_eq_zero,
    ← iInf_isCutset_tsum_eq_zero_of_branchingNumber_lt hbr]
  exact le_iInf₂ fun C hC ↦ hC.inv_resistanceToInfty_biasedNetwork_le_tsum hT lam

end TauCeti.LocallyFiniteTree
