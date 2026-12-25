/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Basic
public import TauCeti.Combinatorics.Tree.BranchingNumber
import TauCeti.Data.List.Infix

/-!
# Biased networks on trees

The `λ`-biased network of a locally finite plane tree `T` has conductance `λ ^ (-|x|)` on the edge
between a non-root vertex `x` and its parent. For `0 < λ < br T`, where `br T` is the branching
number, its resistance from the root to infinity is finite. This is the electrical part of the
transience half of Lyons's theorem; the random walk is not treated here.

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

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 3.2.
-/

public section

open scoped ENNReal NNReal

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

end TauCeti.LocallyFiniteTree
