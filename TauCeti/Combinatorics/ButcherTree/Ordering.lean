/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Combinatorics.ButcherTree.Finite
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Orderings of rooted trees

A rooted tree `t` is represented by finitely many ordered trees, its *orderings*: the ordered
trees `τ` with `mk τ = t`. Their number `ν(t)` is tied to the symmetry `σ(t)` by
`σ(t) ν(t) = ∏_v (number of children of v)!`, the ordered weight of `t`. This identity converts a
sum over ordered trees with weight `1 / ∏_v (number of children of v)!`, the form in which
Taylor expansions over ordered trees arise, into a sum over rooted trees with weight `1 / σ(t)`,
the normalization of B-series.

The orderings of `[t₁, …, t_m]` are obtained by arranging the multiset `t₁, …, t_m` along
`Fin m` and choosing an ordering of each entry. There are `m! / ∏ᵤ μᵤ!` arrangements, where `μᵤ`
is the number of children equal to `u`; this factor is the one the symmetry `σ` accounts for.

## Main declarations

* `TauCeti.ButcherTree.orderingCount t`: the number `ν(t)` of orderings of `t`.

## Main results

* `TauCeti.ButcherTree.finite_mk_eq`: a rooted tree has finitely many orderings.
* `TauCeti.ButcherTree.orderingCount_pos`: and at least one.
* `TauCeti.ButcherTree.orderingCount_node_mul_prod_factorial`: the recursion
  `ν([t₁, …, t_m]) ∏ᵤ μᵤ! = m! ν(t₁) ⋯ ν(t_m)`.
* `TauCeti.ButcherTree.symmetry_mul_orderingCount`: `σ(t) ν(t)` is the ordered weight of `t`.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer,
  2006, Section III.1.4, (1.30)–(1.32), p. 60.
-/

public section

open Finset

namespace TauCeti

namespace ButcherTree

open OrderedTree

/-- The number `ν(t)` of orderings of a rooted tree `t`: the number of ordered trees `τ` with
`mk τ = t`. -/
noncomputable def orderingCount (t : ButcherTree) : ℕ := Nat.card {τ : OrderedTree // mk τ = t}

/-- Unfolds `TauCeti.ButcherTree.orderingCount`. -/
theorem orderingCount_def (t : ButcherTree) :
    t.orderingCount = Nat.card {τ : OrderedTree // mk τ = t} :=
  (rfl)

/-- An ordered tree with `m` children whose rooted trees form the multiset `s` is a family of
`m` ordered trees: `OrderedTree.node m` is a bijection onto the orderings of `[s]`. -/
private theorem bijective_node {m : ℕ} {s : Multiset ButcherTree}
    (hm : Multiset.card s = m) :
    Function.Bijective fun ch : {ch : Fin m → OrderedTree //
        Finset.univ.val.map (fun i ↦ mk (ch i)) = s} ↦
      (⟨.node m ch.val, by rw [mk_node, ← Fin.univ_val_map, ch.property]⟩ :
        {τ : OrderedTree // mk τ = node s}) := by
  refine ⟨fun ch ch' h ↦ Subtype.ext ?_, ?_⟩
  · simpa using h
  · rintro ⟨⟨m', ch⟩, h⟩
    rw [mk_node, node_inj] at h
    obtain rfl : m' = m := by simpa [← hm] using congrArg Multiset.card h
    exact ⟨⟨ch, by rw [Fin.univ_val_map, h]⟩, rfl⟩

/-- The orderings of `[s]` are the arrangements `f` of `s` along `Fin (card s)` together with an
ordering of each entry `f i`. -/
private noncomputable def mkEqNodeEquiv (s : Multiset ButcherTree) :
    {τ : OrderedTree // mk τ = node s} ≃
      Σ f : {f : Fin (Multiset.card s) → ButcherTree // Finset.univ.val.map f = s},
        ∀ i, {τ : OrderedTree // mk τ = f.val i} :=
  (Equiv.ofBijective _ (bijective_node rfl)).symm.trans <|
    (Equiv.sigmaSubtypeFiberEquivSubtype (fun ch : Fin (Multiset.card s) → OrderedTree ↦
      fun i ↦ mk (ch i)) (p := fun ch ↦ Finset.univ.val.map (fun i ↦ mk (ch i)) = s)
      (q := fun f ↦ Finset.univ.val.map f = s) fun _ ↦ Iff.rfl).symm.trans <|
    Equiv.sigmaCongrRight fun f ↦ (Equiv.subtypeEquivRight fun _ ↦ funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun i τ ↦ mk τ = f.val i))

/-- A rooted tree has finitely many orderings. -/
instance finite_mk_eq (t : ButcherTree) : Finite {τ : OrderedTree // mk τ = t} := by
  induction t using induction_on with
  | h s ih =>
    have (f : {f : Fin (Multiset.card s) → ButcherTree // Finset.univ.val.map f = s}) (i) :
        Finite {τ : OrderedTree // mk τ = f.val i} :=
      ih _ <| by simpa only [f.property] using Multiset.mem_map_of_mem f.val (mem_univ_val i)
    exact Finite.of_equiv _ (mkEqNodeEquiv s).symm

/-- A rooted tree has at least one ordering, its representative `t.out`. -/
theorem orderingCount_pos (t : ButcherTree) : 0 < t.orderingCount :=
  Nat.card_pos_iff.2 ⟨⟨⟨t.out, mk_out t⟩⟩, inferInstance⟩

/-- The number of orderings of `[t₁, …, t_m]` satisfies
`ν([t₁, …, t_m]) ∏ᵤ μᵤ! = m! ν(t₁) ⋯ ν(t_m)`, where `μᵤ` is the number of children equal to
`u`. -/
theorem orderingCount_node_mul_prod_factorial (s : Multiset ButcherTree) :
    (node s).orderingCount * ∏ u ∈ s.toFinset, (s.count u).factorial =
      (Multiset.card s).factorial * (s.map orderingCount).prod := by
  have hprod (f : {f : Fin (Multiset.card s) → ButcherTree // Finset.univ.val.map f = s}) :
      Nat.card (∀ i, {τ : OrderedTree // mk τ = f.val i}) = (s.map orderingCount).prod := by
    rw [Nat.card_pi, Finset.prod_eq_multiset_prod]
    conv_rhs => rw [← f.property, Multiset.map_map]
    simp only [Function.comp_def, orderingCount_def]
  -- An ordering is an arrangement of `s` along `Fin m`, of which there are `m! / ∏ᵤ μᵤ!`, with an
  -- ordering of each entry, of which there are `ν(t₁) ⋯ ν(t_m)` for every arrangement.
  have := Fintype.ofFinite {f : Fin (Multiset.card s) → ButcherTree //
    Finset.univ.val.map f = s}
  have harr := Nat.card_subtype_map_univ_eq_mul_prod_factorial
    (X := Fin (Multiset.card s)) (σ := s) (by simp)
  rw [Fintype.card_fin] at harr
  rw [orderingCount_def, Nat.card_congr (mkEqNodeEquiv s), Nat.card_sigma,
    Finset.sum_const_nat fun f _ ↦ hprod f, Finset.card_univ, ← Nat.card_eq_fintype_card, ← harr]
  ring

/-- The symmetry and the number of orderings of a rooted tree multiply to its ordered weight:
`σ(t) ν(t) = ∏_v (number of children of v)!`. -/
theorem symmetry_mul_orderingCount (t : ButcherTree) :
    t.symmetry * t.orderingCount = t.orderedWeight := by
  induction t using induction_on with
  | h s ih =>
    -- `σ([s]) ν([s]) = ∏ σ(tᵢ) · (ν([s]) ∏ᵤ μᵤ!) = m! ∏ σ(tᵢ) ν(tᵢ)`.
    calc (node s).symmetry * (node s).orderingCount
        = (s.map symmetry).prod *
            ((node s).orderingCount * ∏ u ∈ s.toFinset, (s.count u).factorial) := by
          rw [symmetry_node]
          ring
      _ = (Multiset.card s).factorial * (s.map fun t ↦ t.symmetry * t.orderingCount).prod := by
          rw [orderingCount_node_mul_prod_factorial, Multiset.prod_map_mul]
          ring
      _ = (node s).orderedWeight := by
          rw [orderedWeight_node, Multiset.map_congr rfl ih]

end ButcherTree

/-- There are finitely many ordered trees with at most `n` vertices, since each rooted tree
has finitely many orderings. -/
theorem OrderedTree.finite_setOf_order_le (n : ℕ) : {σ : OrderedTree | σ.order ≤ n}.Finite := by
  simpa only [Set.preimage_ofPred_eq, ButcherTree.order_mk] using
    (ButcherTree.finite_setOf_order_le n).preimage' (f := ButcherTree.mk)
      fun t _ ↦ Set.finite_coe_iff.1 (ButcherTree.finite_mk_eq t)

/-- The ordered trees of order at most `n`. -/
noncomputable def OrderedTree.treesLE (n : ℕ) : Finset OrderedTree :=
  (OrderedTree.finite_setOf_order_le n).toFinset

/-- Membership in the bounded set of ordered trees is determined by the order. -/
@[simp]
theorem OrderedTree.mem_treesLE {n : ℕ} {τ : OrderedTree} : τ ∈ OrderedTree.treesLE n ↔
    τ.order ≤ n := by
  simp [OrderedTree.treesLE]

end TauCeti
