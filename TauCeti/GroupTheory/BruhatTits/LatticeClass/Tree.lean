/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import TauCeti.RingTheory.LocalRing.Module

/-!
# The lattice classes of a plane form a tree

Let `O` be a discrete valuation ring with fraction field `K` and maximal ideal `𝔪`, and let `V` be
a finite-dimensional `K`-vector space. This file proves that the adjacency graph
`TauCeti.LatticeClass.graph O K V` of homothety classes of full `O`-lattices in `V` is connected,
and that it is a tree when `V` has dimension at most two. For `V = K²` this is the tree of
`SL₂(K)` (Serre, *Trees*, Chapter II, §1.1, Theorem 1).

*Connectedness.* Given full lattices `M ≤ L` with `𝔪ⁿ L ≤ M`, the lattice `L' = M + 𝔪 L` lies
between `𝔪 L` and `L`. Either `L' = L`, and then `M = L` by Nakayama's lemma; or `L' = 𝔪 L`, and
then `ϖ⁻¹ M ≤ L` is a representative of the class of `M` with `𝔪ⁿ⁻¹ L ≤ ϖ⁻¹ M`; or the class of
`L'` is adjacent to that of `L` and `𝔪ⁿ⁻¹ L' ≤ M`. Induction on `n` joins the classes of `L` and
`M` by a walk, and every two classes have representatives in this position. This part holds in
every dimension.

*Acyclicity.* A walk which never immediately retraces an edge, such as a cycle, lifts to a chain of
representatives `L₀ ⊋ L₁ ⊋ ⋯ ⊋ Lₙ` with `𝔪 Lᵢ ⊊ Lᵢ₊₁ ⊊ Lᵢ` and `Lᵢ₊₂ ≠ 𝔪 Lᵢ`. In dimension at
most two, `Lᵢ₊₂` and `𝔪 Lᵢ` are distinct lines of the plane `Lᵢ₊₁ ⧸ 𝔪 Lᵢ₊₁`, so they meet in
`𝔪 Lᵢ₊₁` (`TauCeti.IsLocalRing.inf_le_maximalIdeal_smul`). Going back along the chain, it follows
that `Lₙ` is not contained in `𝔪 Lᵢ` for any `i < n`. For a closed walk `Lₙ` is a homothetic
multiple of `L₀` strictly inside it, hence inside `𝔪 L₀`, a contradiction.

## Main results

* `TauCeti.LatticeClass.graph_adj_mk_right_iff`: adjacency of two classes, read on a fixed
  representative of the second one.
* `TauCeti.LatticeClass.graph_connected`: over a finite-dimensional space the graph of lattice
  classes is connected.
* `TauCeti.LatticeClass.graph_isAcyclic`: in dimension at most two it has no cycles.
* `TauCeti.LatticeClass.graph_isTree`: in dimension at most two it is a tree.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.1, Theorem 1.
-/

public section

open scoped Pointwise
open IsLocalRing (maximalIdeal)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- **Adjacency on a fixed representative of the second class.** A class `x` is adjacent to the
class of `M` exactly when it has a representative `L` with `𝔪 L ⊊ M ⊊ L`. -/
theorem graph_adj_mk_right_iff {x : LatticeClass O K V} {M : fullLattices O K V} :
    (graph O K V).Adj x (mk M) ↔ ∃ L : fullLattices O K V, mk L = x ∧
      maximalIdeal O • (L : Submodule O V) < M ∧ (M : Submodule O V) < L := by
  refine ⟨fun h => ?_, fun ⟨L, hL, h₁, h₂⟩ => hL ▸ graph_adj_mk_of_lt h₁ h₂⟩
  induction x using ind with | h N => ?_
  obtain ⟨-, π, -, -, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
  obtain ⟨a, h₁, h₂⟩ := graph_adj_mk_iff.1 h.symm
  -- The representative `ϖ⁻¹ a N` of the class of `N` has `𝔪 (ϖ⁻¹ a N) = a N`.
  have ha : maximalIdeal O • (((π⁻¹ * a) • N : fullLattices O K V) : Submodule O V) =
      a • (N : Submodule O V) := by
    rw [h𝔪, SubMulAction.val_smul, mul_smul, smul_inv_smul]
  refine ⟨(π⁻¹ * a) • N, mk_smul _ _, ha ▸ h₂, ?_⟩
  rw [SubMulAction.val_smul, mul_smul, ← inv_smul_smul π (M : Submodule O V)]
  exact Submodule.pointwise_smul_lt_pointwise_smul_iff.2 ((h𝔪 _).symm.trans_lt h₁)

section Connected

/-- Full lattices `M ≤ L` with `𝔪ⁿ L ≤ M` have classes joined by a walk. -/
private theorem reachable_mk_of_le (n : ℕ) {L M : fullLattices O K V}
    (hML : (M : Submodule O V) ≤ L) (hLM : maximalIdeal O ^ n • (L : Submodule O V) ≤ M) :
    (graph O K V).Reachable (mk L) (mk M) := by
  induction n generalizing L M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hLM
    rw [Subtype.ext (le_antisymm hML hLM)]
  | succ n ih =>
    obtain ⟨-, π, -, -, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
    -- The lattice `L' = M + 𝔪 L` lies between `𝔪 L` and `L`.
    set L' : Submodule O V := M ⊔ maximalIdeal O • (L : Submodule O V) with hL'
    have h𝔪L : maximalIdeal O • (L : Submodule O V) ≤ L' := le_sup_right
    have hL'L : L' ≤ L := sup_le hML Submodule.smul_le_right
    rcases hL'L.eq_or_lt with hL'L | hL'L
    · -- If `M + 𝔪 L = L`, then `M = L` by Nakayama's lemma.
      have : (L : Submodule O V) ≤ M :=
        Submodule.le_of_le_smul_of_le_jacobson (Submodule.IsLattice.fg K (L : Submodule O V))
          (IsLocalRing.maximalIdeal_le_jacobson ⊥ |>.trans Ideal.jacobson_bot.le) hL'L.ge
      rw [Subtype.ext (le_antisymm hML this)]
    rcases h𝔪L.eq_or_lt with h𝔪L' | h𝔪L'
    · -- If `M ≤ 𝔪 L = ϖ L`, pass to the representative `ϖ⁻¹ M ≤ L` of the class of `M`.
      have hM𝔪 : (M : Submodule O V) ≤ π • (L : Submodule O V) := h𝔪 _ ▸ h𝔪L' ▸ le_sup_left
      rw [← mk_smul π⁻¹ M]
      refine ih ?_ ?_
      · rw [SubMulAction.val_smul, ← inv_smul_smul π (L : Submodule O V)]
        exact Submodule.pointwise_smul_le_pointwise_smul_iff.2 hM𝔪
      · have : π • (maximalIdeal O ^ n • (L : Submodule O V)) ≤ M := by
          rwa [← h𝔪, ← Submodule.mul_smul, ← pow_succ']
        rw [SubMulAction.val_smul, ← inv_smul_smul π (maximalIdeal O ^ n • (L : Submodule O V))]
        exact Submodule.pointwise_smul_le_pointwise_smul_iff.2 this
    · -- Otherwise the class of `L'` is adjacent to that of `L`, and `𝔪ⁿ L' ≤ M`.
      let L'' : fullLattices O K V :=
        ⟨L', mem_fullLattices.2 (Submodule.IsFullLattice.of_maximalIdeal_smul_le K h𝔪L hL'L.le)⟩
      have hL'' : (L'' : Submodule O V) = L' := rfl
      refine (graph_adj_mk_of_lt (L := L) (M := L'') h𝔪L' hL'L).reachable.trans
        (ih (hL''.symm ▸ le_sup_left) ?_)
      rw [hL'', hL', Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ]
      exact sup_le Submodule.smul_le_right hLM

/-- **The graph of lattice classes is connected.** Over a discrete valuation ring with fraction
field `K`, any two homothety classes of full lattices in a finite-dimensional `K`-vector space are
joined by a walk in `TauCeti.LatticeClass.graph`. -/
theorem graph_connected [FiniteDimensional K V] : (graph O K V).Connected := by
  have : Nonempty (LatticeClass O K V) :=
    ⟨mk ⟨_, mem_fullLattices.2 (Submodule.IsFullLattice.span_range_basis (R := O) K
      (Module.finBasis K V))⟩⟩
  refine ⟨fun x y => ?_⟩
  induction x using ind with | h L => ?_
  induction y using ind with | h M => ?_
  obtain ⟨ϖ, π, hϖ, hπ, -⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
  -- Rescale `M` into `L`, then find `k` with `𝔪ᵏ L` inside the rescaled `M`.
  obtain ⟨n, hn⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le K (L : Submodule O V)
    (Submodule.IsLattice.fg K (M : Submodule O V))
  rw [Submodule.maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ] at hn
  obtain ⟨k, hk⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le K
    ((π ^ n • M : fullLattices O K V) : Submodule O V)
    (Submodule.IsLattice.fg K (L : Submodule O V))
  rw [← mk_smul (π ^ n) M]
  exact reachable_mk_of_le k hn hk

end Connected

section Acyclic

/-- **A walk without backtracking lifts to a descending chain of lattices.** In dimension at most
two, let `p` be a nonempty walk from `u` to `w` whose consecutive edges are distinct, and let `M`
represent `w`. Then `u` and the second vertex of `p` have representatives `L` and `L'` with
`𝔪 L ⊊ L' ⊊ L` and `M ≤ L'`, and `M` is not contained in `𝔪 L`. -/
private theorem exists_lt_of_isChain_edges (hV : Module.finrank K V ≤ 2)
    {u w : LatticeClass O K V} (p : (graph O K V).Walk u w)
    (hp : List.IsChain (· ≠ ·) p.edges) (hnil : ¬p.Nil) (M : fullLattices O K V)
    (hM : mk M = w) :
    ∃ L L' : fullLattices O K V, mk L = u ∧ mk L' = p.snd ∧
      maximalIdeal O • (L : Submodule O V) < L' ∧ (L' : Submodule O V) < L ∧
      (M : Submodule O V) ≤ L' ∧ ¬(M : Submodule O V) ≤ maximalIdeal O • (L : Submodule O V) := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hnil
  | @cons u v w h q ih =>
    rw [SimpleGraph.Walk.snd_cons]
    by_cases hq : q.Nil
    · -- A single edge from `u` to the class of `M`.
      obtain rfl := hq.eq
      subst hM
      obtain ⟨L, hL, h₁, h₂⟩ := graph_adj_mk_right_iff.1 h
      exact ⟨L, M, hL, rfl, h₁, h₂, le_rfl, h₁.not_ge⟩
    rw [SimpleGraph.Walk.edges_cons] at hp
    obtain ⟨L', L'', hL', hL'', h₁, h₂, hML'', hM𝔪⟩ := ih hp.tail hq hM
    obtain ⟨L, hL, h𝔪L, hL'L⟩ := graph_adj_mk_right_iff.1 (hL' ▸ h)
    refine ⟨L, L', hL, hL', h𝔪L, hL'L, hML''.trans h₂.le, fun hM => hM𝔪 ?_⟩
    -- The walk does not return to `u` after `v`, so `L''` and `𝔪 L` are distinct lines of
    -- `L' ⧸ 𝔪 L'`, which meet in `𝔪 L'`.
    have hu : u ≠ q.snd := by
      rw [← q.cons_tail_eq hq, SimpleGraph.Walk.edges_cons] at hp
      rintro rfl
      exact List.rel_of_isChain_cons_cons hp Sym2.eq_swap
    have hne : maximalIdeal O • (L : Submodule O V) ≠ L'' := by
      obtain ⟨-, π, -, -, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
      refine fun h => hu ?_
      rw [← hL, ← hL'', ← mk_smul π L]
      exact congrArg mk (Subtype.ext ((h𝔪 _).symm.trans h))
    obtain ⟨e, f, hef⟩ := Submodule.IsFullLattice.exists_span_pair_eq K (L' : Submodule O V) hV
    exact (le_inf hM hML'').trans (IsLocalRing.inf_le_maximalIdeal_smul hef
      (smul_mono_right _ hL'L.le) h𝔪L h₁.le h₂ hne)

/-- **The graph of lattice classes of a plane has no cycles.** Over a discrete valuation ring with
fraction field `K`, the graph `TauCeti.LatticeClass.graph` of a `K`-vector space of dimension at
most two is acyclic. -/
theorem graph_isAcyclic (hV : Module.finrank K V ≤ 2) : (graph O K V).IsAcyclic := by
  intro v c hc
  obtain ⟨M, rfl⟩ := mk_surjective v
  obtain ⟨L, L', hL, -, -, hL'L, hML', hM𝔪⟩ := exists_lt_of_isChain_edges hV c
    hc.isTrail.edges_nodup.isChain hc.not_nil M rfl
  -- `M` is a homothetic multiple of `L` strictly inside it, hence inside `𝔪 L`.
  obtain ⟨a, rfl⟩ := mk_eq_mk_iff.1 hL.symm
  rw [SubMulAction.val_smul] at hML' hM𝔪
  exact hM𝔪 (Submodule.smul_le_maximalIdeal_smul_of_smul_lt (hML'.trans_lt hL'L))

/-- **The lattice classes of a plane form a tree.** Over a discrete valuation ring `O` with fraction
field `K`, the homothety classes of full `O`-lattices in a `K`-vector space of dimension at most
two, with the adjacency `𝔪 L ⊊ M ⊊ L`, form a tree. For `V = K²` this is the tree of `SL₂(K)`
(Serre, *Trees*, Chapter II, §1.1, Theorem 1). -/
theorem graph_isTree [FiniteDimensional K V] (hV : Module.finrank K V ≤ 2) :
    (graph O K V).IsTree :=
  ⟨graph_connected, graph_isAcyclic hV⟩

end Acyclic

end TauCeti.LatticeClass
