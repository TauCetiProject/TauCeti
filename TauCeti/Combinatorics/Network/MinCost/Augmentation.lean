/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MinCost.ReducedCost

/-!
# Shortest-path augmentation of minimum-cost flows

Let `f` be a minimum-cost assignment of excess `b` between the bounds `lo` and `hi`, and let `P`
be a path of residual arrows from `s` to `t` whose residual cost is least among the residual paths
from `s` to `t` along arrows of positive residual capacity. Augmenting `f` along `P` by an amount
`ε` with `0 ≤ ε` and `ε` at most the residual capacity of each arrow of `P` gives a feasible
assignment of excess `b` raised by `ε` at `t` and lowered by `ε` at `s`, and this assignment again
has minimum cost for its excess. This is the step of the successive shortest path algorithm.

## Main results

* `TauCeti.isMinCost_residualUpdate_walkAssignment_of_nodup` allows the augmenting walk to
  revisit vertices as long as it repeats no residual arrow.
* `TauCeti.isMinCost_residualUpdate_walkAssignment`: shortest-path augmentation preserves minimum
  cost.

## Implementation notes

For `ε > 0` every arrow of `P` has positive residual capacity, so `P` is a walk along those arrows.
The residual costs are conservative there (`TauCeti.isMinCost_iff_isConservative`), so every walk
along them weighs at least as much as a path, and `P` is a shortest walk. By strong duality
(`TauCeti.isGreatest_isPotential_sub`) some potential `p` rises from `s` to `t` by the residual
cost of `P`, and then the reduced cost of every arrow of `P` is zero
(`TauCeti.IsPotential.eq_add_of_mem_arrows`). For `ε = 0` any potential of
`TauCeti.isMinCost_iff_exists_isPotential` serves.

Instead of describing the residual network after the update, the proof uses complementary
slackness: the potential `p` forces `f` to its lower bound on arrows of positive reduced cost and
to its upper bound on arrows of negative reduced cost (`TauCeti.IsPotential.eq_lo_of_reweight_pos`,
`TauCeti.IsPotential.eq_hi_of_reweight_neg`). The augmentation changes only arrows with
a residual copy on `P`, whose reduced cost is zero, so the new assignment satisfies the same
conditions, and its cost is the dual value of `p` for the new excess
(`TauCeti.flowCost_eq_dualValue_excessAt`), which certifies minimum cost.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017, §4.6, Proposition 5, pp. 72–73.
* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, §9.7 (the successive shortest path algorithm).
-/

public section

namespace TauCeti

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]
variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
variable {lo hi : Assignment Q K} {b : V → K} {c : Assignment Q K}

/-- A minimum-cost assignment `f` admits a potential for the residual costs on the arrows of
positive residual capacity that is tight along a residual walk `P` of positive-capacity arrows
whose cost is at most that of every residual path of positive-capacity arrows with the same ends. -/
private theorem exists_isPotential_eq_add_of_mem_arrows {f : ExcessFlow lo hi b}
    (hf : IsMinCost c f) {s t : V} (P : ArrowWalk (ResidualHom Q) s t)
    (hshort : ∀ P' : ArrowWalk (ResidualHom Q) s t, P'.IsPath →
      (∀ a ∈ P'.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        walkWeight (residualCost c) P ≤ walkWeight (residualCost c) P')
    (hpos : ∀ a ∈ P.arrows, 0 < residualCapacity lo hi f.val a.2.2) :
    ∃ p : V → K, IsPotential (Q := PositiveHom (residualCapacity lo hi f.val))
        (fun _ _ a ↦ residualCost c a.val) p ∧
      ∀ a ∈ P.arrows, p a.2.1 = p a.1 + residualCost c a.2.2 := by
  have hcons := (isMinCost_iff_isConservative c f).1 hf
  obtain ⟨P', rfl⟩ := PositiveHom.exists_mapPath_incl_eq P hpos
  -- The lifted walk is a shortest walk along the arrows of positive residual capacity.
  have hP' : IsShortest (Q := PositiveHom (residualCapacity lo hi f.val))
      (fun _ _ a ↦ residualCost c a.val) P' := isShortest_def.2 fun W ↦ by
    obtain ⟨W', hW', hle⟩ := hcons.exists_isPath_walkWeight_le W
    rw [← PositiveHom.walkWeight_mapPath_incl]
    refine (hshort _ ?_ fun a ha ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl W' ha).trans ?_
    · exact PositiveHom.isPath_mapPath_incl_iff.2 hW'
    · rw [PositiveHom.walkWeight_mapPath_incl]
      exact hle
  obtain ⟨p, hp, hpP⟩ := (isGreatest_isPotential_sub hcons hP').1
  refine ⟨p, hp, fun a ha ↦ ?_⟩
  rw [PositiveHom.arrows_mapPath_incl] at ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
  exact hp.eq_add_of_mem_arrows (eq_add_of_sub_eq' hpP) a' ha'

/-- Augmenting a minimum-cost flow along a residual walk that repeats no arrow preserves
minimum cost for the new excess if the walk costs at most as much as every residual path of
positive-capacity arrows with the same endpoints and the nonnegative augmentation fits each
residual capacity. -/
theorem isMinCost_residualUpdate_walkAssignment_of_nodup [DecidableEq V]
    {f : ExcessFlow lo hi b}
    (hf : IsMinCost c f) {s t : V} (P : ArrowWalk (ResidualHom Q) s t)
    (hP : P.arrows.Nodup)
    (hshort : ∀ P' : ArrowWalk (ResidualHom Q) s t, P'.IsPath →
      (∀ a ∈ P'.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        walkWeight (residualCost c) P ≤ walkWeight (residualCost c) P')
    {ε : K} (hε : 0 ≤ ε) (hεP : ∀ a ∈ P.arrows, ε ≤ residualCapacity lo hi f.val a.2.2) :
    ∃ h : residualUpdate f.val (walkAssignment P ε) ∈ Set.Icc lo hi ∧
        excessAt (residualUpdate f.val (walkAssignment P ε)) =
          fun v => b v + (if v = t then ε else 0) - (if v = s then ε else 0),
      IsMinCost c (⟨residualUpdate f.val (walkAssignment P ε), h⟩ :
        ExcessFlow lo hi fun v => b v + (if v = t then ε else 0) - (if v = s then ε else 0)) := by
  set g := residualUpdate f.val (walkAssignment P ε) with hg
  have hIcc : g ∈ Set.Icc lo hi :=
    residualUpdate_walkAssignment_mem_Icc f.mem_Icc hP hε hεP
  have hex : excessAt g = fun v => b v + (if v = t then ε else 0) - (if v = s then ε else 0) :=
    funext fun v ↦ by rw [hg, excessAt_residualUpdate, excessAt_walkAssignment, f.excessAt_eq,
      add_sub_assoc]
  refine ⟨⟨hIcc, hex⟩, ?_⟩
  -- A potential, tight along `P` when `ε > 0`.
  obtain ⟨p, hp, hpP⟩ : ∃ p : V → K, IsPotential (Q := PositiveHom (residualCapacity lo hi f.val))
      (fun _ _ a ↦ residualCost c a.val) p ∧
        (0 < ε → ∀ a ∈ P.arrows, p a.2.1 = p a.1 + residualCost c a.2.2) := by
    rcases hε.eq_or_lt with rfl | hε₀
    · obtain ⟨p, hp⟩ := (isMinCost_iff_exists_isPotential c f).1 hf
      exact ⟨p, hp, fun h ↦ (lt_irrefl _ h).elim⟩
    · obtain ⟨p, hp, hpP⟩ := exists_isPotential_eq_add_of_mem_arrows hf P hshort
        fun a ha ↦ hε₀.trans_le (hεP a ha)
      exact ⟨p, hp, fun _ ↦ hpP⟩
  -- The augmentation changes only arrows of reduced cost zero.
  have hsame (x y : V) (e : Q x y) (h : reweight c p e ≠ 0) : g e = f.val e := by
    rcases hε.eq_or_lt with rfl | hε₀
    · rw [hg, walkAssignment_zero, residualUpdate_zero]
    rw [hg]
    refine residualUpdate_walkAssignment_apply_of_notMem f.val P ε e ?_ ?_ <;>
      intro ha <;> apply h <;>
      have ht := hpP hε₀ _ ha <;>
      simp only [residualCost_inl, residualCost_inr] at ht <;>
      rw [reweight_apply, ht] <;> abel
  refine isMinCost_of_flowCost_le_dualValue (p := p) (le_of_eq ?_)
  refine (flowCost_eq_dualValue_excessAt (f := g) (hIcc.1.trans hIcc.2) (fun x y e h ↦ ?_)
    fun x y e h ↦ ?_).trans (congrArg (dualValue lo hi c · p) hex)
  · rw [hsame x y e h.ne', hp.eq_lo_of_reweight_pos f.mem_Icc.1 e h]
  · rw [hsame x y e h.ne, hp.eq_hi_of_reweight_neg f.mem_Icc.2 e h]

/-- **Shortest-path augmentation.** Let `f` be a minimum-cost assignment of excess `b` and let `P`
be a residual path from `s` to `t` whose residual cost is at most that of every residual path from
`s` to `t` along arrows of positive residual capacity. Augmenting `f` along `P` by any `ε ≥ 0` at
most the residual capacity of each arrow of `P` gives a feasible assignment whose excess is `b`
raised by `ε` at `t` and lowered by `ε` at `s`, and it has minimum cost for that excess. -/
theorem isMinCost_residualUpdate_walkAssignment [DecidableEq V] {f : ExcessFlow lo hi b}
    (hf : IsMinCost c f) {s t : V} (P : ArrowWalk (ResidualHom Q) s t) (hP : P.IsPath)
    (hshort : ∀ P' : ArrowWalk (ResidualHom Q) s t, P'.IsPath →
      (∀ a ∈ P'.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        walkWeight (residualCost c) P ≤ walkWeight (residualCost c) P')
    {ε : K} (hε : 0 ≤ ε) (hεP : ∀ a ∈ P.arrows, ε ≤ residualCapacity lo hi f.val a.2.2) :
    ∃ h : residualUpdate f.val (walkAssignment P ε) ∈ Set.Icc lo hi ∧
        excessAt (residualUpdate f.val (walkAssignment P ε)) =
          fun v => b v + (if v = t then ε else 0) - (if v = s then ε else 0),
      IsMinCost c (⟨residualUpdate f.val (walkAssignment P ε), h⟩ :
        ExcessFlow lo hi fun v => b v + (if v = t then ε else 0) - (if v = s then ε else 0)) :=
  isMinCost_residualUpdate_walkAssignment_of_nodup hf P hP.nodup_arrows hshort hε hεP

end TauCeti
