/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.PureNash
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Convex.KakutaniFixedPoint
import Mathlib.Topology.Order.Compact

/-!
# Existence of pure Nash equilibria in continuous games

**The Debreu–Glicksberg–Fan theorem** (`TauCeti.exists_isPureNashEquilibrium`): a game with
finitely many players, in which player `i` chooses a strategy in a nonempty compact subset
`S i` of a real normed space `E i`, the payoff `u i` of each player is continuous on the set of
strategy profiles `Set.univ.pi S`, and each payoff is quasiconcave in the player's own strategy
at every profile, has a pure Nash equilibrium (`TauCeti.IsPureNashEquilibrium`).

Payoffs take values in any linearly ordered space with closed order relation, such as `ℝ`.
The strategy sets are not assumed convex: a set carrying a quasiconcave function is convex
(`QuasiconcaveOn.convex`). Neither are they assumed finite-dimensional, since Kakutani's
fixed-point theorem `TauCeti.kakutani_fixedPoint` holds in every real normed space.

Quasiconcavity, compactness and continuity cannot be dropped. In matching pennies with strategy
sets `{0, 1}` there is no pure equilibrium, and quasiconcavity fails since `{0, 1}` is not convex.
One player with `S = [0, 1)` and payoff `s ↦ s` has no best reply, so compactness is needed; one
player with `S = [0, 1]` and payoff `s ↦ s` for `s < 1` and `1 ↦ 0` has none either, so
continuity is needed.

## Main results

* `TauCeti.exists_isPureNashEquilibrium`: the Debreu–Glicksberg–Fan theorem.

## Implementation notes

The proof applies Kakutani's theorem to the best-reply correspondence on the compact convex set
of profiles, sending a profile `s` to the profiles each of whose strategies `t i` maximizes
`t' ↦ u i (Function.update s i t')` on `S i`. Its values are nonempty because a continuous
function on a nonempty compact set attains its maximum, and convex because they are
intersections of superlevel sets of quasiconcave functions. Its graph over the profiles is
closed because each defining inequality compares two functions continuous on the closed set of
pairs of profiles. A fixed point of the correspondence is a profile that is a best reply to
itself, which is a pure Nash equilibrium.

## References

* G. Debreu, *A social equilibrium existence theorem*, Proc. Natl. Acad. Sci. USA 38 (1952),
  886–893.
* I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with
  application to Nash equilibrium points*, Proc. Amer. Math. Soc. 3 (1952), 170–174.
* K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*,
  Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
* Asu Ozdaglar, *6.254 Game Theory with Engineering Applications*, MIT OpenCourseWare, Spring
  2010, Lecture 5, slides 20–24, and Lecture 6, §4.
-/

public section

open Function Set

namespace TauCeti

variable {ι R : Type*} [DecidableEq ι] {E : ι → Type*} {S : ∀ i, Set (E i)}
  {u : ι → (∀ i, E i) → R}

section BestReplies

variable [LinearOrder R]

/-- The best replies to the profile `s`: the profiles `t` each of whose strategies `t i`
maximizes the payoff `u i` of player `i` over the deviations from `s` within `S i`. -/
private def bestReplies (S : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → R) (s : ∀ i, E i) :
    Set (∀ i, E i) :=
  univ.pi fun i ↦ {t ∈ S i | ∀ t' ∈ S i, u i (update s i t') ≤ u i (update s i t)}

/-- A profile that is a best reply to itself is a pure Nash equilibrium. -/
private theorem isPureNashEquilibrium_of_mem_bestReplies {s : ∀ i, E i}
    (hs : s ∈ bestReplies S u s) : IsPureNashEquilibrium S u s := by
  refine isPureNashEquilibrium_iff.2 ⟨fun i ↦ (hs i (mem_univ i)).1, fun i t ht ↦ ?_⟩
  simpa using (hs i (mem_univ i)).2 t ht

/-- Best replies to a profile exist when the strategy sets are nonempty and compact and the
payoffs are continuous on the profiles. -/
private theorem bestReplies_nonempty [∀ i, TopologicalSpace (E i)] [TopologicalSpace R]
    [ClosedIciTopology R] (hS : ∀ i, IsCompact (S i)) (hne : ∀ i, (S i).Nonempty)
    (hu : ∀ i, ContinuousOn (u i) (univ.pi S)) {s : ∀ i, E i} (hs : s ∈ univ.pi S) :
    (bestReplies S u s).Nonempty := by
  have hmax (i : ι) : ∃ t ∈ S i, IsMaxOn (fun t' ↦ u i (update s i t')) (S i) t :=
    (hS i).exists_isMaxOn (hne i) <|
      (hu i).comp (continuous_const.update i continuous_id).continuousOn fun t ht ↦
        (update_mem_pi_iff_of_mem hs).2 fun _ ↦ ht
  choose t ht htmax using hmax
  exact ⟨t, fun i _ ↦ ⟨ht i, fun t' ht' ↦ htmax i ht'⟩⟩

/-- The best replies to a profile form a convex set when each payoff is quasiconcave in the
player's own strategy. -/
private theorem convex_bestReplies [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {s : ∀ i, E i} (hq : ∀ i, QuasiconcaveOn ℝ (S i) fun t ↦ u i (update s i t)) :
    Convex ℝ (bestReplies S u s) := by
  refine convex_pi fun i _ x hx y hy a b ha hb hab ↦
    ⟨(hq i).convex hx.1 hy.1 ha hb hab, fun t' ht' ↦ ?_⟩
  -- A best reply lies in the superlevel set at the payoff of each deviation `t'`.
  exact (hq i _ ⟨hx.1, hx.2 t' ht'⟩ ⟨hy.1, hy.2 t' ht'⟩ ha hb hab).2

/-- The best-reply correspondence has a closed graph over the profiles when the strategy sets
are closed and the payoffs are continuous on the profiles. -/
private theorem isClosed_graph_bestReplies [∀ i, TopologicalSpace (E i)] [TopologicalSpace R]
    [OrderClosedTopology R] (hS : ∀ i, IsClosed (S i))
    (hu : ∀ i, ContinuousOn (u i) (univ.pi S)) :
    IsClosed {p : (∀ i, E i) × (∀ i, E i) | p.1 ∈ univ.pi S ∧ p.2 ∈ bestReplies S u p.1} := by
  have hP : IsClosed (univ.pi S ×ˢ univ.pi S) :=
    (isClosed_set_pi fun i _ ↦ hS i).prod (isClosed_set_pi fun i _ ↦ hS i)
  -- Each defining inequality compares two payoffs, each continuous on the pairs of profiles.
  have hcont (i : ι) {g : (∀ i, E i) × (∀ i, E i) → E i} (hg : Continuous g)
      (hgS : ∀ p ∈ univ.pi S ×ˢ univ.pi S, g p ∈ S i) :
      ContinuousOn (fun p : (∀ i, E i) × (∀ i, E i) ↦ u i (update p.1 i (g p)))
        (univ.pi S ×ˢ univ.pi S) :=
    (hu i).comp (continuous_fst.update i hg).continuousOn fun p hp ↦
      (update_mem_pi_iff_of_mem hp.1).2 fun _ ↦ hgS p hp
  have hsnd (i : ι) : ∀ p ∈ univ.pi S ×ˢ univ.pi S, p.2 i ∈ S i := fun p hp ↦ hp.2 i (mem_univ i)
  convert hP.inter <| isClosed_iInter fun i ↦ isClosed_biInter fun t' ht' ↦
    hP.isClosed_le (hcont i continuous_const fun _ _ ↦ ht')
      (hcont i ((continuous_apply i).comp continuous_snd) (hsnd i)) using 1
  ext ⟨x, y⟩
  simp only [bestReplies, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter, mem_univ_pi]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hx, fun i ↦ (hy i).1⟩, fun i t' ht' ↦ ⟨⟨hx, fun i ↦ (hy i).1⟩, (hy i).2 t' ht'⟩⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨hx, fun i ↦ ⟨hy i, fun t' ht' ↦ (h i t' ht').2⟩⟩

end BestReplies

/-- **The Debreu–Glicksberg–Fan theorem.** Consider a game with finitely many players in which
player `i` chooses a strategy in a nonempty compact subset `S i` of a real normed space `E i`,
the payoff `u i` of player `i` is continuous on the set of strategy profiles, and at every
profile `s` the payoff `t ↦ u i (Function.update s i t)` of a unilateral deviation is
quasiconcave on `S i`. Then the game has a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium [Finite ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [LinearOrder R] [TopologicalSpace R] [OrderClosedTopology R]
    (hS : ∀ i, IsCompact (S i)) (hne : ∀ i, (S i).Nonempty)
    (hu : ∀ i, ContinuousOn (u i) (univ.pi S))
    (hq : ∀ i, ∀ s ∈ univ.pi S, QuasiconcaveOn ℝ (S i) fun t ↦ u i (update s i t)) :
    ∃ s, IsPureNashEquilibrium S u s := by
  have := Fintype.ofFinite ι
  obtain ⟨s₀, hs₀⟩ := univ_pi_nonempty_iff.2 hne
  obtain ⟨s, -, hss⟩ := kakutani_fixedPoint (K := univ.pi S) (φ := bestReplies S u)
    (isCompact_univ_pi hS) (convex_pi fun i _ ↦ (hq i s₀ hs₀).convex) ⟨s₀, hs₀⟩
    (fun s hs ↦ bestReplies_nonempty hS hne hu hs)
    (fun _ _ t ht i hi ↦ (ht i hi).1) (fun s hs ↦ convex_bestReplies fun i ↦ hq i s hs)
    (isClosed_graph_bestReplies (fun i ↦ (hS i).isClosed) hu)
  exact ⟨s, isPureNashEquilibrium_of_mem_bestReplies hss⟩

end TauCeti
