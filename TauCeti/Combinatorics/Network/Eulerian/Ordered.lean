/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.LastExit
public import TauCeti.Combinatorics.Network.Eulerian.Criterion
import Mathlib.Data.Nat.Find

/-!
# Reconstruction from ordered outgoing arrows

An outgoing-arrow list records the departures from a vertex in chronological order, retaining
arrow identities even for loops and parallel arrows. These lists determine a walk with given
endpoints uniquely.

In a finite balanced arrow family, prescribe an ordering of all arrows leaving each vertex.
If the last arrows at the nonroot vertices form an arborescence toward the root, following the
orders from the root traverses every arrow exactly once and returns to the root. Thus these
local orders reconstruct a unique Eulerian circuit. This is the inverse construction used in
the last-exit bijection for the BEST theorem.

The reconstruction follows R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft
of 1 February 2013, proof of Theorem 10.2, pp. 191–192.
-/

public section

namespace TauCeti.ArrowWalk

variable {V : Type*} {Q : V → V → Type*} [DecidableEq V] {s t x y : V}

private theorem exists_maximal_ordered_trail [Finite (Σ u v, Q u v)]
    (orders : V → List (Σ u v, Q u v))
    (hn : ∀ x, (orders x).Nodup)
    (hm : ∀ x a, a ∈ orders x ↔ a.1 = x) (s : V) :
    ∃ (t : V) (c : ArrowWalk Q s t), c.arrows.Nodup ∧
      (∀ x, c.outgoingArrows x <+: orders x) ∧ c.outgoingArrows t = orders t := by
  classical
  let := Fintype.ofFinite (Σ u v, Q u v)
  let P (n : ℕ) := ∃ (t : V) (c : ArrowWalk Q s t), c.arrows.Nodup ∧
    (∀ x, c.outgoingArrows x <+: orders x) ∧ c.length = n
  have hz : P 0 := ⟨s, nil s, by simp, by simp, rfl⟩
  obtain ⟨t, c, hc, hpre, hlen⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (Fintype.card (Σ u v, Q u v))) hz
  have hmax {t : V} (d : ArrowWalk Q s t) (hd : d.arrows.Nodup)
      (hp : ∀ x, d.outgoingArrows x <+: orders x) : d.length ≤ c.length := by
    rw [hlen]
    exact Nat.le_findGreatest (by simpa using hd.length_le_card) ⟨t, d, hd, hp, rfl⟩
  refine ⟨t, c, hc, hpre, ?_⟩
  obtain ⟨rest, hrest⟩ := hpre t
  cases rest with
  | nil => simpa using hrest
  | cons a rest =>
    have hat : a.1 = t := (hm t a).mp (by rw [← hrest]; simp)
    rcases a with ⟨u, v, e⟩
    dsimp only at hat
    subst u
    have hnot : (⟨t, v, e⟩ : Σ u v, Q u v) ∉ c.arrows := by
      intro ha
      have hnd := hn t
      rw [← hrest, List.nodup_append] at hnd
      exact hnd.2.2 ⟨t, v, e⟩ (by simp [ha]) ⟨t, v, e⟩ (by simp) rfl
    have hp (x : V) : (c.cons e).outgoingArrows x <+: orders x := by
      by_cases hx : t = x
      · subst x
        rw [outgoingArrows_cons, ite_eq_left rfl, ← hrest]
        exact ⟨rest, by simp⟩
      · simpa [hx] using hpre x
    have hle := hmax (c.cons e) (by simpa using List.Nodup.concat hnot hc) hp
    simp at hle

variable [Fintype V] [∀ u v, Fintype (Q u v)]

private theorem outgoingArrows_eq_of_parent_exhausted
    (orders : V → List (Σ u v, Q u v)) (hn : ∀ x, (orders x).Nodup)
    (hm : ∀ x a, a ∈ orders x ↔ a.1 = x)
    {c : ArrowWalk Q s s} (hc : c.arrows.Nodup)
    (hpre : ∀ x, c.outgoingArrows x <+: orders x) {x y : V}
    (hbal : inDegree Q y = outDegree Q y) (hy : c.outgoingArrows y = orders y)
    (e : Q x y) (he : (orders x).getLast? = some ⟨x, y, e⟩) :
    c.outgoingArrows x = orders x := by
  have hei : (⟨x, y, e⟩ : Σ u v, Q u v) ∈ c.arrows := by
    apply c.mem_arrows_of_forall_out_mem hbal hc
    intro z f
    exact ((mem_outgoingArrows c ⟨y, z, f⟩ y).mp
      (hy ▸ (hm y ⟨y, z, f⟩).mpr rfl)).1
  have helast := List.getLast_of_mem_getLast? he
  have hne : orders x ≠ [] := by intro h; simp [h] at he
  apply List.Nodup.eq_of_getLast_mem_of_prefix (hpre x) (hne := hne) _ (hn x)
  rw [helast]
  exact (mem_outgoingArrows c ⟨x, y, e⟩ x).mpr ⟨hei, rfl⟩

/-- In a finite balanced arrow family, order every outgoing arrow exactly once at each vertex.
If the final arrows at the nonroot vertices form an arborescence toward `s`, there is a unique
Eulerian circuit from `s` realizing all the prescribed orders. The order at `s` is unrestricted,
so its first arrow may be prescribed independently of the last exits. -/
theorem existsUnique_isEulerianCircuit_outgoingArrows_eq
    (orders : V → List (Σ u v, Q u v))
    (hn : ∀ x, (orders x).Nodup)
    (hm : ∀ x a, a ∈ orders x ↔ a.1 = x)
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    {s : V} {p : V → V} (hp : TauCeti.IsArborescence s p)
    (hlast : ∀ x, x ≠ s → ∃ e : Q x (p x),
      (orders x).getLast? = some ⟨x, p x, e⟩) :
    ∃! c : ArrowWalk Q s s, c.IsEulerianCircuit ∧ ∀ x, c.outgoingArrows x = orders x := by
  classical
  obtain ⟨t, c, hc, hpre, ht⟩ := exists_maximal_ordered_trail orders hn hm s
  have hst := c.eq_endpoints_of_nodup_arrows_of_forall_out_mem (hbal t) hc
    (fun y e ↦ ((mem_outgoingArrows c ⟨t, y, e⟩ t).mp
      (ht ▸ (hm t ⟨t, y, e⟩).mpr rfl)).1)
  subst t
  have hexhaust (x : V) : c.outgoingArrows x = orders x := by
    obtain ⟨k, hk⟩ := hp.exists_iterate_eq x
    induction k generalizing x with
    | zero => simpa using hk ▸ ht
    | succ k ih =>
      by_cases hx : x = s
      · exact hx ▸ ht
      obtain ⟨e, he⟩ := hlast x hx
      have hparent := ih (p x) (by simpa only [Function.iterate_succ_apply] using hk)
      exact outgoingArrows_eq_of_parent_exhausted orders hn hm hc hpre (hbal _) hparent e he
  refine ⟨c, ⟨(isEulerianCircuit_def c).mpr ⟨hc, ?_⟩, hexhaust⟩, ?_⟩
  · intro a
    exact ((mem_outgoingArrows c a a.1).mp
      (hexhaust a.1 ▸ (hm a.1 a).mpr rfl)).1
  · intro d hd
    exact eq_of_outgoingArrows_eq d c fun x ↦ (hd.2 x).trans (hexhaust x).symm

end TauCeti.ArrowWalk
