/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Directed cycles and strong connectivity

This file characterizes the arrows that lie on directed cycles and uses that characterization to
relate weak and strong connectivity of an explicit arrow family. An arrow lies on a directed cycle
exactly when there is a directed walk back from its target to its source. Consequently, a weakly
connected arrow family is strongly connected exactly when every arrow lies on a directed cycle.

Weak connectivity is expressed through Mathlib's `Quiver.Symmetrify`, so parallel arrows and loops
retain their identities. The results require no finiteness assumptions.

## Main results

* `TauCeti.ArrowWalk.liesOnCycle_iff_nonempty`: an arrow lies on a directed cycle exactly when its
  target can reach its source.
* `TauCeti.nonempty_arrowWalk_iff_reflTransGen_of_forall_liesOnCycle`: when every arrow lies on a
  directed cycle, directed reachability is reachability by zigzags.
* `TauCeti.isStronglyConnected_iff_isWeaklyConnected_and_forall_liesOnCycle`: the directed bridge
  criterion.
* `TauCeti.ArrowWalk.exists_isCycle_two_le_length`: every strongly connected arrow family on at
  least two vertices contains a directed cycle of length at least `2`.

## References

* J. Bang-Jensen, G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer,
  2009, Section 5.3.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} {Q : V → V → Type v}

namespace ArrowWalk

variable {s t : V}

/-- An arrow lies on a directed cycle when some directed cycle traverses that arrow. -/
def LiesOnCycle (e : Q s t) : Prop :=
  ∃ (v : V) (c : ArrowWalk Q v v), c.IsCycle ∧ ⟨s, t, e⟩ ∈ c.arrows

/-- An arrow lies on a directed cycle exactly when some cycle's arrow list contains it. -/
theorem liesOnCycle_def (e : Q s t) :
    LiesOnCycle e ↔ ∃ (v : V) (c : ArrowWalk Q v v), c.IsCycle ∧ ⟨s, t, e⟩ ∈ c.arrows :=
  Iff.rfl

/-- A loop lies on the one-arrow directed cycle. -/
@[simp]
theorem liesOnCycle_loop (e : Q s s) : LiesOnCycle e :=
  ⟨s, (nil s).cons e, isCycle_loop e, by simp⟩

/-- An arrow lies on a directed cycle exactly when a directed walk returns from its target to its
source. -/
theorem liesOnCycle_iff_nonempty (e : Q s t) :
    LiesOnCycle e ↔ Nonempty (ArrowWalk Q t s) := by
  constructor
  · rintro ⟨v, c, -, he⟩
    obtain ⟨p₁, p₂, -⟩ := exists_eq_comp_cons_comp_of_mem_arrows he
    exact ⟨p₂.comp p₁⟩
  · rintro ⟨p⟩
    obtain ⟨q, hq, -⟩ := p.exists_isPath_arrows_subset
    exact ⟨t, q.cons e, hq.isCycle_cons e, by simp⟩

end ArrowWalk

/-- Every arrow of a strongly connected arrow family lies on a directed cycle. -/
theorem _root_.Quiver.IsStronglyConnected.liesOnCycle
    (h : @Quiver.IsStronglyConnected V ⟨Q⟩) {s t : V} (e : Q s t) :
    ArrowWalk.LiesOnCycle e :=
  (ArrowWalk.liesOnCycle_iff_nonempty e).2 (h t s)

/-- If every arrow lies on a directed cycle, every walk in the symmetrification can be replaced by
a directed walk with the same endpoints. -/
theorem nonempty_arrowWalk_of_symmetrify
    (hcycle : ∀ ⦃s t⦄ (e : Q s t), ArrowWalk.LiesOnCycle e) {s t : V}
    (p : Nonempty
      (@Quiver.Path (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨Q⟩) s t)) :
    Nonempty (ArrowWalk Q s t) := by
  obtain ⟨p⟩ := p
  induction p with
  | nil => exact ⟨ArrowWalk.nil _⟩
  | @cons x y _ e ih =>
    obtain ⟨q⟩ := ih
    rcases e with e | e
    · exact ⟨q.cons e⟩
    · obtain ⟨r⟩ := (ArrowWalk.liesOnCycle_iff_nonempty e).1 (hcycle e)
      exact ⟨q.comp r⟩

/-- If every arrow lies on a directed cycle, a directed walk joins `x` to `y` exactly when a
zigzag of arrows, each traversed in either direction, joins them. -/
theorem nonempty_arrowWalk_iff_reflTransGen_of_forall_liesOnCycle
    (hcycle : ∀ ⦃s t⦄ (e : Q s t), ArrowWalk.LiesOnCycle e) {x y : V} :
    Nonempty (ArrowWalk Q x y) ↔
      Relation.ReflTransGen (fun u v ↦ Nonempty (Q u v) ∨ Nonempty (Q v u)) x y := by
  refine ⟨fun h ↦ Relation.ReflTransGen.mono (fun _ _ ↦ Or.inl) _ _
    ((@_root_.Quiver.reachable_iff_reflTransGen V ⟨Q⟩ x y).1 h), fun h ↦ ?_⟩
  -- A zigzag is a path in the symmetrized quiver, whose arrows are arrows of `Q` either way.
  exact nonempty_arrowWalk_of_symmetrify hcycle
    ((@_root_.Quiver.reachable_iff_reflTransGen (Quiver.Symmetrify V)
      (@Quiver.symmetrifyQuiver V ⟨Q⟩) x y).2
      (Relation.ReflTransGen.mono (fun _ _ ↦ nonempty_sum.2) _ _ h))

/-- **Directed bridge criterion.** An arrow family is strongly connected exactly when it is
weakly connected and every arrow lies on a directed cycle. -/
theorem isStronglyConnected_iff_isWeaklyConnected_and_forall_liesOnCycle :
    @Quiver.IsStronglyConnected V ⟨Q⟩ ↔
      @Quiver.IsStronglyConnected (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨Q⟩) ∧
      ∀ ⦃s t⦄ (e : Q s t), ArrowWalk.LiesOnCycle e := by
  constructor
  · intro h
    exact ⟨@Quiver.IsStronglyConnected.isStronglyConnected_symmetrify V ⟨Q⟩ h,
      fun ⦃s t⦄ e ↦ h.liesOnCycle e⟩
  · rintro ⟨hweak, hcycle⟩ s t
    exact nonempty_arrowWalk_of_symmetrify hcycle (hweak s t)

/-- Every strongly connected arrow family on at least two vertices contains a directed cycle of
length at least `2`. -/
theorem ArrowWalk.exists_isCycle_two_le_length [Nontrivial V]
    (hQ : @Quiver.IsStronglyConnected V ⟨Q⟩) :
    ∃ (v : V) (c : ArrowWalk Q v v), c.IsCycle ∧ 2 ≤ c.length := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨q₁⟩ := (@Quiver.isStronglyConnected_iff V ⟨Q⟩).1 hQ u v
  obtain ⟨p₁, hp₁, _⟩ := ArrowWalk.exists_isPath_arrows_subset (Q := Q) q₁
  cases p₁ with
  | nil => exact (huv rfl).elim
  | @cons x _ p₀ e =>
    have hxv : x ≠ v := fun h ↦
      hp₁.target_notMem_vertices_of_cons (h ▸ @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p₀)
    obtain ⟨q₂⟩ := (@Quiver.isStronglyConnected_iff V ⟨Q⟩).1 hQ v x
    obtain ⟨r, hr, _⟩ := ArrowWalk.exists_isPath_arrows_subset (Q := Q) q₂
    have hr_pos : 0 < r.length := by
      cases r with
      | nil => exact (hxv.symm rfl).elim
      | cons _ _ => simp
    exact ⟨v, r.cons e, hr.isCycle_cons e, Nat.succ_le_succ hr_pos⟩

end TauCeti
