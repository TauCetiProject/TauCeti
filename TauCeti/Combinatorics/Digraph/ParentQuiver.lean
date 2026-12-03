/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import Mathlib.Combinatorics.Quiver.Arborescence

/-!
# Parent functions and rooted quivers

The quiver `TauCeti.parentQuiver r p` has one arrow from `p v` to `v` for each vertex other
than `r`, and no other arrows. Its arrows point away from the root, reversing the arcs of a
parent-function arborescence. Excluding the arrow at the root removes its otherwise unavoidable
loop when `p r = r`.

For a parent function fixing `r`, `TauCeti.IsArborescence r p` is equivalent to the existence
of a unique path from `r` to every vertex in this quiver. The construction
`TauCeti.IsArborescence.toQuiverArborescence` provides Mathlib's `Quiver.Arborescence` structure
with precisely that root. The proofs use Mathlib's `Quiver.arborescenceMk`, with height given
by the least number of iterations needed to reach the root.
-/

public section

open Function

namespace TauCeti

variable {V : Type*}

/-- The quiver with one arrow `p v ⟶ v` at every vertex `v ≠ r`, and no other arrows.
Its arrows point away from the root, opposite to the arcs of a parent-function arborescence. -/
@[instance_reducible]
def parentQuiver (r : V) (p : V → V) : _root_.Quiver V where
  Hom a b := PLift (b ≠ r ∧ p b = a)

section

variable {r : V} {p : V → V}

/-- The arrows of the parent quiver are the proofs that the target is not the root and its
parent is the source. This identifies the arrow type without unfolding the quiver. -/
theorem parentQuiver_hom (a b : V) :
    @Quiver.Hom V (parentQuiver r p) a b = PLift (b ≠ r ∧ p b = a) := (rfl)

/-- Construct an arrow of the parent quiver from its target and parent conditions. -/
noncomputable def parentQuiver.arrow {a b : V} (hb : b ≠ r) (h : p b = a) :
    @Quiver.Hom V (parentQuiver r p) a b := ⟨hb, h⟩

/-- An arrow of the parent quiver cannot end at the root. -/
theorem _root_.Quiver.Hom.ne_root_of_parentQuiver {a b : V}
    (e : @Quiver.Hom V (parentQuiver r p) a b) : b ≠ r := e.down.1

/-- The parent of an arrow's target in the parent quiver is its source. -/
theorem _root_.Quiver.Hom.parent_eq_of_parentQuiver {a b : V}
    (e : @Quiver.Hom V (parentQuiver r p) a b) : p b = a := e.down.2

/-- There is at most one arrow between any two vertices of the parent quiver. -/
instance parentQuiver.instSubsingletonHom (a b : V) :
    Subsingleton (@Quiver.Hom V (parentQuiver r p) a b) :=
  inferInstanceAs (Subsingleton (PLift (b ≠ r ∧ p b = a)))

/-- An arrow exists exactly when its target is not the root and its parent is the source. -/
@[simp]
theorem parentQuiver_nonempty_hom_iff (a b : V) :
    Nonempty (@Quiver.Hom V (parentQuiver r p) a b) ↔ b ≠ r ∧ p b = a :=
  ⟨fun ⟨e⟩ ↦ ⟨e.ne_root_of_parentQuiver, e.parent_eq_of_parentQuiver⟩,
    fun ⟨hb, h⟩ ↦ ⟨parentQuiver.arrow hb h⟩⟩

/-- Following the parent map backwards along a path recovers its starting vertex. -/
theorem _root_.Quiver.Path.iterate_length_eq_of_parentQuiver {a b : V}
    (q : @_root_.Quiver.Path V (parentQuiver r p) a b) :
    let : _root_.Quiver V := parentQuiver r p
    p^[q.length] b = a := by
  let : _root_.Quiver V := parentQuiver r p
  induction q with
  | nil => rfl
  | cons q e ih =>
    rw [_root_.Quiver.Path.length_cons, iterate_succ_apply, e.down.2, ih]

/-- A vertex is reachable from `r` in the parent quiver exactly when its iterated parents
eventually reach `r`. -/
@[simp]
theorem parentQuiver_reachable_iff (v : V) :
    @_root_.Quiver.Reachable V (parentQuiver r p) r v ↔ ∃ n : ℕ, p^[n] v = r := by
  let : _root_.Quiver V := parentQuiver r p
  constructor
  · rintro ⟨q⟩
    exact ⟨q.length, q.iterate_length_eq_of_parentQuiver⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero =>
      have : v = r := hn
      subst v
      exact ⟨.nil⟩
    | succ n ih =>
      by_cases hv : v = r
      · subst v
        exact ⟨.nil⟩
      · obtain ⟨q⟩ := ih (p v) (by simpa only [iterate_succ_apply] using hn)
        exact ⟨q.cons ⟨hv, rfl⟩⟩

/-- A parent-function arborescence yields Mathlib's rooted quiver arborescence, with root `r`.
The arrows of this quiver are directed away from `r`. -/
@[instance_reducible]
noncomputable def IsArborescence.toQuiverArborescence (h : IsArborescence r p) :
    @_root_.Quiver.Arborescence V (parentQuiver r p) := by
  classical
  let : _root_.Quiver V := parentQuiver r p
  let d (v : V) := Nat.find (h.exists_iterate_eq v)
  refine _root_.Quiver.arborescenceMk r d ?_ ?_ ?_
  · intro a b e
    obtain ⟨hb, rfl⟩ := e.down
    have hpos : 0 < d b := by
      refine Nat.pos_of_ne_zero fun hzero ↦ hb ?_
      simpa only [d, hzero, iterate_zero, id_eq] using Nat.find_spec (h.exists_iterate_eq b)
    refine lt_of_le_of_lt (Nat.find_min' (h.exists_iterate_eq (p b)) ?_)
      (Nat.sub_one_lt_of_lt hpos)
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact Nat.find_spec (h.exists_iterate_eq b)
  · intro a b c e f
    have hab : a = b := e.down.2.symm.trans f.down.2
    subst b
    exact ⟨rfl, heq_of_eq (PLift.ext (Subsingleton.elim e.down f.down))⟩
  · intro b
    by_cases hb : b = r
    · exact Or.inl hb
    · exact Or.inr ⟨p b, ⟨⟨hb, rfl⟩⟩⟩

/-- The quiver arborescence constructed from a parent-function arborescence has the specified
root, rather than an independently chosen vertex. -/
@[simp]
theorem IsArborescence.toQuiverArborescence_root (h : IsArborescence r p) :
    h.toQuiverArborescence.root = r := by
  unfold IsArborescence.toQuiverArborescence
  rfl

/-- For a parent function fixing `r`, reaching the root by iteration is equivalent to having
exactly one path from the root in its outward-pointing quiver. -/
theorem isArborescence_iff_unique_parentQuiver_path (hp : p r = r) :
    IsArborescence r p ↔
      ∀ v : V, Nonempty (Unique (@_root_.Quiver.Path V (parentQuiver r p) r v)) := by
  constructor
  · intro h v
    exact ⟨h.toQuiverArborescence.uniquePath v⟩
  · intro h
    refine isArborescence_def.2 ⟨hp, fun v ↦ ?_⟩
    obtain ⟨hv⟩ := h v
    exact (parentQuiver_reachable_iff v).1 ⟨hv.default⟩

end

end TauCeti
