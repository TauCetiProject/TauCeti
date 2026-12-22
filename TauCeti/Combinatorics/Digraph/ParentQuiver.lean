/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import Mathlib.Combinatorics.Quiver.Arborescence
import TauCeti.Dynamics.ForwardOrbit

/-!
# Parent functions and rooted quivers

The quiver `TauCeti.parentQuiver r p` has one arrow from `p v` to `v` for each vertex other
than `r`, and no other arrows. Its arrows point away from the root, reversing the arcs of a
parent-function arborescence. Excluding the arrow at the root removes its otherwise unavoidable
loop when `p r = r`.

For a parent function fixing `r`, `TauCeti.IsArborescence r p` is equivalent to the existence
of a unique path from `r` to every vertex in this quiver. The construction
`TauCeti.parentQuiver.arborescence` provides Mathlib's `Quiver.Arborescence` structure
with precisely that root, assuming only that every vertex eventually reaches it. The proofs use
Mathlib's `Quiver.arborescenceMk`, with a height obtained from the least number of iterations
needed to reach the root.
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
    rw [_root_.Quiver.Path.length_cons, iterate_succ_apply, e.parent_eq_of_parentQuiver, ih]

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
        exact ⟨q.cons (parentQuiver.arrow hv rfl)⟩

/-- If every vertex eventually reaches `r` under `p`, the parent quiver is a rooted
arborescence with root `r`. The root need not be fixed by `p`. -/
@[instance_reducible]
noncomputable def parentQuiver.arborescence (h : ∀ v : V, ∃ n : ℕ, p^[n] v = r) :
    @_root_.Quiver.Arborescence V (parentQuiver r p) := by
  classical
  let : _root_.Quiver V := parentQuiver r p
  let d := (Function.exists_height_of_forall_exists_iterate_eq h).choose
  have hd := (Function.exists_height_of_forall_exists_iterate_eq h).choose_spec
  refine _root_.Quiver.arborescenceMk r d ?_ ?_ ?_
  · intro a b e
    rw [← e.parent_eq_of_parentQuiver]
    exact hd b e.ne_root_of_parentQuiver
  · intro a b c e f
    have hab : a = b := e.parent_eq_of_parentQuiver.symm.trans f.parent_eq_of_parentQuiver
    subst b
    exact ⟨rfl, heq_of_eq (Subsingleton.elim e f)⟩
  · intro b
    by_cases hb : b = r
    · exact Or.inl hb
    · exact Or.inr ⟨p b, ⟨parentQuiver.arrow hb rfl⟩⟩

/-- The parent quiver arborescence has the specified root, rather than an independently
chosen vertex. -/
@[simp]
theorem parentQuiver.arborescence_root (h : ∀ v : V, ∃ n : ℕ, p^[n] v = r) :
    (parentQuiver.arborescence h).root = r := by
  unfold parentQuiver.arborescence
  rfl

/-- Every vertex eventually reaches `r` under `p` exactly when the parent quiver has a unique
path from `r` to every vertex. This does not require `p` to fix `r`. -/
theorem forall_exists_iterate_eq_iff_unique_parentQuiver_path :
    (∀ v : V, ∃ n : ℕ, p^[n] v = r) ↔
      ∀ v : V, Nonempty (Unique (@_root_.Quiver.Path V (parentQuiver r p) r v)) := by
  constructor
  · intro h v
    simpa only [parentQuiver.arborescence_root] using
      (⟨(parentQuiver.arborescence h).uniquePath v⟩ :
        Nonempty (Unique (@_root_.Quiver.Path V (parentQuiver r p)
          (parentQuiver.arborescence h).root v)))
  · intro h v
    obtain ⟨hv⟩ := h v
    exact (parentQuiver_reachable_iff v).1 ⟨hv.default⟩

/-- For a parent function fixing `r`, reaching the root by iteration is equivalent to having
exactly one path from the root in its outward-pointing quiver. -/
theorem isArborescence_iff_unique_parentQuiver_path (hp : p r = r) :
    IsArborescence r p ↔
      ∀ v : V, Nonempty (Unique (@_root_.Quiver.Path V (parentQuiver r p) r v)) := by
  rw [isArborescence_def, and_iff_right hp,
    forall_exists_iterate_eq_iff_unique_parentQuiver_path]

end

end TauCeti
