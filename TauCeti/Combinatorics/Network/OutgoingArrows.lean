/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk

/-!
# Ordered departures of a directed walk

The outgoing-arrow list at a vertex records the arrows leaving that vertex in traversal order.
The arrows retain both endpoints and their identities, so parallel arrows remain distinct.
These local lists determine a walk with given endpoints uniquely, even when arrows repeat.
They provide the local orders used in the last-exit description of Eulerian circuits.
-/

public section

namespace TauCeti.ArrowWalk

variable {V : Type*} {Q : V → V → Type*} [DecidableEq V] {s t x y : V}

/-- The arrows leaving `x` along `c`, in traversal order, with their endpoints and identities. -/
def outgoingArrows (c : ArrowWalk Q s t) (x : V) : List (Σ u v, Q u v) :=
  c.arrows.filter fun a ↦ decide (a.1 = x)

/-- Outgoing arrows are obtained by filtering the arrow list by source. -/
theorem outgoingArrows_def (c : ArrowWalk Q s t) (x : V) :
    c.outgoingArrows x = c.arrows.filter fun a ↦ decide (a.1 = x) :=
  (rfl)

/-- A walk of length zero has no outgoing arrows at any vertex. -/
@[simp]
theorem outgoingArrows_nil (s x : V) : (nil s : ArrowWalk Q s s).outgoingArrows x = [] := by
  simp [outgoingArrows_def]

/-- Appending an arrow adds it to the departures from its source. -/
@[simp]
theorem outgoingArrows_cons (c : ArrowWalk Q s t) (e : Q t y) (x : V) :
    (c.cons e).outgoingArrows x =
      c.outgoingArrows x ++ if t = x then [⟨t, y, e⟩] else [] := by
  by_cases h : t = x <;> simp [outgoingArrows_def, h]

/-- Composition concatenates the outgoing-arrow lists at each vertex. -/
@[simp]
theorem outgoingArrows_comp (c : ArrowWalk Q s t) (d : ArrowWalk Q t y) (x : V) :
    (c.comp d).outgoingArrows x = c.outgoingArrows x ++ d.outgoingArrows x := by
  simp [outgoingArrows_def]

/-- Membership in a departure list records traversal and the prescribed source. -/
@[simp]
theorem mem_outgoingArrows (c : ArrowWalk Q s t) (a : Σ u v, Q u v) (x : V) :
    a ∈ c.outgoingArrows x ↔ a ∈ c.arrows ∧ a.1 = x := by
  simp [outgoingArrows_def]

/-- The outgoing-arrow list at a vertex has no repetitions when the walk is a trail. -/
theorem nodup_outgoingArrows {c : ArrowWalk Q s t} (hc : c.arrows.Nodup) (x : V) :
    (c.outgoingArrows x).Nodup :=
  hc.filter _

/-- Filtering the departures from the initial vertex preserves the first traversed arrow. -/
@[simp]
theorem head?_outgoingArrows_start (c : ArrowWalk Q s t) :
    (c.outgoingArrows s).head? = c.arrows.head? := by
  by_cases hc : c.length = 0
  · have hst := @_root_.Quiver.Path.eq_of_length_zero V ⟨Q⟩ _ _ c hc
    subst t
    have hnil := @_root_.Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ _ c hc
    simp [hnil]
  · obtain ⟨u, e, d, hd, _⟩ :=
      (@_root_.Quiver.Path.length_ne_zero_iff_eq_comp V ⟨Q⟩ _ _ c).mp hc
    simp [hd, Quiver.Hom.toPath]

/-- A walk with given endpoints is determined by the ordered arrows leaving each
vertex. No finiteness or absence of repeated arrows is required. -/
theorem eq_of_outgoingArrows_eq (c d : ArrowWalk Q s t)
    (h : ∀ x, c.outgoingArrows x = d.outgoingArrows x) : c = d := by
  let : Quiver V := ⟨Q⟩
  induction hlength : c.length using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    by_cases hc : c.length = 0
    · have hst := @_root_.Quiver.Path.eq_of_length_zero V ⟨Q⟩ _ _ c hc
      subst t
      have hc' := @_root_.Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ _ c hc
      subst c
      have hd : d.arrows = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have := h a.1
        have hm : a ∈ d.outgoingArrows a.1 := by simp [ha]
        simp [← this] at hm
      exact (@_root_.Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ _ d
        (arrows_eq_nil_iff.mp hd)).symm
    · obtain ⟨u, e, c', hc', hlen⟩ :=
        (@_root_.Quiver.Path.length_ne_zero_iff_eq_comp V ⟨Q⟩ _ _ c).mp hc
      have hstep : c.length = length (Q := Q) c' + 1 := hlen
      have hlt : length (Q := Q) c' < n := by omega
      have hd : d.length ≠ 0 := by
        intro hd
        have hdt := @_root_.Quiver.Path.eq_of_length_zero V ⟨Q⟩ _ _ d hd
        subst t
        have hd' := @_root_.Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ _ d hd
        have := h s
        simp [hc', hd', Quiver.Hom.toPath] at this
      obtain ⟨v, f, d', hd', _⟩ :=
        (@_root_.Quiver.Path.length_ne_zero_iff_eq_comp V ⟨Q⟩ _ _ d).mp hd
      have hef : (⟨s, u, e⟩ : Σ x y, Q x y) = ⟨s, v, f⟩ := by
        have hh := congrArg List.head? (h s)
        simpa [hc', hd', Quiver.Hom.toPath] using hh
      have hef' := eq_of_heq (Sigma.mk.inj_iff.mp hef).2
      obtain ⟨rfl, hef'⟩ := Sigma.mk.inj_iff.mp hef'
      obtain rfl := eq_of_heq hef'
      have htail (x : V) : outgoingArrows (Q := Q) c' x = outgoingArrows (Q := Q) d' x := by
        have hh := h x
        by_cases hx : s = x <;> simpa [hc', hd', Quiver.Hom.toPath, hx] using hh
      have heq := ih c'.length hlt c' d' htail rfl
      rw [hc', hd', heq]

end TauCeti.ArrowWalk
