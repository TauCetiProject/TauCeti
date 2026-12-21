/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Power
import TauCeti.Combinatorics.Quiver.Path.Cut

/-!
# Rotations of closed paths

A rotation is a single cut followed by an exchange of the two pieces. Comparing cuts
shows transitivity even when the path visits the same vertex repeatedly. A cut into
a power gives the same exponent on a rotated root.
-/

public section

namespace Quiver.Path

variable {V : Type*} [Quiver V] {a b c : V}

/-- Two based loops describe the same oriented cyclic word. -/
def IsRotation (x : Path a a) (y : Path b b) : Prop :=
  ∃ (p : Path a b) (q : Path b a), x = p.comp q ∧ y = q.comp p

namespace IsRotation

variable {x : Path a a} {y : Path b b} {z : Path c c}

/-- A rotation is witnessed by two complementary paths. -/
theorem isRotation_iff : IsRotation x y ↔
    ∃ (p : Path a b) (q : Path b a), x = p.comp q ∧ y = q.comp p := Iff.rfl

@[refl, simp]
theorem refl (x : Path a a) : IsRotation x x :=
  ⟨x, .nil, rfl, (nil_comp x).symm⟩

@[symm]
theorem symm (h : IsRotation x y) : IsRotation y x := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨q, p, rfl, rfl⟩

@[trans]
theorem trans (h : IsRotation x y) (g : IsRotation y z) : IsRotation x z := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  obtain ⟨r, s, e, rfl⟩ := g
  rcases le_total q.length r.length with hr | hr
  · obtain ⟨t, rfl, rfl⟩ := exists_comp_of_comp_eq_comp e hr
    exact ⟨t, s.comp q, comp_assoc .., (comp_assoc ..).symm⟩
  · obtain ⟨t, rfl, rfl⟩ := exists_comp_of_comp_eq_comp e.symm hr
    exact ⟨p.comp r, t, (comp_assoc ..).symm, comp_assoc ..⟩

theorem length_eq (h : IsRotation x y) : x.length = y.length := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  rw [length_comp, length_comp, Nat.add_comm]

theorem reverse [HasReverse V] (h : IsRotation x y) : IsRotation x.reverse y.reverse := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨q.reverse, p.reverse, reverse_comp .., reverse_comp ..⟩

/-- Reversing both loops preserves and reflects rotation. -/
@[simp]
theorem reverse_iff [HasInvolutiveReverse V] :
    IsRotation x.reverse y.reverse ↔ IsRotation x y :=
  ⟨fun h => by simpa only [reverse_reverse] using h.reverse, reverse⟩

/-- If `p.comp q` is a positive power of `r`, then `q.comp p` is the same power of a
rotation `s` of `r` satisfying `r.comp p = p.comp s`. -/
private theorem cut_power {r : Path a a} {p : Path a b} {q : Path b a} {n : ℕ}
    (h : p.comp q = r.loopPow (n + 1)) :
    ∃ s : Path b b, IsRotation r s ∧ q.comp p = s.loopPow (n + 1) ∧ r.comp p = p.comp s := by
  -- Cut inside the first copy or remove that copy and recurse.
  induction n generalizing p with
  | zero =>
    rw [loopPow_one] at h
    subst r
    exact ⟨q.comp p, ⟨p, q, rfl, rfl⟩, (loopPow_one _).symm, comp_assoc ..⟩
  | succ n ih =>
    rw [loopPow_succ_left] at h
    rcases le_total p.length r.length with hp | hp
    · obtain ⟨t, hr, hq⟩ := exists_comp_of_comp_eq_comp h hp
      subst r q
      refine ⟨t.comp p, ⟨p, t, rfl, rfl⟩, ?_, comp_assoc ..⟩
      rw [comp_assoc, loopPow_comp_rotate, ← comp_assoc, ← loopPow_succ_left]
    · obtain ⟨t, rfl, ht⟩ := exists_comp_of_comp_eq_comp h.symm hp
      obtain ⟨s, hs, he, hc⟩ := ih ht.symm
      refine ⟨s, hs, ?_, ?_⟩
      · rw [hc, ← comp_assoc, he, loopPow_succ _ (n + 1)]
      · rw [comp_assoc, hc]

/-- Every rotation of a positive power is the same power of a rotated root. -/
theorem exists_root {n : ℕ} (h : IsRotation (x.loopPow (n + 1)) y) :
    ∃ s : Path b b, IsRotation x s ∧ y = s.loopPow (n + 1) := by
  obtain ⟨p, q, e, rfl⟩ := h
  obtain ⟨s, hs, he, -⟩ := cut_power e.symm
  exact ⟨s, hs, he⟩

end IsRotation

/-- A primitive loop admits no expression as a power of exponent at least two. -/
def IsPrimitiveLoop (x : Path a a) : Prop :=
  ∀ (r : Path a a) (n : ℕ), x ≠ r.loopPow (n + 2)

theorem isPrimitiveLoop_iff {x : Path a a} :
    IsPrimitiveLoop x ↔ ∀ (r : Path a a) (n : ℕ), x ≠ r.loopPow (n + 2) := Iff.rfl

theorem IsPrimitiveLoop.length_ne_zero {x : Path a a} (hx : IsPrimitiveLoop x) :
    x.length ≠ 0 := by
  intro he
  obtain rfl := x.eq_nil_of_length_zero he
  exact hx .nil 0 (nil_loopPow _).symm

/-- The empty path is a power of itself, so it is not primitive. -/
@[simp]
theorem not_isPrimitiveLoop_nil : ¬ IsPrimitiveLoop (Path.nil : Path a a) :=
  fun h => h.length_ne_zero rfl

theorem IsPrimitiveLoop.rotate {x : Path a a} {y : Path b b}
    (hx : IsPrimitiveLoop x) (h : IsRotation x y) : IsPrimitiveLoop y := by
  intro r n he
  subst y
  obtain ⟨s, -, hs⟩ := h.symm.exists_root
  exact hx s n hs

theorem IsPrimitiveLoop.reverse [HasInvolutiveReverse V] {x : Path a a}
    (hx : IsPrimitiveLoop x) : IsPrimitiveLoop x.reverse := by
  intro r n he
  apply hx r.reverse n
  simpa only [reverse_reverse, reverse_loopPow] using congrArg Path.reverse he

/-- Reversal preserves and reflects primitivity. -/
@[simp]
theorem isPrimitiveLoop_reverse_iff [HasInvolutiveReverse V] {x : Path a a} :
    IsPrimitiveLoop x.reverse ↔ IsPrimitiveLoop x :=
  ⟨fun h => by simpa only [reverse_reverse] using h.reverse, IsPrimitiveLoop.reverse⟩

end Quiver.Path
