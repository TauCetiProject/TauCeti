/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.TotalPath

/-!
# Contiguous factors and reduced quiver paths

An endpoint-indexed version of membership in the paths containing a given path.
The last-pair decomposition detects factors introduced by appending an arrow.

A path is reduced if no arrow is immediately followed by its reverse. Reducedness
passes to factors and is preserved by an involutive reversal. To append an arrow
to a reduced path, `isReduced_cons_cons_iff` tests only the last pair.
-/

public section

namespace Quiver.Path

universe u v

section Factor

variable {V : Type u} [Quiver.{v} V] {i j a b c d : V}

/-- A specified contiguous factor, with both its endpoints retained. -/
def IsInfix (p : Path i j) (q : Path a b) : Prop :=
  ∃ (l : Path a i) (r : Path j b), q = (l.comp p).comp r

theorem isInfix_def {p : Path i j} {q : Path a b} :
    IsInfix p q ↔ ∃ (l : Path a i) (r : Path j b), q = (l.comp p).comp r :=
  Iff.rfl

/-- Translate the endpoint-indexed factor test to the total path API. -/
theorem isInfix_iff_mem_pathsContaining {p : Path i j} {q : Path a b} :
    IsInfix p q ↔ (⟨a, b, q⟩ : TauCeti.Quiver.TotalPath V) ∈
      TauCeti.Quiver.TotalPath.pathsContaining {⟨i, j, p⟩} := by
  simp [IsInfix]

/-- A prefix is a factor. -/
theorem isInfix_comp_right (l : Path a b) (t : Path b c) : IsInfix l (l.comp t) :=
  ⟨.nil, t, by rw [Path.nil_comp]⟩

/-- A suffix is a factor. -/
theorem isInfix_comp_left (l : Path a b) (t : Path b c) : IsInfix t (l.comp t) :=
  ⟨l, .nil, rfl⟩

namespace IsInfix

variable {p : Path i j} {q : Path a b} {r : Path c d}

/-- Every path is an infix of itself. -/
@[refl, simp]
theorem refl (p : Path i j) : IsInfix p p := ⟨.nil, .nil, by simp⟩

/-- A factor of a factor is a factor. -/
theorem trans (h : IsInfix p q) (g : IsInfix q r) : IsInfix p r := by
  obtain ⟨l, t, rfl⟩ := h
  obtain ⟨u, v, rfl⟩ := g
  exact ⟨u.comp l, t.comp v, by simp only [Path.comp_assoc]⟩

/-- A factor is at most as long as the original word. -/
theorem length_le (h : IsInfix p q) : p.length ≤ q.length := by
  obtain ⟨l, t, rfl⟩ := h
  rw [Path.length_comp, Path.length_comp]
  omega

/-- Reversal interchanges the left and right contexts. -/
theorem reverse [HasReverse V] (h : IsInfix p q) :
    IsInfix p.reverse q.reverse := by
  obtain ⟨l, t, rfl⟩ := h
  exact ⟨t.reverse, l.reverse, by rw [Path.reverse_comp, Path.reverse_comp, Path.comp_assoc]⟩

end IsInfix

/-- Reversing both paths preserves and reflects the factor relation. -/
@[simp]
theorem isInfix_reverse_iff [HasInvolutiveReverse V] {p : Path i j} {q : Path a b} :
    IsInfix p.reverse q.reverse ↔ IsInfix p q :=
  ⟨fun h => by simpa only [Path.reverse_reverse] using h.reverse, IsInfix.reverse⟩

/-- A path is reduced if no arrow is followed by its reverse. -/
def IsReduced [HasReverse V] (w : Path a b) : Prop :=
  ∀ ⦃i j : V⦄ (e : i ⟶ j), ¬ IsInfix (e.toPath.cons (Quiver.reverse e)) w

theorem isReduced_iff [HasReverse V] {w : Path a b} :
    w.IsReduced ↔ ∀ ⦃i j : V⦄ (e : i ⟶ j), ¬ IsInfix (e.toPath.cons (Quiver.reverse e)) w :=
  Iff.rfl

/-- The path of length zero is reduced. -/
@[simp]
theorem isReduced_nil [HasReverse V] (a : V) : (Path.nil : Path a a).IsReduced := by
  rw [isReduced_iff]
  intro i j e h
  simpa using h.length_le

/-- A single arrow is reduced. -/
@[simp]
theorem isReduced_toPath [HasReverse V] (e : a ⟶ b) : e.toPath.IsReduced := by
  rw [isReduced_iff]
  intro i j f h
  simpa using h.length_le

/-- The one-arrow base case for the last-pair test in constructor form. -/
@[simp]
theorem isReduced_nil_cons [HasReverse V] (e : a ⟶ b) :
    ((Path.nil : Path a a).cons e).IsReduced :=
  isReduced_toPath e

/-- A factor of a reduced path is reduced. -/
theorem IsReduced.«infix» [HasReverse V] {w : Path a b} {p : Path i j}
    (h : w.IsReduced) (hp : IsInfix p w) : p.IsReduced :=
  isReduced_iff.mpr fun _ _ e he => isReduced_iff.mp h e (he.trans hp)

/-- Reversing a reduced path preserves reduction. -/
theorem IsReduced.reverse [HasInvolutiveReverse V] {w : Path a b} (h : w.IsReduced) :
    w.reverse.IsReduced := by
  rw [isReduced_iff] at h ⊢
  intro i j e he
  have hr := he.reverse
  rw [Path.reverse_reverse, Path.reverse, Quiver.reverse_reverse, Path.reverse_toPath] at hr
  exact h e hr

/-- Reversal preserves and reflects reducedness. -/
@[simp]
theorem isReduced_reverse_iff [HasInvolutiveReverse V] {w : Path a b} :
    w.reverse.IsReduced ↔ w.IsReduced :=
  ⟨fun h => by simpa only [Path.reverse_reverse] using h.reverse, IsReduced.reverse⟩

end Factor

section

variable {V : Type u} [Quiver.{v} V] {i j a b c d : V}

/-- A factor involving the new last letter is a suffix. -/
theorem isInfix_cons_iff {q : Path i j} {p : Path a b} {e : b ⟶ c} :
    IsInfix q (p.cons e) ↔ IsInfix q p ∨
      ∃ (h : j = c) (l : Path a i), p.cons e = (l.comp q).cast rfl h := by
  constructor
  · rintro ⟨l, r, hr⟩
    cases r with
    | nil => exact .inr ⟨rfl, l, hr⟩
    | cons r f =>
      rw [Path.comp_cons] at hr
      cases hr
      exact .inl ⟨l, r, rfl⟩
  · rintro (h | ⟨rfl, l, hl⟩)
    · exact h.trans (isInfix_comp_right p e.toPath)
    · exact ⟨l, .nil, hl⟩

/-- A factor of a word ending in two letters lies in the prefix, lies in the final
letter, or contains the entire final pair. -/
theorem IsInfix.lastPair {q : Path i j} {p : Path a b} {e : b ⟶ c} {f : c ⟶ d}
    (h : IsInfix q ((p.cons e).cons f)) :
    IsInfix q (p.cons e) ∨ IsInfix q f.toPath ∨ IsInfix (e.toPath.cons f) q := by
  rcases isInfix_cons_iff.mp h with h | ⟨rfl, l, hl⟩
  · exact .inl h
  right
  cases q with
  | nil => exact .inl ⟨f.toPath, .nil, rfl⟩
  | cons q g =>
    rw [Path.cast_rfl_rfl, Path.comp_cons] at hl
    cases q with
    | nil =>
      rw [Path.comp_nil] at hl
      cases hl
      exact .inl (.refl _)
    | cons q g =>
      rw [Path.comp_cons] at hl
      cases hl
      exact .inr ⟨q, .nil, rfl⟩

end

section

variable {V : Type u} [Quiver.{v} V] {i j a b : V}

/-- A factor of full length is the original word, including its endpoints. -/
theorem IsInfix.eq_totalPath_of_length_eq {p : Path i j} {q : Path a b}
    (h : IsInfix p q) (hl : p.length = q.length) :
    (⟨i, j, p⟩ : TauCeti.Quiver.TotalPath V) = ⟨a, b, q⟩ := by
  obtain ⟨l, r, rfl⟩ := h
  rw [Path.length_comp, Path.length_comp] at hl
  cases l with
  | nil =>
    cases r with
    | nil => simp
    | cons => rw [Path.length_cons] at hl; omega
  | cons => rw [Path.length_cons] at hl; omega

end

section

variable {V : Type u} [Quiver.{v} V] {i j a b : V}

/-- A final pair which is not a cancellation cannot be a factor of a cancellation. -/
theorem not_isInfix_toPath_cons_reverse [HasReverse V] {c : V}
    {e : a ⟶ b} {f : b ⟶ c}
    (hne : (⟨c, f⟩ : Σ t : V, b ⟶ t) ≠ ⟨a, Quiver.reverse e⟩) (g : i ⟶ j) :
    ¬ IsInfix (e.toPath.cons f) (g.toPath.cons (Quiver.reverse g)) := by
  intro h
  have he := h.eq_totalPath_of_length_eq rfl
  obtain ⟨h₁, h₂⟩ := (TauCeti.Quiver.TotalPath.mk_toPath_cons_eq_mk_toPath_cons_iff ..).mp he
  cases h₁
  exact hne (Sigma.mk.inj h₂).2.eq

/-- Appending an arrow preserves reducedness exactly when it does not cancel
the previous arrow. The equality test includes the endpoints. -/
@[simp]
theorem isReduced_cons_cons_iff [HasReverse V] {c d : V} {p : Path a b} {e : b ⟶ c}
    {f : c ⟶ d} : ((p.cons e).cons f).IsReduced ↔ (p.cons e).IsReduced ∧
      (⟨d, f⟩ : Σ t : V, c ⟶ t) ≠ ⟨b, Quiver.reverse e⟩ := by
  constructor
  · intro h
    refine ⟨h.infix (isInfix_comp_right (p.cons e) f.toPath), ?_⟩
    intro he
    cases he
    exact isReduced_iff.mp h e (isInfix_comp_left p _)
  rintro ⟨hp, hne⟩
  rw [isReduced_iff]
  intro i j g hg
  rcases hg.lastPair with h | h | h
  · exact isReduced_iff.mp hp g h
  · exact isReduced_iff.mp (isReduced_toPath f) g h
  · exact not_isInfix_toPath_cons_reverse hne g h

end

end Quiver.Path
