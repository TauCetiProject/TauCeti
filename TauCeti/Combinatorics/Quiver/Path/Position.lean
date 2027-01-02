/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Quiver.Path.Factor
public import TauCeti.Combinatorics.Quiver.Path.Power
public import TauCeti.Data.Nat.ModEq
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Positions of a quiver path

A position is a cut of a path into a prefix and a suffix. This keeps both paths
available for testing incident letters and distinguishes repeated visits to a vertex.
The prefix length enumerates the positions starting from zero. A segment records
the path between two specified cuts in traversal order.
-/

public section

namespace Quiver.Path

open _root_.Quiver

universe u v

section

variable {V : Type u} [Quiver.{v} V] {a b : V}

/-- A position on a quiver path, including its initial and final cuts. -/
structure Position (w : Path a b) where
  /-- The vertex visited at this position. -/
  vertex : V
  /-- The part traversed before this visit. -/
  left : Path a vertex
  /-- The part still to be traversed. -/
  right : Path vertex b
  /-- The two parts recover the entire word. -/
  eq_comp : left.comp right = w

namespace Position

variable {w : Path a b}

/-- Prefix and suffix lengths add to the length of the word. -/
theorem left_length_add_right_length (x : Position w) : x.left.length + x.right.length = w.length :=
  (Path.length_comp x.left x.right).symm.trans (congrArg Path.length x.eq_comp)

private theorem vertex_eq_get (x : Position w) (h : x.left.length < w.vertices.length) :
    x.vertex = w.vertices.get ⟨x.left.length, h⟩ := by
  obtain ⟨v, l, r, rfl⟩ := x
  exact (Path.vertices_comp_get_length_eq l r).symm

/-- A position is uniquely specified by the length of its prefix. -/
@[ext]
theorem ext_length {x y : Position w} (h : x.left.length = y.left.length) : x = y := by
  have hx : x.left.length < w.vertices.length := by
    rw [Path.vertices_length, ← x.left_length_add_right_length]
    omega
  have hv : x.vertex = y.vertex := by
    rw [x.vertex_eq_get hx, y.vertex_eq_get (h ▸ hx)]
    congr 1
    exact Fin.ext h
  obtain ⟨i, l, r, e⟩ := x
  obtain ⟨j, l', r', e'⟩ := y
  dsimp only at hv
  subst j
  obtain ⟨rfl, rfl⟩ := (Path.comp_inj' h).mp (e.trans e'.symm)
  rfl

/-- Number the cuts of the word in traversal order. -/
noncomputable def indexEquiv (w : Path a b) : Position w ≃ Fin (w.length + 1) :=
  Equiv.ofBijective
    (fun x : Position w => ⟨x.left.length, by have := x.left_length_add_right_length; omega⟩) <| by
    constructor
    · exact fun _ _ h => ext_length (congrArg Fin.val h)
    · intro i
      obtain ⟨v, l, r, e, hl⟩ := w.exists_eq_comp_of_le_length (Nat.le_of_lt_succ i.isLt)
      exact ⟨⟨v, l, r, e.symm⟩, Fin.ext hl⟩

@[simp]
theorem indexEquiv_val (x : Position w) : (indexEquiv w x).val = x.left.length := (rfl)

/-- The prefix length of the position with a prescribed index. -/
@[simp]
theorem indexEquiv_symm_left_length (r : Fin (w.length + 1)) :
    ((indexEquiv w).symm r).left.length = r.val := by
  rw [← indexEquiv_val, Equiv.apply_symm_apply]

instance : Finite (Position w) := Finite.of_equiv _ (indexEquiv w).symm

/-- A path has one more position than the number of arrows. -/
@[simp]
theorem card (w : Path a b) : Nat.card (Position w) = w.length + 1 :=
  (Nat.card_congr (indexEquiv w)).trans (Nat.card_fin _)

section

variable [HasReverse V]

/-- Reverse traversal exchanges the two parts of a cut and reverses each part. -/
def reverse (x : Position w) : Position w.reverse where
  vertex := x.vertex
  left := x.right.reverse
  right := x.left.reverse
  eq_comp := by rw [← Path.reverse_comp, x.eq_comp]

@[simp]
theorem reverse_vertex (x : Position w) : x.reverse.vertex = x.vertex := (rfl)

@[simp]
theorem reverse_left_length (x : Position w) : x.reverse.left.length = x.right.length :=
  Path.length_reverse x.right

@[simp]
theorem reverse_right_length (x : Position w) : x.reverse.right.length = x.left.length :=
  Path.length_reverse x.left

/-- Reversal on a cut, with its vertex and both paths specified. -/
theorem reverse_eq (x : Position w) :
    x.reverse = ⟨x.vertex, x.right.reverse, x.left.reverse, by
      rw [← Path.reverse_comp, x.eq_comp]⟩ :=
  (rfl)

end

variable [HasInvolutiveReverse V]

/-- Reversal bijects the positions of a word with those of its formal inverse. -/
def reverseEquiv (w : Path a b) : Position w ≃ Position w.reverse where
  toFun := reverse
  invFun x := ⟨x.vertex, x.right.reverse, x.left.reverse, by
    rw [← Path.reverse_comp, x.eq_comp, Path.reverse_reverse]⟩
  left_inv x := by
    apply ext_length
    simp only [Path.length_reverse, reverse_right_length]
  right_inv x := by
    apply ext_length
    simp only [reverse_left_length, Path.length_reverse]

@[simp]
theorem reverseEquiv_apply (x : Position w) : reverseEquiv w x = x.reverse := (rfl)

/-- The inverse equivalence reverses and interchanges the two paths at the cut. -/
theorem reverseEquiv_symm_apply (x : Position w.reverse) :
    (reverseEquiv w).symm x = ⟨x.vertex, x.right.reverse, x.left.reverse, by
      rw [← Path.reverse_comp, x.eq_comp, Path.reverse_reverse]⟩ := (rfl)

@[simp]
theorem reverseEquiv_symm_vertex (x : Position w.reverse) :
    ((reverseEquiv w).symm x).vertex = x.vertex := (rfl)

@[simp]
theorem reverseEquiv_symm_left_length (x : Position w.reverse) :
    ((reverseEquiv w).symm x).left.length = x.right.length :=
  Path.length_reverse x.right

@[simp]
theorem reverseEquiv_symm_right_length (x : Position w.reverse) :
    ((reverseEquiv w).symm x).right.length = x.left.length :=
  Path.length_reverse x.left

end Position

end

namespace Position

section

variable {V : Type u} [Quiver.{v} V] {a b c d f : V}
variable {w : Path a b} {x y z : Position w}

/-- A segment between two positions on a path, in traversal order. -/
def Segment (p : Path c d) (x y : Position w) : Prop :=
  ∃ (l : Path a c) (r : Path d b) (h : (l.comp p).comp r = w),
    x = ⟨c, l, p.comp r, by rw [← Path.comp_assoc, h]⟩ ∧ y = ⟨d, l.comp p, r, h⟩

variable {p : Path c d} {q : Path d f}

theorem segment_iff : Segment p x y ↔
    ∃ (l : Path a c) (r : Path d b) (h : (l.comp p).comp r = w),
      x = ⟨c, l, p.comp r, by rw [← Path.comp_assoc, h]⟩ ∧ y = ⟨d, l.comp p, r, h⟩ :=
  Iff.rfl

namespace Segment

theorem source (h : Segment p x y) : x.vertex = c := by
  obtain ⟨_, _, _, rfl, _⟩ := h
  rfl

theorem target (h : Segment p x y) : y.vertex = d := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem left_length_eq (h : Segment p x y) : y.left.length = x.left.length + p.length := by
  obtain ⟨l, _, _, rfl, rfl⟩ := h
  exact Path.length_comp l p

theorem isInfix (h : Segment p x y) : p.IsInfix w := by
  obtain ⟨l, r, e, -, -⟩ := h
  rw [Path.isInfix_def]
  exact ⟨l, r, e.symm⟩

theorem comp (h : Segment p x y) (g : Segment q y z) : Segment (p.comp q) x z := by
  obtain ⟨l, r, h₁, rfl, rfl⟩ := h
  obtain ⟨l', r', h₂, he, rfl⟩ := g
  obtain ⟨rfl, rfl⟩ : l.comp p = l' ∧ r = q.comp r' := by simpa using he
  refine ⟨l, r', by rw [← Path.comp_assoc, h₂], ?_, ?_⟩
  · apply ext_length
    rfl
  · apply ext_length
    simp only [Path.comp_assoc]

theorem reverse [HasReverse V] (h : Segment p x y) : Segment p.reverse y.reverse x.reverse := by
  obtain ⟨l, r, he, rfl, rfl⟩ := h
  refine ⟨r.reverse, l.reverse, ?_, ?_, ?_⟩
  · rw [Path.comp_assoc, ← Path.reverse_comp, ← Path.reverse_comp, he]
  · apply ext_length
    simp only [reverse_left_length, Path.length_reverse]
  · apply ext_length
    simp only [reverse_left_length, Path.length_reverse, Path.length_comp, Nat.add_comm]

theorem of_reverse [HasInvolutiveReverse V] (h : Segment p.reverse y.reverse x.reverse) :
    Segment p x y := by
  obtain ⟨l, r, he, hy, hx⟩ := h
  refine ⟨r.reverse, l.reverse, ?_, ?_, ?_⟩
  · have h' := congrArg Path.reverse he
    rw [Path.reverse_comp, Path.reverse_comp, Path.reverse_reverse, Path.reverse_reverse] at h'
    rw [Path.comp_assoc, h']
  · apply ext_length
    have := congrArg (fun t => t.right.length) hx
    simpa only [reverse_right_length, Path.length_reverse] using this
  · apply ext_length
    have := congrArg (fun t => t.right.length) hy
    simpa only [reverse_right_length, Path.length_reverse, Path.length_comp, Nat.add_comm]
      using this

end Segment

/-- Split a segment at the cut between two consecutive subpaths. -/
theorem segment_comp_iff : Segment (p.comp q) x z ↔ ∃ y, Segment p x y ∧ Segment q y z := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h, g⟩ ↦ h.comp g⟩
  obtain ⟨l, r, he, rfl, rfl⟩ := h
  have hw : (l.comp p).comp (q.comp r) = w := by
    rw [← Path.comp_assoc, Path.comp_assoc l p q, he]
  refine ⟨⟨d, l.comp p, q.comp r, hw⟩, ⟨l, q.comp r, hw, ext_length rfl, rfl⟩,
    l.comp p, r, by rw [Path.comp_assoc, hw], rfl, ?_⟩
  apply ext_length
  simp only [Path.comp_assoc]

@[simp]
theorem segment_nil_iff : Segment (Path.nil : Path c c) x y ↔ x = y ∧ x.vertex = c := by
  constructor
  · intro h
    exact ⟨ext_length (by simpa using h.left_length_eq.symm), h.source⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨x.left, x.right, x.eq_comp, ext_length rfl, ext_length rfl⟩

@[simp]
theorem segment_reverse_iff [HasInvolutiveReverse V] :
    Segment p.reverse y.reverse x.reverse ↔ Segment p x y :=
  ⟨Segment.of_reverse, Segment.reverse⟩

end

section Loop

variable {V : Type u} [Quiver.{v} V] {a c d : V} {p : Path a a}

/-- Translate a position into the copy of a loop with `m` copies before and `n` after it. -/
def extend (m n : ℕ) (x : Position p) : Position (p.loopPow (m + 1 + n)) where
  vertex := x.vertex
  left := (p.loopPow m).comp x.left
  right := x.right.comp (p.loopPow n)
  eq_comp := loopPow_comp_of_comp_eq x.eq_comp m n

@[simp]
theorem extend_vertex (m n : ℕ) (x : Position p) : (extend m n x).vertex = x.vertex := (rfl)

@[simp]
theorem extend_left_length (m n : ℕ) (x : Position p) :
    (extend m n x).left.length = m * p.length + x.left.length := by
  simp [extend]

/-- An interior position in a power of a loop comes from a given position of the loop
whenever their prefix lengths agree modulo the period. -/
theorem exists_extend_of_modEq {n : ℕ} (z : Position (p.loopPow n)) (x : Position p)
    (h₀ : 0 < z.left.length) (h₁ : z.left.length < (p.loopPow n).length)
    (hmod : x.left.length ≡ z.left.length [MOD p.length]) :
    ∃ m r, ∃ h : n = m + 1 + r, h ▸ z = Position.extend m r x := by
  have hx := x.left_length_add_right_length
  have h₁' : z.left.length < n * p.length := by
    simpa [Path.length_loopPow, Nat.mul_comm] using h₁
  obtain ⟨m, hm, hz⟩ := hmod.exists_eq_mul_add_of_lt_mul (by omega) h₁'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n by omega)
  exact ⟨m, r, rfl, Position.ext_length (hz.trans (Position.extend_left_length m r x).symm)⟩

/-- Translating both endpoints preserves the segment between them. -/
theorem Segment.extend {q : Path c d} {x y : Position p} (h : Segment q x y) (m n : ℕ) :
    Segment q (x.extend m n) (y.extend m n) := by
  obtain ⟨l, r, he, rfl, rfl⟩ := segment_iff.mp h
  apply segment_iff.mpr
  refine ⟨(p.loopPow m).comp l, r.comp (p.loopPow n), ?_, ?_, ?_⟩
  · rw [Path.comp_assoc (p.loopPow m) l q]
    exact loopPow_comp_of_comp_eq he m n
  · apply ext_length
    rfl
  · apply ext_length
    simp [Path.length_comp]

end Loop

end Position

end Quiver.Path
