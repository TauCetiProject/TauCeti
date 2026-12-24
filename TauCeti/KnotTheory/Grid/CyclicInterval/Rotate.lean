/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.ZMod.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.KnotTheory.Grid.CyclicInterval.Subdivision

/-!
# Cyclic rotation, reversal, and positions for cyclic intervals

This file records how the clockwise cyclic intervals `TauCeti.Grid.cIoo` and `TauCeti.Grid.cIco`
on `Fin n` behave under orientation reversal (`Fin.rev`) and cyclic rotation (`finRotate n` and
its powers), including shifted-arc crossing counts, adjacent-endpoint / singleton-arc lemmas, and
the clockwise position `TauCeti.Grid.cyclicPosition` measured from a basepoint.

## Main definitions

* `TauCeti.Grid.cyclicPosition`: the position of a point on the cycle read clockwise from the
  successor of a basepoint.

## Main results

* `TauCeti.Grid.cIoo_image_rev`: reversing a clockwise open arc by `Fin.rev` gives the clockwise
  open arc with reversed, exchanged endpoints.
* `TauCeti.Grid.mem_cIoo_finRotate_finRotate`, `TauCeti.Grid.mem_cIco_finRotate_finRotate`: the
  cyclic permutation `finRotate n` preserves the open and half-open arcs, as do its powers
  (`TauCeti.Grid.mem_cIoo_finRotate_pow_finRotate_pow`,
  `TauCeti.Grid.mem_cIco_finRotate_pow_finRotate_pow`).
* `TauCeti.Grid.mem_cIoo_finRotate_rev`, `TauCeti.Grid.rev_mem_cIco_finRotate_rev`: the half-turn
  `x ↦ finRotate n x.rev` of the grid points reverses the open arcs of points, and acts on the
  half-open arcs of squares as `Fin.rev`.
* `TauCeti.Grid.mem_cIco_finRotate_iff_mem_insert_cIoo`: the half-open arc between cyclic
  successors is the open arc with its terminal endpoint restored.
* `TauCeti.Grid.ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate`: moving from `p` to `q` enters
  the arc from `finRotate n α` to `finRotate n β` when passing `α` and leaves it when passing
  `β`.
* `TauCeti.Grid.ite_mem_cIco_finRotate_eq`: the arc from `finRotate n α` to `finRotate n β` is
  the complement of `α` and of the open arc from `β` to `α`.
* `TauCeti.Grid.ite_mem_cIco_finRotate_sub_ite_mem_cIco`,
  `TauCeti.Grid.ite_mem_cIco_finRotate_add_ite_mem_cIco`: a step from `s` to its cyclic successor
  enters a half-open arc at its initial endpoint and leaves it at its terminal endpoint, and the
  two indicators of the step add up to twice that of the open arc plus those of the endpoints.
* `TauCeti.Grid.ite_mem_cIco_finRotate_sub_one_add_two_mul_eq`: the crossing count for a shifted
  arc after cutting a half-open arc at an interior point.
* `TauCeti.Grid.finRotate_ne_self`: on a cycle of length at least two, the cyclic successor has
  no fixed point.
* `TauCeti.Grid.cIoo_finRotate_eq_empty`, `TauCeti.Grid.cIco_eq_singleton_iff`: the arcs from a
  point to its cyclic successor are empty and a single point, and these are the only one-point
  half-open arcs; `TauCeti.Grid.cIoo_castSucc_succ` is the case of `r.castSucc` and `r.succ`.
* `TauCeti.Grid.ne_finRotate_of_mem_cIoo`: an open arc containing a point does not end at the
  cyclic successor of its initial endpoint.
* `TauCeti.Grid.notMem_cIco_finRotate_left`: a point is never in the half-open arc starting at
  its own cyclic successor.
* `TauCeti.Grid.cIco_eq_insert_cIco_finRotate`, `TauCeti.Grid.cIco_finRotate_self`: moving the
  initial endpoint of a half-open arc to its cyclic successor removes that endpoint, and the arc
  from the successor of a point around to the point misses only the point.
* `TauCeti.Grid.card_cIco_finRotate_add_one`, `TauCeti.Grid.card_cIco_finRotate_self_add_one`: the
  numbers of squares of these arcs.
* `TauCeti.Grid.natCast_add_card_cIco`: modulo `n`, the number of squares of the half-open arc from
  `a` to `b` is the difference `b - a`.
* `TauCeti.Grid.self_mem_cIco_finRotate`: a point always lies in a nondegenerate half-open arc
  ending at its own cyclic successor.
* `TauCeti.Grid.notMem_cIco_of_mem_cIoo_finRotate`: a point and its cyclic successor both miss
  the half-open arc ending strictly before the successor.
* `TauCeti.Grid.cyclicPosition_lt_of_notMem_cIco`: two distinct points whose half-open arc
  avoids the basepoint come in increasing order of cyclic position.
-/

public section

namespace TauCeti

namespace Grid

variable {n : ℕ}

/-- A clockwise open cyclic interval reversed by `Fin.rev` is the clockwise open cyclic interval
with the two endpoints reversed and exchanged.

Coordinate reversal reverses the cyclic order, so it turns the clockwise arc from `a` to `b` into
the clockwise arc from `bᵒ` to `aᵒ`. -/
theorem cIoo_image_rev (a b : Fin n) : (cIoo a b).image Fin.rev = cIoo b.rev a.rev := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cIoo] at hx ⊢
    obtain ⟨hne, hc⟩ := hx
    refine ⟨fun h => hne (Fin.rev_injective h).symm, ?_⟩
    have ha := a.isLt; have hb := b.isLt; have hx' := x.isLt
    simp only [Fin.val_rev]
    split_ifs at hc ⊢ <;> omega
  · intro hy
    refine ⟨Fin.rev y, ?_, Fin.rev_rev y⟩
    rw [mem_cIoo] at hy ⊢
    obtain ⟨hne, hc⟩ := hy
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    have ha := a.isLt; have hb := b.isLt; have hy' := y.isLt
    simp only [Fin.val_rev] at hc ⊢
    split_ifs at hc ⊢ <;> omega

/-- Membership in a clockwise open arc with both endpoints and the queried point reversed by
`Fin.rev`. Since coordinate reversal reverses the cyclic order, the reversed point lies in the
reversed arc exactly when the original point lies in the opposite arc. -/
theorem mem_cIoo_rev_rev (a b x : Fin n) :
    x.rev ∈ cIoo a.rev b.rev ↔ x ∈ cIoo b a := by
  rw [← cIoo_image_rev b a, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← Fin.rev_injective hyx]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The cyclic permutation `finRotate n` preserves and reflects membership in open cyclic
intervals. -/
theorem mem_cIoo_finRotate_finRotate (a b x : Fin n) :
    finRotate n x ∈ cIoo (finRotate n a) (finRotate n b) ↔ x ∈ cIoo a b := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    rw [mem_cIoo, mem_cIoo, (finRotate _).injective.ne_iff]
    simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
    have := a.isLt; have := b.isLt; have := x.isLt
    split_ifs <;> omega

/-- The cyclic permutation `finRotate n` preserves and reflects membership in half-open cyclic
intervals. -/
theorem mem_cIco_finRotate_finRotate (a b x : Fin n) :
    finRotate n x ∈ cIco (finRotate n a) (finRotate n b) ↔ x ∈ cIco a b := by
  by_cases hab : a = b
  · subst b
    simp
  · rw [cIco_of_ne ((finRotate n).injective.ne hab), cIco_of_ne hab,
      Finset.mem_insert, Finset.mem_insert, (finRotate n).injective.eq_iff,
      mem_cIoo_finRotate_finRotate]

/-- The half-turn `x ↦ finRotate n x.rev` of the cycle, which is negation modulo `n`, reverses
the cyclic order: it carries the clockwise open arc from `a` to `b` onto the clockwise open arc
between the images of `b` and `a`. -/
theorem mem_cIoo_finRotate_rev (a b x : Fin n) :
    finRotate n x.rev ∈ cIoo (finRotate n b.rev) (finRotate n a.rev) ↔ x ∈ cIoo a b := by
  rw [mem_cIoo_finRotate_finRotate, mem_cIoo_rev_rev]

/-- On squares named by their lower-left grid points, the half-turn `x ↦ finRotate n x.rev` of
the grid points acts as `Fin.rev`: it carries the clockwise half-open arc of squares from `a` to
`b` onto the one between the images of `b` and `a` under the half-turn of the grid points. -/
theorem rev_mem_cIco_finRotate_rev (a b x : Fin n) :
    x.rev ∈ cIco (finRotate n b.rev) (finRotate n a.rev) ↔ x ∈ cIco a b := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    have := a.isLt; have := b.isLt; have := x.isLt
    simp only [mem_cIco, ne_eq, coe_finRotate, Fin.ext_iff, Fin.val_last, Fin.val_rev,
      Nat.succ_eq_add_one]
    split_ifs <;>
      (try simp only [not_false_eq_true, not_true_eq_false, true_and, false_and, false_iff]) <;>
      omega

/-- Powers of the cyclic permutation `finRotate n` preserve and reflect membership in open cyclic
intervals. -/
theorem mem_cIoo_finRotate_pow_finRotate_pow (k : ℕ) (a b x : Fin n) :
    (finRotate n ^ k) x ∈ cIoo ((finRotate n ^ k) a) ((finRotate n ^ k) b) ↔ x ∈ cIoo a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      mem_cIoo_finRotate_finRotate, ih]

/-- Powers of the cyclic permutation `finRotate n` preserve and reflect membership in half-open
cyclic intervals. -/
theorem mem_cIco_finRotate_pow_finRotate_pow (k : ℕ) (a b x : Fin n) :
    (finRotate n ^ k) x ∈ cIco ((finRotate n ^ k) a) ((finRotate n ^ k) b) ↔ x ∈ cIco a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      mem_cIco_finRotate_finRotate, ih]

/-- Replacing a point by its cyclic successor preserves membership in a half-open cyclic interval
when the successor is not an endpoint. -/
theorem mem_cIco_finRotate_iff_of_ne {a b c : Fin n}
    (ha : a ≠ finRotate n c) (hb : b ≠ finRotate n c) :
    finRotate n c ∈ cIco a b ↔ c ∈ cIco a b := by
  cases n with
  | zero => exact c.elim0
  | succ n =>
    rw [mem_cIco, mem_cIco]
    have ha' := a.isLt
    have hb' := b.isLt
    have haVal : a.val ≠ (finRotate (n + 1) c).val := fun h => ha (Fin.ext h)
    have hbVal : b.val ≠ (finRotate (n + 1) c).val := fun h => hb (Fin.ext h)
    by_cases hlast : c = Fin.last n
    · have hrot : (finRotate (n + 1) c).val = 0 := by simp [hlast]
      have hlastVal : c.val = n := by simp [hlast]
      rw [hrot] at haVal hbVal ⊢
      split_ifs <;> omega
    · have hrot : (finRotate (n + 1) c).val = c.val + 1 :=
        coe_finRotate_of_ne_last hlast
      rw [hrot] at haVal hbVal ⊢
      split_ifs <;> omega

/-- The value of the cyclic successor, split into the wrapping and the non-wrapping case. -/
theorem val_finRotate_cases {m : ℕ} (i : Fin (m + 1)) :
    (i.val = m ∧ (finRotate (m + 1) i).val = 0) ∨
      (i.val < m ∧ (finRotate (m + 1) i).val = i.val + 1) := by
  rw [coe_finRotate]
  have := i.isLt
  split_ifs with h
  · exact Or.inl ⟨by simpa [Fin.ext_iff] using h, rfl⟩
  · exact Or.inr ⟨by rw [Fin.ext_iff, Fin.val_last] at h; omega, rfl⟩

/-- Between distinct endpoints, the half-open cyclic interval between the cyclic successors of `a`
and `b` is the open interval from `a` to `b` with its terminal endpoint `b` restored. On a grid,
with `a` and `b` naming rows of squares, these are the lines `a + 1, …, b`. -/
theorem mem_cIco_finRotate_iff_mem_insert_cIoo {a b x : Fin n} (h : a ≠ b) :
    x ∈ cIco (finRotate n a) (finRotate n b) ↔ x ∈ insert b (cIoo a b) := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have ha := val_finRotate_cases a
    have hb := val_finRotate_cases b
    have := x.isLt
    simp only [Finset.mem_insert, mem_cIco, mem_cIoo, ne_eq, Fin.ext_iff] at h ⊢
    split_ifs <;> omega

/-- **Crossing count for a shifted arc.** Going from `p` to `q` enters
the half-open arc from `finRotate n α` to `finRotate n β` once if the arc from `p` to `q` passes
`α`, and leaves it once if it passes `β`. On a grid, with `α` and `β` naming rows of squares and
`p`, `q` horizontal grid lines, the shifted arc is the band of lines `α + 1, …, β` strictly above
the centre of square row `α` and below the centre of square row `β`. -/
theorem ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate {p q α β : Fin n} :
    ((if q ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0 : ℤ) -
        if p ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0) =
      (if α ∈ cIco p q then 1 else 0 : ℤ) - if β ∈ cIco p q then 1 else 0 := by
  cases n with
  | zero => exact p.elim0
  | succ m =>
    have hα := val_finRotate_cases α
    have hβ := val_finRotate_cases β
    simp only [mem_cIco, ne_eq, Fin.ext_iff, ite_prop_iff_or]
    have := p.isLt
    have := q.isLt
    split_ifs <;> omega

/-- For distinct `α` and `β`, a point `s` lies on the half-open arc from `finRotate n α` to
`finRotate n β` unless it is `α` or lies strictly between `β` and `α`. On a grid, with `α` and `β`
naming rows of squares, the band of lines `α + 1, …, β` is the complement of the lines
`β + 1, …, α`. -/
theorem ite_mem_cIco_finRotate_eq {s α β : Fin n} (hαβ : α ≠ β) :
    (if s ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0 : ℤ) =
      1 - (if α = s then 1 else 0) - if s ∈ cIoo β α then 1 else 0 := by
  have hband := mem_cIco_finRotate_iff_mem_insert_cIoo (x := s) hαβ
  have hαα : α ∉ cIoo β α := right_notMem_cIoo β α
  have hα : α ∉ insert β (cIoo α β) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hαβ, left_notMem_cIoo α β⟩
  by_cases hsα : α = s
  · subst hsα
    simp only [mt hband.mp hα, hαα, ite_true, ite_false]
    omega
  by_cases hs : s ∈ cIoo β α
  · have hs' : s ∉ insert β (cIoo α β) := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact left_notMem_cIoo _ _ hs
      · exact Finset.disjoint_left.mp (disjoint_cIoo_swap α β) h hs
    simp only [mt hband.mp hs', hsα, hs, ite_true, ite_false]
    omega
  · have hs' : s ∈ insert β (cIoo α β) := by
      rcases (not_mem_cIoo_iff hαβ.symm).mp hs with h | h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · exact absurd h.symm hsα
      · exact Finset.mem_insert_of_mem h
    simp only [hband.mpr hs', hsα, hs, ite_true, ite_false]
    omega

/-- **Stepping across a half-open arc.** For distinct endpoints, moving from `s` to its cyclic
successor enters the half-open arc from `a` to `b` exactly when the successor is `a`, and leaves
it exactly when the successor is `b`; for `a = b` the arc is empty and both sides vanish. On a
grid, with `a` and `b` naming rows of squares and `s` a row of squares, the step is the
horizontal grid line between the rows `s` and `finRotate n s`. -/
theorem ite_mem_cIco_finRotate_sub_ite_mem_cIco (a b s : Fin n) :
    ((if finRotate n s ∈ cIco a b then 1 else 0 : ℤ) - if s ∈ cIco a b then 1 else 0) =
      (if finRotate n s = a then 1 else 0 : ℤ) - if finRotate n s = b then 1 else 0 := by
  cases n with
  | zero => exact s.elim0
  | succ m =>
    have hs := val_finRotate_cases s
    have := a.isLt
    have := b.isLt
    simp only [mem_cIco, ne_eq, Fin.ext_iff, ite_prop_iff_or]
    split_ifs <;> omega

/-- **The two sides of a step across a half-open arc.** For distinct endpoints, a row of squares
`s` and its cyclic successor both lie on the half-open arc from `a` to `b` when the successor lies
on the open arc, exactly one of them does when the successor is an endpoint, and neither does
otherwise. On a grid this counts the squares of a band of rows meeting a horizontal grid line. -/
theorem ite_mem_cIco_finRotate_add_ite_mem_cIco {a b : Fin n} (hab : a ≠ b) (s : Fin n) :
    ((if finRotate n s ∈ cIco a b then 1 else 0 : ℤ) + if s ∈ cIco a b then 1 else 0) =
      2 * (if finRotate n s ∈ cIoo a b then 1 else 0 : ℤ) + (if finRotate n s = a then 1 else 0) +
        if finRotate n s = b then 1 else 0 := by
  cases n with
  | zero => exact s.elim0
  | succ m =>
    have hs := val_finRotate_cases s
    have := a.isLt
    have := b.isLt
    simp only [mem_cIco, mem_cIoo, ne_eq, Fin.ext_iff, ite_prop_iff_or] at hab ⊢
    split_ifs <;> omega

/-- **Cutting a half-open arc at an interior point.** Let `s` lie on the half-open arc from `B`
to `T` and let `α ≠ β`. The crossing count of `T` for the arc from `finRotate n α` to
`finRotate n β`, corrected by the positions of `α` and `β` relative to the cut at `s`, vanishes
unless `s` lies strictly between `β` and `α`. On a grid this is the bookkeeping of a pentagon at
the replaced grid line: its terminal side runs from row `B` up to row `T` through the turn row
`s`, and `α`, `β` are the square rows of two markings next to the line. The total also vanishes
when `α` and `β` lie in the two bigons below and above the turn of a column commutation. -/
theorem ite_mem_cIco_finRotate_sub_one_add_two_mul_eq {B T s α β : Fin n} (hs : s ∈ cIco B T)
    (hαβ : α ≠ β) :
    (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else -1 : ℤ) - 1 +
      2 * ((if β ∈ cIco B T then 1 else 0) - (if α ∈ cIoo s T then 1 else 0) -
        (if β ∈ cIco B s then 1 else 0)) =
      -2 * if s ∈ cIoo β α then 1 else 0 := by
  have hsT : s ≠ T := fun h => right_notMem_cIco B T (h ▸ hs)
  have hcross :=
    ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate (p := s) (q := T) (α := α) (β := β)
  have hline := ite_mem_cIco_finRotate_eq (s := s) hαβ
  have hα₁ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add (left_mem_cIco hsT) α)
  have hβ₁ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add (left_mem_cIco hsT) β)
  have hβ₂ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add hs β)
  simp only [cIco_self, Finset.notMem_empty, ite_false, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, zero_add] at hα₁ hβ₁ hβ₂
  have hT : (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else -1 : ℤ) =
      2 * (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0) - 1 := by
    split_ifs <;> omega
  rw [hT]
  omega

/-- On a cycle of length at least two, no point is fixed by the cyclic successor `finRotate n`. -/
theorem finRotate_ne_self (hn : 1 < n) (a : Fin n) : finRotate n a ≠ a := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rw [Ne, Fin.ext_iff, coe_finRotate]
    have := a.isLt
    split_ifs with h <;> simp only [Fin.ext_iff, Fin.val_last] at h <;> omega

/-- The open cyclic interval from a point to its cyclic successor is empty. -/
theorem cIoo_finRotate_eq_empty (a : Fin n) : cIoo a (finRotate n a) = ∅ := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    ext x
    simp only [mem_cIoo, ne_eq, Finset.notMem_empty, iff_false, not_and]
    intro _
    have := a.isLt; have := x.isLt
    rw [coe_finRotate]
    split_ifs with h₁ h₂ <;> simp only [Fin.ext_iff, Fin.val_last] at h₁ <;> omega

/-- An open cyclic interval containing a point does not end at the cyclic successor of its
initial endpoint. -/
theorem ne_finRotate_of_mem_cIoo {a b x : Fin n} (h : x ∈ cIoo a b) : b ≠ finRotate n a := by
  rintro rfl
  rw [cIoo_finRotate_eq_empty] at h
  exact Finset.notMem_empty x h

/-- The open cyclic interval between consecutive rows `r.castSucc` and `r.succ` of a grid with one
more row is empty. -/
theorem cIoo_castSucc_succ (r : Fin n) : cIoo r.castSucc r.succ = ∅ := by
  rw [← Fin.finRotate_castSucc, cIoo_finRotate_eq_empty]

/-- Moving from a point `x` to its cyclic successor does not cross the endpoints of an open
cyclic interval that starts away from `x` and ends away from its successor. -/
theorem finRotate_mem_cIoo_iff {a b x : Fin n} (ha : a ≠ x) (hb : b ≠ finRotate n x) :
    finRotate n x ∈ cIoo a b ↔ x ∈ cIoo a b := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have hx := val_finRotate_cases x
    simp only [mem_cIoo, ne_eq, Fin.ext_iff] at ha hb ⊢
    have := a.isLt; have := b.isLt
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hb ⊢ <;> split_ifs <;> omega

/-- The open cyclic interval from the cyclic successor of `a` back to `a` contains every point
except these two. -/
theorem mem_cIoo_finRotate_left_iff {a x : Fin n} :
    x ∈ cIoo (finRotate n a) a ↔ x ≠ a ∧ x ≠ finRotate n a := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have ha := val_finRotate_cases a
    have := a.isLt; have := x.isLt
    simp only [mem_cIoo, ne_eq, Fin.ext_iff]
    rcases ha with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> split_ifs <;> omega

/-- A half-open cyclic interval is a single point exactly when that point is its initial endpoint
and its terminal endpoint is the distinct cyclic successor of that point. -/
theorem cIco_eq_singleton_iff {a b c : Fin n} :
    cIco a b = {c} ↔ a = c ∧ b = finRotate n c ∧ a ≠ b := by
  constructor
  · intro h
    have hab : a ≠ b := by
      rintro rfl
      simp at h
      exact (Finset.singleton_nonempty c).ne_empty h.symm
    have hac : a = c := Finset.mem_singleton.mp (h ▸ left_mem_cIco hab)
    subst c
    refine ⟨rfl, ?_, hab⟩
    have hcard := congrArg Finset.card h
    simp only [card_cIco, Finset.card_singleton, hab, ↓reduceIte] at hcard
    cases n with
    | zero => exact a.elim0
    | succ n =>
      have := a.isLt; have := b.isLt
      rw [Fin.ext_iff, coe_finRotate]
      by_cases hlast : a = Fin.last n
      · simp only [hlast, ↓reduceIte] at hcard ⊢
        simp only [Fin.val_last] at hcard ⊢
        split_ifs at hcard <;> omega
      · simp only [hlast, ↓reduceIte]
        rw [Fin.ext_iff, Fin.val_last] at hlast
        split_ifs at hcard <;> omega
  · rintro ⟨rfl, rfl, hab⟩
    rw [cIco_of_ne hab, cIoo_finRotate_eq_empty]
    rfl

/-- A point is never in the half-open cyclic interval starting at its own successor.
Going clockwise from `c + 1`, the point `c` is the last point reached — only after a full
cycle. The half-open arc `cIco (c + 1) r` stops before `r`, hence before completing the
cycle, so it never reaches `c`.
Stated with `c + 1` rather than `finRotate n c` so the left-hand side is already
in simp normal form (`finRotate_apply` would otherwise rewrite it). The `NeZero n`
instance needed for `c + 1` is supplied locally from `c` itself (as in `finRotate_apply`),
so no typeclass hypothesis is required. -/
@[simp high]
theorem notMem_cIco_finRotate_left (c r : Fin n) :
    haveI := c.neZero; c ∉ cIco (c + 1) r := by
  match n with
  | 0 => exact c.elim0
  | n + 1 =>
    have h : c + 1 = finRotate (n + 1) c := (finRotate_apply c).symm
    rw [h, mem_cIco]
    rintro ⟨hne, hmem⟩
    have hc := c.isLt
    have hr := r.isLt
    have hne' : (finRotate (n + 1) c).val ≠ r.val := fun h => hne (Fin.ext h)
    by_cases hlast : c = Fin.last n
    · -- `c` is last: `finRotate` wraps to 0
      have hrot : (finRotate (n + 1) c).val = 0 := by
        rw [coe_finRotate]
        simp [hlast]
      have hcval : c.val = n := by simp [hlast]
      rw [hrot] at hmem hne'
      split_ifs at hmem with h <;> omega
    · -- `c` is not last: `finRotate` increments by 1
      have hrot : (finRotate (n + 1) c).val = c.val + 1 :=
        coe_finRotate_of_ne_last hlast
      rw [hrot] at hmem hne'
      split_ifs at hmem with h <;> omega

/-- A nondegenerate half-open arc is its initial point together with the arc starting at the cyclic
successor of that point. -/
theorem cIco_eq_insert_cIco_finRotate {a b : Fin n} (h : a ≠ b) :
    cIco a b = insert a (cIco (finRotate n a) b) := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    ext x
    have ha := val_finRotate_cases a
    simp only [Finset.mem_insert, mem_cIco, ne_eq, Fin.ext_iff] at h ⊢
    split_ifs <;> omega

/-- The half-open arc from the cyclic successor of `a` around to `a` contains every point
except `a`. -/
theorem cIco_finRotate_self (a : Fin n) : cIco (finRotate n a) a = Finset.univ.erase a := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    ext x
    have ha := val_finRotate_cases a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_cIco, ne_eq, Fin.ext_iff]
    split_ifs <;> omega

/-- Moving the initial endpoint of a nondegenerate half-open arc, `a ≠ b`, to its cyclic successor
removes one point. -/
theorem card_cIco_finRotate_add_one {a b : Fin n} (h : a ≠ b) :
    (cIco (finRotate n a) b).card + 1 = (cIco a b).card := by
  rw [cIco_eq_insert_cIco_finRotate h, Finset.card_insert_of_notMem (by simp)]

/-- The half-open arc from the cyclic successor of a point around to the point has `n - 1`
points. -/
theorem card_cIco_finRotate_self_add_one (a : Fin n) :
    (cIco (finRotate n a) a).card + 1 = n := by
  rw [cIco_finRotate_self, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_fin]

/-- The number of points of the half-open arc from `a` to `b` is the difference `b - a`
modulo `n`. -/
theorem natCast_add_card_cIco (a b : Fin n) :
    ((a : ℕ) : ZMod n) + ((cIco a b).card : ℕ) = ((b : ℕ) : ZMod n) := by
  rw [card_cIco]
  split_ifs with h1 h2
  · simp [h1]
  · rw [Nat.cast_sub h2.le, add_sub_cancel]
  · rw [Nat.cast_add, Nat.cast_sub a.isLt.le, ZMod.natCast_self, zero_sub,
      add_neg_cancel_left]

/-- A point lies in every nondegenerate half-open cyclic interval ending at its own cyclic
successor: going clockwise, `a` is the last point reached before `finRotate n a`, so any arc
that stops there and does not start there has already passed through `a`. -/
theorem self_mem_cIco_finRotate {a c : Fin n} (h : c ≠ finRotate n a) :
    a ∈ cIco c (finRotate n a) := by
  have hmem : a ∈ cIco c (finRotate n a) ∪ cIco (finRotate n a) c := by
    rw [cIco_union_swap h]
    exact Finset.mem_univ a
  -- The complementary arc starts at the cyclic successor of `a`, so it misses `a`: that is
  -- `notMem_cIco_finRotate_left`, which `simp` applies once `finRotate n a` is normalized.
  exact (Finset.mem_union.mp hmem).resolve_right (by simp)

/-- If `m` lies strictly between `l` and the cyclic successor of `a`, then neither `a` nor its
successor lies in the half-open arc from `l` to `m`. -/
theorem notMem_cIco_of_mem_cIoo_finRotate {l m a : Fin n} (h : m ∈ cIoo l (finRotate n a)) :
    a ∉ cIco l m ∧ finRotate n a ∉ cIco l m :=
  ⟨fun ha => Finset.disjoint_left.mp (disjoint_cIco_cIco_of_mem_cIoo h) ha
      (self_mem_cIco_finRotate (ne_right_of_mem_cIoo h)),
    fun hb => right_notMem_cIco l (finRotate n a) (mem_cIco_of_mem_cIco_of_mem_cIoo hb h)⟩

/-! ### Positions on the cycle -/

/-- The position of `r` on the cycle `Fin n` read clockwise from the cyclic successor of `p`: the
length of the half-open arc from `finRotate n p` to `r`. The successor of `p` has position `0`
and `p` itself comes last. -/
noncomputable def cyclicPosition (p r : Fin n) : ℕ :=
  (cIco (finRotate n p) r).card

/-- The cyclic successor `p + 1` of `p` (that is, `finRotate n p`) comes first, in position
`0`. -/
@[simp]
theorem cyclicPosition_add_one_self (p : Fin n) :
    haveI := p.neZero; cyclicPosition p (p + 1) = 0 := by
  cases n with
  | zero => exact p.elim0
  | succ n => simp [cyclicPosition, cIco_self]

/-- The point `p` itself comes last, in position `n - 1`. -/
@[simp]
theorem cyclicPosition_self (p : Fin n) : cyclicPosition p p = n - 1 := by
  cases n with
  | zero => exact p.elim0
  | succ n =>
    have := p.isLt
    simp only [cyclicPosition, card_cIco, ← Fin.val_inj, coe_finRotate, Fin.val_last]
    split_ifs <;> omega

/-- Two distinct points whose half-open arc avoids `p` come in strictly increasing order of
position read from the cyclic successor of `p`. -/
theorem cyclicPosition_lt_of_notMem_cIco {p a b : Fin n} (hab : a ≠ b) (h : p ∉ cIco a b) :
    cyclicPosition p a < cyclicPosition p b := by
  cases n with
  | zero => exact p.elim0
  | succ n =>
    have := p.isLt; have := a.isLt; have := b.isLt
    have hab' : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
    simp only [cyclicPosition, card_cIco, mem_cIco, ne_eq, ← Fin.val_inj, coe_finRotate,
      Fin.val_last] at h ⊢
    split_ifs at h ⊢ <;> omega

end Grid

end TauCeti
