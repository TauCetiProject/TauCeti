/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Ring
import TauCeti.Order.Preorder.Finite

/-!
# Pointwise order and single-coordinate functions

A single-coordinate function is below a nonnegative function precisely when its value at the
selected coordinate is below the other function's value there; when zero is the bottom element
in each coordinate, this holds for every function. In a linearly ordered ring, the entries of a
difference `Pi.single a' 1 - Pi.single a 1` of one-hot vectors have absolute value at most one.

The `n`-th multiple of an integer-valued function that is strictly antitone on a set drops by at
least `n` between any two points of the set (`StrictAntiOn.natCast_le_nsmul_sub_nsmul`). For a
finite family there is such a function on the set of its members whose values at the members add up
to zero (`TauCeti.exists_strictAntiOn_range_sum_eq_zero`).

`MonotoneOn.abs_apply_sub_le` bounds the distance between two outputs of a monotone
operator on families using the images of their pointwise maximum and minimum. This is the
order-theoretic step of the cell entropy argument of M. G. Crandall and A. Majda,
*Monotone difference approximations for scalar conservation laws*, Mathematics of Computation
34 (1980), 1–21, adapted from B. Braams, `lean-NASC`,
`NASC/ConservationLaws/Basic.lean`, `monotoneUpdate_entropy_inequality`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

namespace Pi

/-- Compare a single-coordinate function to a nonnegative function by comparing their values at
the selected coordinate. -/
theorem single_le_iff_of_nonneg {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    [∀ i, LE (α i)] [∀ i, Zero (α i)] {i : ι} {a : α i} {f : ∀ j, α j} (hf : 0 ≤ f) :
    Pi.single i a ≤ f ↔ a ≤ f i :=
  (Function.forall_update_iff _ fun j z ↦ z ≤ f j).trans (and_iff_left fun j _ ↦ hf j)

/-- Compare a single-coordinate function to another function by comparing their values at the
selected coordinate, when zero is the bottom element in each coordinate. -/
@[simp]
theorem single_le_iff {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    [∀ i, LE (α i)] [∀ i, Zero (α i)] [∀ i, IsBotZeroClass (α i)]
    {i : ι} {a : α i} {f : ∀ j, α j} :
    Pi.single i a ≤ f ↔ a ≤ f i :=
  single_le_iff_of_nonneg fun _ ↦ zero_le

/-- In a linearly ordered ring, every entry of the difference `e_{a'} - e_a` of two one-hot
vectors has absolute value at most one. -/
theorem abs_single_sub_single_apply_le_one {ι R : Type*} [DecidableEq ι] [Ring R]
    [LinearOrder R] [IsOrderedRing R] (a a' x : ι) :
    |(Pi.single a' 1 - Pi.single a 1 : ι → R) x| ≤ 1 := by
  have h (c : ι) : 0 ≤ (Pi.single c 1 : ι → R) x ∧ (Pi.single c 1 : ι → R) x ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  exact abs_sub_le_of_nonneg_of_le (h a').1 (h a').2 (h a).1 (h a).2

end Pi

variable {ι κ G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- For a monotone operator on families taking values in `I`, the images of the pointwise
maximum and minimum bound the absolute difference of the outputs at each coordinate. -/
theorem MonotoneOn.abs_apply_sub_le {S : (ι → G) → κ → G} {I : Set G}
    (hmono : MonotoneOn S (Set.univ.pi fun _ ↦ I)) {v w : ι → G}
    (hv : ∀ i, v i ∈ I) (hw : ∀ i, w i ∈ I) (j : κ) :
    |S v j - S w j| ≤ S (v ⊔ w) j - S (v ⊓ w) j := by
  have hv' : v ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦ hv i
  have hw' : w ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦ hw i
  have hsup : (v ⊔ w) ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦
    max_rec' (· ∈ I) (hv i) (hw i)
  have hinf : (v ⊓ w) ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦
    min_rec' (· ∈ I) (hv i) (hw i)
  have h₁ := hmono hv' hsup le_sup_left j
  have h₂ := hmono hw' hsup le_sup_right j
  have h₃ := hmono hinf hv' inf_le_left j
  have h₄ := hmono hinf hw' inf_le_right j
  exact abs_sub_le_iff.2 ⟨sub_le_sub h₁ h₄, sub_le_sub h₂ h₃⟩

/-- If an integer-valued function `a` is strictly antitone on `s`, then `n • a` drops by at least
`n` between any two points of `s`. -/
theorem StrictAntiOn.natCast_le_nsmul_sub_nsmul {α : Type*} [Preorder α] {a : α → ℤ} {s : Set α}
    (ha : StrictAntiOn a s) (n : ℕ) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    (n : ℤ) ≤ (n • a) x - (n • a) y := by
  rw [Pi.smul_apply, Pi.smul_apply, ← nsmul_sub, nsmul_eq_mul]
  exact le_mul_of_one_le_right n.cast_nonneg (Int.le_sub_left_of_add_le (ha hx hy hxy))

/-- For a finite family `b` in a preorder there is an integer-valued function that is strictly
antitone on the values of `b` and whose values at the members of `b` add up to zero. -/
theorem TauCeti.exists_strictAntiOn_range_sum_eq_zero {α : Type*} [Fintype ι] [Preorder α]
    (b : ι → α) :
    ∃ a : α → ℤ, StrictAntiOn a (Set.range b) ∧ ∑ i, a (b i) = 0 := by
  classical
  -- Shift the multiple `n • r` by the sum of the ranks `r`, where `r x` counts the members of `b`
  -- below `x` and `n` is the number of members.
  let r : α → ℤ := fun x ↦ ((Finset.univ.filter fun i ↦ b i < x).card : ℤ)
  refine ⟨fun x ↦ ∑ i, r (b i) - Fintype.card ι * r x, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have h := TauCeti.strictRank_lt_strictRank_of_lt hij
    rw [TauCeti.strictRank_def, TauCeti.strictRank_def] at h
    have : Nonempty ι := ⟨i⟩
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Nat.cast_lt.2 h)
      (Nat.cast_pos.2 Fintype.card_pos)) _
  · simp [Finset.sum_sub_distrib, Finset.mul_sum]
