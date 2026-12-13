/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

/-!
# Sequences with vanishing second differences

A sequence `f : ℕ → G` in an additive commutative group with
`f i + f (i + 2) = 2 • f (i + 1)` for all indices `i` with `i + 2 < N` is affine on the indices
below `N`: it equals `f 0 + i • (f 1 - f 0)` there. The bound `N` makes the statement usable
for finite sequences, such as data indexed along a chain of fixed length. In the same way a
sequence on `Fin (n + 2)` is determined by its first two values and its second differences.

## Main results

* `TauCeti.eq_add_nsmul_sub_of_add_eq_two_nsmul`: a sequence whose second differences vanish
  below `N` is affine below `N`.
* `TauCeti.eq_of_finSecondDiff_eq`: two sequences on `Fin (n + 2)` with the same first two values
  and the same second differences are equal.
-/

public section

namespace TauCeti

variable {G : Type*} [AddCommGroup G]

/-- A sequence with `f i + f (i + 2) = 2 • f (i + 1)` below `N` is affine below `N`. -/
theorem eq_add_nsmul_sub_of_add_eq_two_nsmul {f : ℕ → G} {N : ℕ}
    (hf : ∀ i, i + 2 < N → f i + f (i + 2) = 2 • f (i + 1)) :
    ∀ i < N, f i = f 0 + i • (f 1 - f 0) := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro; simp
  | one => intro; rw [one_nsmul, add_sub_cancel]
  | more i hi hi₁ =>
      intro hin
      have h := hf i (by omega)
      rw [hi (by omega), hi₁ (by omega)] at h
      rw [eq_sub_of_add_eq' h, add_nsmul, add_nsmul, succ_nsmul]
      abel

/-- The second difference `f t - 2 • f (t + 1) + f (t + 2)` of a sequence `f` on `Fin (n + 2)` at
`t < n`. -/
def finSecondDiff {n : ℕ} (f : Fin (n + 2) → G) (m : Fin n) : G :=
  f m.castSucc.castSucc - 2 • f m.castSucc.succ + f m.succ.succ

/-- The defining formula of `TauCeti.finSecondDiff`. -/
theorem finSecondDiff_apply {n : ℕ} (f : Fin (n + 2) → G) (m : Fin n) :
    finSecondDiff f m = f m.castSucc.castSucc - 2 • f m.castSucc.succ + f m.succ.succ := (rfl)

/-- Taking second differences is additive. -/
@[simp] theorem finSecondDiff_add {n : ℕ} (f g : Fin (n + 2) → G) :
    finSecondDiff (f + g) = finSecondDiff f + finSecondDiff g := by
  funext m
  simp only [finSecondDiff_apply, Pi.add_apply, nsmul_add]
  abel

/-- Taking second differences commutes with subtraction. -/
@[simp] theorem finSecondDiff_sub {n : ℕ} (f g : Fin (n + 2) → G) :
    finSecondDiff (f - g) = finSecondDiff f - finSecondDiff g := by
  funext m
  simp only [finSecondDiff_apply, Pi.sub_apply, nsmul_sub]
  abel

/-- Taking second differences commutes with scalar multiplication. -/
@[simp] theorem finSecondDiff_smul {M : Type*} [Monoid M] [DistribMulAction M G] {n : ℕ} (c : M)
    (f : Fin (n + 2) → G) : finSecondDiff (c • f) = c • finSecondDiff f := by
  funext m
  simp only [finSecondDiff_apply, Pi.smul_apply, smul_add, smul_sub, smul_comm c (2 : ℕ)]

/-- A sequence on `Fin (n + 2)` is determined by its first two values and its second differences:
the difference of two such sequences has vanishing second differences, so it is affine
(`TauCeti.eq_add_nsmul_sub_of_add_eq_two_nsmul`), and it vanishes at `0` and `1`. -/
theorem eq_of_finSecondDiff_eq {n : ℕ} {f g : Fin (n + 2) → G} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h : ∀ m, finSecondDiff f m = finSecondDiff g m) : f = g := by
  let d : ℕ → G := fun t => if ht : t < n + 2 then f ⟨t, ht⟩ - g ⟨t, ht⟩ else 0
  have hd (t : ℕ) (ht : t < n + 2) : d t = f ⟨t, ht⟩ - g ⟨t, ht⟩ := dite_eq_left ht
  have hd₀ : d 0 = 0 := by rw [hd 0 (by omega), Fin.zero_eta, h0, sub_self]
  have hd₁ : d 1 = 0 := by rw [hd 1 (by omega), Fin.mk_one, h1, sub_self]
  have key := eq_add_nsmul_sub_of_add_eq_two_nsmul (f := d) (N := n + 2) fun t ht => by
    have := congrFun (finSecondDiff_sub f g) ⟨t, by omega⟩
    rw [Pi.sub_apply, h, sub_self, finSecondDiff_apply] at this
    simp only [Pi.sub_apply, Fin.castSucc_mk, Fin.succ_mk] at this
    rw [hd t (by omega), hd (t + 2) ht, hd (t + 1) (by omega), ← sub_eq_zero, ← this]
    abel
  funext ⟨t, ht⟩
  have := key t ht
  rwa [hd₀, hd₁, hd t ht, sub_zero, nsmul_zero, add_zero, sub_eq_zero] at this

end TauCeti
