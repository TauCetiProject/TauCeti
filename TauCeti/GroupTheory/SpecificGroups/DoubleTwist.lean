/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# The groups of the double twist knots `J(k, 2n)`

The double twist link `J(k, l)` has a two-bridge diagram with a box of `k` half twists and a box of
`l` half twists. For even `l = 2 n` it is a knot, and its group has the two-generator presentation
`⟨a, b | a w_k ^ n = w_k ^ n b⟩` in which `a` and `b` are meridians and
`w_k = (a b⁻¹) ^ m (a⁻¹ b) ^ m` for `k = 2 m`, `w_k = (a b⁻¹) ^ m a b (a⁻¹ b) ^ m` for
`k = 2 m + 1`. This file defines the words `w_k` and the presented groups; it does not discuss the
knots.

The words `w_k` are palindromic up to exchanging the two letters: they are fixed by the
anti-automorphism `FreeGroup.revSwap` of the free group on `a, b` that reverses words and
exchanges `a` and `b`. This symmetry is what makes one polynomial equation enough to decide
whether a pair of matrices in `SL₂` satisfies the relation of the group.

## Main definitions

* `FreeGroup.revSwap`: the anti-automorphism of the free group on two letters that reverses words
  and exchanges the letters.
* `TauCeti.doubleTwistWord`: the word `w_k`.
* `TauCeti.DoubleTwistGroup`: the group `⟨a, b | a w_k ^ n = w_k ^ n b⟩`.

## Main results

* `TauCeti.revSwap_doubleTwistWord_zpow`: the powers of `w_k` are fixed by `FreeGroup.revSwap`.
* `TauCeti.exists_doubleTwistGroup_hom_iff`: a homomorphism from the free group factors through
  `DoubleTwistGroup k n` exactly when it respects the relation.
* `TauCeti.isConj_of_zero_of_one_doubleTwistGroup`: the two generators are conjugate.

## References

* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), §2.3, equations (4) and (5).
* J. Hoste, P. D. Shanahan, *A formula for the A-polynomial of twist knots*, J. Knot Theory
  Ramifications 13 (2004), Proposition 1.
-/

public section

namespace FreeGroup

open MulOpposite

/-- The anti-automorphism of the free group on two letters that reverses words and exchanges the
two letters, as a homomorphism to the opposite group. -/
def revSwap : FreeGroup (Fin 2) →* (FreeGroup (Fin 2))ᵐᵒᵖ :=
  lift fun i => op (of (Equiv.swap 0 1 i))

@[simp]
theorem revSwap_of (i : Fin 2) : revSwap (of i) = op (of (Equiv.swap 0 1 i)) :=
  lift_apply_of

/-- `FreeGroup.revSwap` is an involution. -/
@[simp]
theorem revSwap_unop_revSwap (w : FreeGroup (Fin 2)) : revSwap (revSwap w).unop = op w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i _ => simp
  | mul x y hx hy => simp [hx, hy]

end FreeGroup

namespace TauCeti

open MulOpposite
open FreeGroup (of revSwap revSwap_of)

/-- The word `w_k` in the free group on `a = FreeGroup.of 0` and `b = FreeGroup.of 1`: with
`m = k / 2 = ⌊k / 2⌋`, it is `(a b⁻¹) ^ m (a⁻¹ b) ^ m` for even `k` and
`(a b⁻¹) ^ m a b (a⁻¹ b) ^ m` for odd `k` (Macasieb–Petersen–van Luijk, equation (5)). -/
def doubleTwistWord (k : ℤ) : FreeGroup (Fin 2) :=
  if k % 2 = 0 then (of 0 * (of 1)⁻¹) ^ (k / 2) * ((of 0)⁻¹ * of 1) ^ (k / 2)
  else (of 0 * (of 1)⁻¹) ^ (k / 2) * (of 0 * of 1) * ((of 0)⁻¹ * of 1) ^ (k / 2)

/-- For even `k = 2 m`, `w_k = (a b⁻¹) ^ m (a⁻¹ b) ^ m`. -/
@[simp]
theorem doubleTwistWord_two_mul (m : ℤ) :
    doubleTwistWord (2 * m) = (of 0 * (of 1)⁻¹) ^ m * ((of 0)⁻¹ * of 1) ^ m := by
  simp [doubleTwistWord]

/-- For odd `k = 2 m + 1`, `w_k = (a b⁻¹) ^ m a b (a⁻¹ b) ^ m`. -/
@[simp]
theorem doubleTwistWord_two_mul_add_one (m : ℤ) :
    doubleTwistWord (2 * m + 1) =
      (of 0 * (of 1)⁻¹) ^ m * (of 0 * of 1) * ((of 0)⁻¹ * of 1) ^ m := by
  have h : (2 * m + 1) / 2 = m := by omega
  simp [doubleTwistWord, h]

/-- The word `w_k` is palindromic up to exchanging its two letters. -/
@[simp]
theorem revSwap_doubleTwistWord (k : ℤ) : revSwap (doubleTwistWord k) = op (doubleTwistWord k) := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [doubleTwistWord_two_mul]
    simp [map_mul, map_zpow, map_inv, ← op_inv, ← op_mul, ← op_zpow]
  · rw [doubleTwistWord_two_mul_add_one]
    simp [map_mul, map_zpow, map_inv, ← op_inv, ← op_mul, ← op_zpow, mul_assoc]

/-- The powers of `w_k` are palindromic up to exchanging the two letters. -/
theorem revSwap_doubleTwistWord_zpow (k n : ℤ) :
    revSwap (doubleTwistWord k ^ n) = op (doubleTwistWord k ^ n) := by
  rw [map_zpow, revSwap_doubleTwistWord, op_zpow]

/-- The relator `a w_k ^ n b⁻¹ w_k ^ (-n)` of the group of the double twist knot `J(k, 2n)`. -/
def doubleTwistRelator (k n : ℤ) : FreeGroup (Fin 2) :=
  of 0 * doubleTwistWord k ^ n * (of 1)⁻¹ * (doubleTwistWord k ^ n)⁻¹

/-- A homomorphism kills the relator exactly when it respects the relation
`a w_k ^ n = w_k ^ n b`. -/
theorem map_doubleTwistRelator_eq_one_iff {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G)
    (k n : ℤ) :
    f (doubleTwistRelator k n) = 1 ↔
      f (of 0) * f (doubleTwistWord k) ^ n = f (doubleTwistWord k) ^ n * f (of 1) := by
  rw [doubleTwistRelator, map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

/-- The group `⟨a, b | a w_k ^ n = w_k ^ n b⟩` of the double twist knot `J(k, 2n)`
(Macasieb–Petersen–van Luijk, equation (4)). -/
abbrev DoubleTwistGroup (k n : ℤ) : Type :=
  PresentedGroup ({doubleTwistRelator k n} : Set (FreeGroup (Fin 2)))

/-- The defining relation `a w_k ^ n = w_k ^ n b` of `DoubleTwistGroup k n`. -/
theorem of_zero_mul_mk_doubleTwistWord_zpow (k n : ℤ) :
    (PresentedGroup.of 0 : DoubleTwistGroup k n) *
        PresentedGroup.mk _ (doubleTwistWord k) ^ n =
      PresentedGroup.mk _ (doubleTwistWord k) ^ n * PresentedGroup.of 1 :=
  (map_doubleTwistRelator_eq_one_iff (PresentedGroup.mk _) k n).1
    (PresentedGroup.one_of_mem (Set.mem_singleton _))

/-- The generators `a` and `b` of `DoubleTwistGroup k n` are conjugate, by `w_k ^ n`. -/
theorem isConj_of_zero_of_one_doubleTwistGroup (k n : ℤ) :
    IsConj (PresentedGroup.of 0 : DoubleTwistGroup k n) (PresentedGroup.of 1) :=
  isConj_iff.2 ⟨(PresentedGroup.mk _ (doubleTwistWord k) ^ n)⁻¹, by
    rw [mul_assoc, inv_inv, of_zero_mul_mk_doubleTwistWord_zpow, inv_mul_cancel_left]⟩

/-- A homomorphism from the free group on `a, b` factors through `DoubleTwistGroup k n` exactly
when it respects the relation `a w_k ^ n = w_k ^ n b`. -/
theorem exists_doubleTwistGroup_hom_iff {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G)
    (k n : ℤ) :
    (∃ ρ : DoubleTwistGroup k n →* G, ρ.comp (PresentedGroup.mk _) = f) ↔
      f (of 0) * f (doubleTwistWord k) ^ n = f (doubleTwistWord k) ^ n * f (of 1) := by
  rw [← map_doubleTwistRelator_eq_one_iff]
  constructor
  · rintro ⟨ρ, rfl⟩
    rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
  · intro h
    have h' : ∀ r ∈ ({doubleTwistRelator k n} : Set (FreeGroup (Fin 2))),
        FreeGroup.lift (fun i => f (of i)) r = 1 := by
      rintro r rfl
      rwa [show FreeGroup.lift (fun i => f (of i)) = f from FreeGroup.ext_hom _ _ fun i => by simp]
    exact ⟨PresentedGroup.toGroup h', FreeGroup.ext_hom _ _ fun i => by simp⟩

end TauCeti
