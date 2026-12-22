/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Idempotent
public import TauCeti.Algebra.Ring.Hom
import Mathlib.Tactic.Abel

/-!
# Cutting an algebra along an idempotent scalar

For an idempotent `e` of a commutative ring `R` and an `R`-algebra `A`, the map `g ↦ e • g` is
multiplicative, and its unitization (`MulHom.unitize`) is the monoid endomorphism
`g ↦ e • g + (1 - e) • 1` of `A`, the **cut** of `A` along `e`. When `A` is a matrix algebra over a
product of rings and `e` is the indicator of some factors, the cut of `g` is `g` on those factors
and `1` on the others.

## Main definitions and results

* `IsIdempotentElem.cut`: the monoid endomorphism `g ↦ e • g + (1 - e) • 1` of `A`.
* `IsIdempotentElem.cut_apply`: the cut of `g` is `e • g + (1 - e) • 1`.
* `IsIdempotentElem.cut_eq_one_iff`: the cut of `g` is `1` exactly when `e • g = e • 1`.
* `IsIdempotentElem.cut_eq_cut_iff`: the cuts of `g` and `h` agree exactly when `e • g = e • h`.
* `IsIdempotentElem.mul_cut_eq_cut_mul_of_cut_eq`: if `h` and `g` have the same cut and
  `g y = z g`, then `h · cut(y) = cut(z) · h`.
* `IsIdempotentElem.map_cut`: a ring homomorphism semilinear over `φ` carries the cut along `e` to
  the cut along `φ e`.
-/

public section

namespace IsIdempotentElem

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {e : R}

/-- For an idempotent `e` of a commutative ring `R`, the **cut** `g ↦ e • g + (1 - e) • 1` of an
`R`-algebra `A` along `e`: the unitization (`MulHom.unitize`) of the multiplicative map
`g ↦ e • g`. -/
def cut (he : IsIdempotentElem e) : A →* A :=
  MulHom.unitize
    { toFun g := e • g
      map_mul' g h := by rw [smul_mul_smul_comm, he.eq] }

/-- The cut of `g` along the idempotent `e` is `e • g + (1 - e) • 1`. -/
@[simp]
theorem cut_apply (he : IsIdempotentElem e) (g : A) : he.cut g = e • g + (1 - e) • 1 := by
  rw [cut, MulHom.unitize_apply, MulHom.coe_mk, sub_smul, one_smul]

/-- The cut of `g` along the idempotent `e` is `1` exactly when `e • g = e • 1`. -/
theorem cut_eq_one_iff (he : IsIdempotentElem e) {g : A} : he.cut g = 1 ↔ e • g = e • 1 := by
  have h : e • g + (1 - e) • (1 : A) - 1 = e • g - e • 1 := by
    rw [sub_smul, one_smul]
    abel
  rw [he.cut_apply, ← sub_eq_zero, h, sub_eq_zero]

/-- The cuts of `g` and `h` along the idempotent `e` agree exactly when `e • g = e • h`. -/
theorem cut_eq_cut_iff (he : IsIdempotentElem e) {g h : A} :
    he.cut g = he.cut h ↔ e • g = e • h := by
  rw [he.cut_apply, he.cut_apply, add_left_inj]

/-- **Moving a cut past an element with the same cut.** If `h` and `g` have the same cut along `e`
and `g y = z g`, then `h · cut(y) = cut(z) · h`. -/
theorem mul_cut_eq_cut_mul_of_cut_eq (he : IsIdempotentElem e) {g h y z : A}
    (hgh : he.cut h = he.cut g) (hyz : g * y = z * g) : h * he.cut y = he.cut z * h := by
  have hs : e • h = e • g := he.cut_eq_cut_iff.1 hgh
  have key : e • (h * y) = e • (z * h) := by
    rw [← smul_mul_assoc, hs, smul_mul_assoc, hyz, ← mul_smul_comm, ← hs, mul_smul_comm]
  simp only [he.cut_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, key]

/-- A ring homomorphism `f : A →+* B` that is semilinear over `φ : R →+* S` carries the cut along
`e` to the cut along an idempotent `e'` with `φ e = e'`. -/
theorem map_cut {S B : Type*} [CommRing S] [Ring B] [Algebra S B] (he : IsIdempotentElem e)
    {φ : R →+* S} {e' : S} (he' : IsIdempotentElem e') (hφ : φ e = e') (f : A →+* B)
    (hf : ∀ (r : R) (x : A), f (r • x) = φ r • f x) (x : A) : f (he.cut x) = he'.cut (f x) := by
  simp [hf, ← hφ]

end IsIdempotentElem
