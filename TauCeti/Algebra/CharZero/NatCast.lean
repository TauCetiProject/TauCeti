/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Nat.Periodic

/-!
# Characteristic zero from a natural cast that is neither zero nor a unit

In a ring without zero divisors of prime characteristic `q`, the cast of a natural number `n` is
zero when `q ∣ n` and a unit otherwise. So a ring without zero divisors in which some natural
number has a cast that is neither zero nor a unit has characteristic zero. For example, `ℤ_p`
and the ring of integers of any finite extension of `ℚ_p` have characteristic zero, since in each
of them the cast of `p` is nonzero and not a unit.

Similarly, a ring in which some element `α` has all its multiples `n α` with `n > 0` nonzero has
characteristic zero.

Without characteristic zero the natural numbers have only finitely many images, even when addition
is not cancellative, because the sequence of images is eventually periodic.

## Main results

* `TauCeti.charZero_of_natCast_ne_zero_of_not_isUnit`: a ring without zero divisors in which
  some natural cast is neither zero nor a unit has characteristic zero.
* `TauCeti.charZero_of_forall_natCast_mul_ne_zero`: a ring with an element `α` such that
  `n α ≠ 0` for every natural number `n > 0` has characteristic zero.
* `TauCeti.finite_range_natCast_iff`: the natural numbers have finitely many images if and only if
  the characteristic is not zero, for any `AddMonoidWithOne`.
-/

public section

namespace TauCeti

/-- A ring without zero divisors in which the cast of some natural number is neither zero nor a
unit has characteristic zero. -/
theorem charZero_of_natCast_ne_zero_of_not_isUnit {R : Type*} [Ring R] [NoZeroDivisors R]
    {n : ℕ} (h0 : (n : R) ≠ 0) (hu : ¬IsUnit (n : R)) : CharZero R := by
  have : Nontrivial R := nontrivial_of_ne _ _ h0
  obtain ⟨q, _⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R q with hq | rfl
  · exact absurd ((CharP.cast_eq_zero_iff R q n).mpr
      (not_not.mp ((CharP.isUnit_natCast_iff hq).not.mp hu))) h0
  · exact CharP.charP_to_charZero R

/-- A ring with an element `α` such that `n α ≠ 0` for every natural number `n > 0` has
characteristic zero. -/
theorem charZero_of_forall_natCast_mul_ne_zero {R : Type*} [NonAssocRing R] {α : R}
    (h : ∀ n : ℕ, 0 < n → (n : R) * α ≠ 0) : CharZero R :=
  charZero_of_inj_zero fun n hn ↦ by_contra fun hn0 ↦
    h n (Nat.pos_of_ne_zero hn0) (by rw [hn, zero_mul])

/-- The natural numbers have finitely many images in `R` if and only if `R` does not have
characteristic zero. If `a < b` have the same image, then the images of `a, a + 1, …` are periodic
with period `b - a`. -/
theorem finite_range_natCast_iff {R : Type*} [AddMonoidWithOne R] :
    (Set.range (Nat.cast : ℕ → R)).Finite ↔ ¬ CharZero R := by
  refine ⟨fun h _ ↦ Set.infinite_range_of_injective Nat.cast_injective h, fun h ↦ ?_⟩
  obtain ⟨a, b, hab, hlt⟩ : ∃ a b : ℕ, (a : R) = b ∧ a < b := by
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp (mt CharZero.mk h)
    exact hne.lt_or_gt.elim (⟨a, b, hab, ·⟩) (⟨b, a, hab.symm, ·⟩)
  have hper : Function.Periodic (fun n : ℕ ↦ ((a + n : ℕ) : R)) (b - a) := fun n ↦ by
    simp only [← Nat.add_assoc, Nat.add_right_comm a n, Nat.add_sub_cancel' hlt.le, Nat.cast_add,
      hab]
  refine ((Set.finite_Iio b).image (Nat.cast : ℕ → R)).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n b with hn | hn
  · exact ⟨n, hn, rfl⟩
  · refine ⟨a + (n - a) % (b - a), ?_, ?_⟩
    · have := Nat.mod_lt (n - a) (Nat.sub_pos_of_lt hlt)
      simp only [Set.mem_Iio]; omega
    · simpa only [Nat.add_sub_cancel' (hlt.le.trans hn)] using hper.map_mod_nat (n - a)

end TauCeti
