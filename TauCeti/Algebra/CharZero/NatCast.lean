/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Dynamics.PeriodicPts.Preperiodic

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
characteristic zero. The images are the forward orbit of `0` under `1 + ·`, which is finite if and
only if two of its terms agree. -/
theorem finite_range_natCast_iff {R : Type*} [AddMonoidWithOne R] :
    (Set.range (Nat.cast : ℕ → R)).Finite ↔ ¬ CharZero R := by
  have horb : (fun n : ℕ ↦ (1 + ·)^[n] (0 : R)) = Nat.cast :=
    funext fun n ↦ by rw [add_left_iterate_apply_zero, nsmul_one]
  rw [← horb, ← Function.forwardOrbit_def, ← Function.isPreperiodicPt_iff_finite_forwardOrbit,
    Function.isPreperiodicPt_iff_not_injective, horb]
  exact not_congr ⟨CharZero.mk, fun _ ↦ Nat.cast_injective⟩

end TauCeti
