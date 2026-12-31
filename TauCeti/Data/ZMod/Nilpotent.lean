/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Nilpotence of `p` modulo a power of `p`

In `ℤ/p^n` the element `p` is nilpotent, since `p ^ n = 0`. Consequently a multiple `p c` plus a
unit is a unit, and in a nontrivial `ℤ/p^n` a multiple `p c` is never a unit. No primality of `p`
is needed. For `p = 2` these say that the units of `ℤ/2^{k+1}` are exactly the odd elements
(`TauCeti.Data.ZMod.Two`).

## Main results

* `ZMod.isNilpotent_natCast_self_pow`: `p` is nilpotent in `ℤ/p^n`.
* `ZMod.span_natCast_pow_eq_zero`: the ideal `(p)` in `ℤ/p^n` satisfies `(p) ^ n = 0`.
* `ZMod.isUnit_natCast_mul_add`: `p c + u` is a unit in `ℤ/p^n` when `u` is.
* `ZMod.not_isUnit_natCast_mul`: `p c` is not a unit in a nontrivial `ℤ/p^n`.
* `ZMod.natCast_self_pow_ne_zero`: `p ≠ 0` in `ℤ/p^n` for `1 < p` and `1 < n`.
* `ZMod.ker_castHom_le_nilradical`: for `m ∣ n ∣ m ^ k`, every element of the kernel of the
  reduction `ℤ/n → ℤ/m` is nilpotent; for instance the kernel of `ℤ/p^k → ℤ/p`.
-/

public section

namespace ZMod

variable {p n : ℕ}

/-- **`p` is nilpotent modulo a power of `p`**: `p ^ n = 0` in `ℤ/p^n`. -/
theorem isNilpotent_natCast_self_pow : IsNilpotent (p : ZMod (p ^ n)) :=
  ⟨n, by exact_mod_cast ZMod.natCast_self (p ^ n)⟩

/-- The ideal `(p)` in `ℤ/p^n` satisfies `(p) ^ n = 0`. -/
theorem span_natCast_pow_eq_zero : (Ideal.span {(p : ZMod (p ^ n))}) ^ n = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact_mod_cast ZMod.natCast_self (p ^ n)

/-- A multiple of `p` plus a unit is a unit in `ℤ/p^n`. -/
theorem isUnit_natCast_mul_add {c u : ZMod (p ^ n)} (hu : IsUnit u) : IsUnit (p * c + u) :=
  ((Commute.all _ c).isNilpotent_mul_right isNilpotent_natCast_self_pow).isUnit_add_right_of_commute
    hu (Commute.all _ _)

/-- A multiple of `p` is not a unit in a nontrivial `ℤ/p^n`. -/
theorem not_isUnit_natCast_mul [Nontrivial (ZMod (p ^ n))] (c : ZMod (p ^ n)) :
    ¬ IsUnit ((p : ZMod (p ^ n)) * c) :=
  fun h ↦ h.not_isNilpotent ((Commute.all _ c).isNilpotent_mul_right isNilpotent_natCast_self_pow)

/-- `p` is nonzero modulo `p ^ n` when `1 < p` and `1 < n`. -/
theorem natCast_self_pow_ne_zero (hp : 1 < p) (hn : 1 < n) : (p : ZMod (p ^ n)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have : n ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp).mp (by rwa [pow_one])
  omega

/-- In `ℤ/p²ℤ` the class of `p` squares to zero. -/
theorem natCast_mul_self_eq_zero (p : ℕ) : (p : ZMod (p ^ 2)) * p = 0 := by
  rw [← sq]; exact natCast_pow_eq_zero_of_le p le_rfl

/-- **The reduction `ℤ/n → ℤ/m` has a nil kernel when `n ∣ m ^ k`.** For `m ∣ n` with
`n ∣ m ^ k`, every element of the kernel of `ZMod.castHom` is nilpotent: it is a multiple of `m`,
so its `k`-th power is a multiple of `m ^ k`. The main case is `ℤ/p^k → ℤ/p`. -/
theorem ker_castHom_le_nilradical {m n k : ℕ} (hm : m ∣ n) (hn : n ∣ m ^ k) :
    RingHom.ker (castHom hm (ZMod m)) ≤ nilradical (ZMod n) := by
  intro x hx
  obtain ⟨a, rfl⟩ := intCast_surjective x
  rw [RingHom.mem_ker, map_intCast, intCast_zmod_eq_zero_iff_dvd] at hx
  refine mem_nilradical.mpr ⟨k, ?_⟩
  rw [← Int.cast_pow, intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natCast_dvd_natCast.mpr hn).trans (by exact_mod_cast pow_dvd_pow_of_dvd hx k)

end ZMod
