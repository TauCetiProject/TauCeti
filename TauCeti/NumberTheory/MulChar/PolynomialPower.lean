/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.Polynomial.PowerReduction

/-!
# Reducing a polynomial inside a multiplicative character

Extracting a maximal scalar power from a polynomial lowers the character order and preserves
the radical. Over a perfect field, `TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff` also carries
the resulting power exclusions to the algebraic closure.

If `f` is not a scalar times an `orderOf χ`-th power, some irreducible factor has multiplicity
`m` with `χ ^ m ≠ 1`. In the power case `f = C c * h ^ d`, when `d > 0` and `χ ^ d = 1`, the
sum of `χ (f.eval x)` over a finite set is `χ c` times the number of points where `h.eval x ≠ 0`.
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace MulChar

variable {F : Type*} [Field F] [DecidableEq F]

/-- At each input, `χ (f.eval x) = χ a * (χ ^ r) (g.eval x)`. The order of `χ ^ r` is
`orderOf χ / r > 1`, the radicals of `f` and `g` agree, and `g` is not a scalar times an
`e`th power for any nontrivial divisor `e` of the reduced order. -/
theorem exists_apply_eval_eq_mul_pow_apply_eval {T : Type*} [CommMonoidWithZero T]
    (χ : MulChar F T) (hχ : 0 < orderOf χ) {f : F[X]}
    (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ orderOf χ) :
    ∃ (r : ℕ) (a : F) (g : F[X]), 0 < r ∧ r ∣ orderOf χ ∧ 1 < orderOf (χ ^ r) ∧
      orderOf (χ ^ r) = orderOf χ / r ∧ a ≠ 0 ∧ f = C a * g ^ r ∧ radical f = radical g ∧
      (∀ e : ℕ, e ∣ orderOf (χ ^ r) → 1 < e → ¬ ∃ b : F, ∃ h : F[X], g = C b * h ^ e) ∧
      ∀ x : F, χ (f.eval x) = χ a * (χ ^ r) (g.eval x) := by
  obtain ⟨r, a, g, hr, hd, hq, ha, hfg, hrad, hprim⟩ :=
    TauCeti.Polynomial.exists_maximal_eq_C_mul_pow hχ hf
  have ho := orderOf_pow_of_dvd hr.ne' hd
  refine ⟨r, a, g, hr, hd, ho ▸ hq, ho, ha, hfg, hrad, ho ▸ hprim, fun x ↦ ?_⟩
  simp [hfg, MulChar.pow_apply' _ hr.ne']

/-- A polynomial that is not a constant times a power of the character order has an irreducible
factor at whose multiplicity the character is still nontrivial. -/
theorem exists_pow_count_ne_one_of_not_exists_eq_C_mul_pow
    {T : Type*} [CommMonoidWithZero T] (χ : MulChar F T) {f : F[X]}
    (h : ¬ ∃ c : F, ∃ q : F[X], f = C c * q ^ orderOf χ) :
    ∃ P ∈ normalizedFactors f, χ ^ (normalizedFactors f).count P ≠ 1 := by
  by_contra! hall
  obtain ⟨q, hq⟩ := TauCeti.Polynomial.exists_eq_C_mul_pow_of_dvd_count_normalizedFactors
    fun P hP =>
    orderOf_dvd_iff_pow_eq_one.mpr (hall P hP)
  exact h ⟨f.leadingCoeff, q, hq⟩

/-- If `d` is positive and `χ ^ d` is trivial, the character sum for `C c * h ^ d` over `s`
equals `χ c` times the number of points `x ∈ s` with `h.eval x ≠ 0`. -/
theorem sum_apply_eval_C_mul_pow {F T : Type*} [Semifield F] [DecidableEq F] [CommSemiring T]
    (χ : MulChar F T) (s : Finset F) (c : F) (h : F[X]) {d : ℕ} (hd : d ≠ 0) (hχ : χ ^ d = 1) :
    ∑ x ∈ s, χ ((C c * h ^ d).eval x) = χ c * (s.filter fun x => h.eval x ≠ 0).card := by
  rw [mul_comm (χ c), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_C, eval_pow, map_mul, map_pow, ← χ.pow_apply' hd, hχ]
  by_cases hx : h.eval x = 0
  · simp [hx]
  · simp [hx, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

end MulChar
