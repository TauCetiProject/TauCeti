/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Sums of algebraic integers over orbits of order four

Let `X` be a finite abelian group without `2`-torsion and `f : X → X` a map with `f (f x) = -x`.
Then `f 0 = 0`, and off `0` the orbits `{x, f x, -x, -f x}` of `f` have four points. If
`F : X → ℂ` is invariant under `f` and takes algebraic integer values, then `F` is constant on
these orbits, so `∑_{x ≠ 0} F x` is `4` times a sum of algebraic integers: `(∑_{x ≠ 0} F x) / 4`
is an algebraic integer.

If moreover `F 0 = 1`, the full sum `∑ F` is `1 + 4 z` with `z` an algebraic integer. When that
sum is real, this fixes a sign: an identity `c * r ^ a = (∑ F) * r ^ b` with `‖c‖ = 1` and
`r ≡ 1 (mod 4)` forces `c = 1`. Indeed `c` is then real, so `c = ±1`, and `c = -1` would give
`r ^ a + r ^ b = -4 r ^ b z`, which makes `r ^ b z` a rational algebraic integer, hence an integer,
while `r ^ a + r ^ b ≡ 2 (mod 4)`.

This is the sign argument behind the triviality of the finite cocycle of the Weil representation
of a unitary group at a place `w` fixed by conjugation, where `X` is a finite module over the
completed integers, `f` is multiplication by a square root of `-1`, and `r ≡ 3 (mod 4)` enters
through `-r`.

## Main results

* `TauCeti.isIntegral_sum_erase_div_four`: `(∑_{x ≠ 0} F x) / 4` is an algebraic integer.
* `TauCeti.eq_one_of_apply_apply_eq_neg`: if `∑ F` is real, `F 0 = 1`, `r ≡ 1 (mod 4)`,
  `‖c‖ = 1` and `c * r ^ a = (∑ F) * r ^ b`, then `c = 1`.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0) at commit `bc0e48a9c6`,
file `src/Lib/Weil/Construction/FiniteMultiplier.lean` (declarations
`New.isIntegral_sum_erase_div_four` and `New.eq_one_of_apply_apply_eq_neg`); that repository
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Finset

namespace TauCeti

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- Let `X` be a finite abelian group without `2`-torsion and `f : X → X` with `f (f x) = -x`. If
`F : X → ℂ` is invariant under `f` and takes algebraic integer values, then
`(∑_{x ≠ 0} F x) / 4` is an algebraic integer. -/
theorem isIntegral_sum_erase_div_four [DecidableEq X] (h_tors : ∀ x : X, -x = x → x = 0)
    {f : X → X} (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_int : ∀ x : X, IsIntegral ℤ (F x)) :
    IsIntegral ℤ ((∑ x ∈ univ.erase (0 : X), F x) / 4) := by
  classical
  have h_odd (x : X) : f (-x) = -f x := by rw [← h_sq x, h_sq (f x)]
  have f_zero : f 0 = 0 := h_tors _ (by rw [← h_odd, neg_zero])
  have f_ne {x : X} (hx : x ≠ 0) : f x ≠ 0 := fun h ↦ hx (by simpa [h, f_zero] using h_sq x)
  -- `f` restricts to a permutation `σ` of `X ∖ {0}`, with inverse `x ↦ -f x`.
  let σ : Equiv.Perm {x : X // x ≠ 0} :=
    { toFun x := ⟨f x, f_ne x.property⟩
      invFun x := ⟨-f x, neg_ne_zero.2 (f_ne x.property)⟩
      left_inv x := Subtype.ext (by simp [h_sq])
      right_inv x := Subtype.ext (by simp [h_odd, h_sq]) }
  have hσ (x) : F ↑(σ x) = F x := h_inv x
  have hσ_sq (x) : σ (σ x) = ⟨-x, neg_ne_zero.2 x.property⟩ := Subtype.ext (h_sq x)
  -- `F` is constant on the orbits of `⟨σ⟩`.
  have h_const (g : Subgroup.zpowers σ) (x : {x : X // x ≠ 0}) : F ↑(g • x) = F x := by
    obtain ⟨_, k, rfl⟩ := g
    rw [Subgroup.smul_def, Equiv.Perm.smul_def]
    dsimp only
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hσ]
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hσ (σ⁻¹ x), Equiv.Perm.coe_inv,
        Equiv.apply_symm_apply]
  -- Each orbit has four points: `σ⁴ x = x`, while `σ² x = -x ≠ x` as `X` has no `2`-torsion.
  have h_card (x : {x : X // x ≠ 0}) : Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = 4 := by
    rw [MulAction.natCard_orbit_zpowers]
    refine Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1)
      (fun h ↦ x.property <| h_tors _ ?_) ?_
    · simpa [Function.IsPeriodicPt, Function.IsFixedPt, hσ_sq] using congrArg Subtype.val h
    · simp [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, hσ_sq]
  -- So the sum is `4` times the sum of `F` over representatives of the orbits.
  rw [sum_subtype (univ.erase 0) (p := (· ≠ 0)) (by simp),
    MulAction.sum_eq_sum_natCard_orbit_nsmul _ h_const, sum_div]
  refine .sum _ fun ω _ ↦ ?_
  rw [h_card]
  simpa using h_int _

/-- Let `X` be a finite abelian group without `2`-torsion and `f : X → X` with `f (f x) = -x`. Let
`F : X → ℂ` be invariant under `f`, with algebraic integer values, `F 0 = 1` and real sum `∑ F`, and
let `r ≡ 1 (mod 4)`. If `‖c‖ = 1` and `c * r ^ a = (∑ F) * r ^ b`, then `c = 1`. -/
theorem eq_one_of_apply_apply_eq_neg (h_tors : ∀ x : X, -x = x → x = 0) {f : X → X}
    (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_int : ∀ x : X, IsIntegral ℤ (F x)) (h_zero : F 0 = 1)
    (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD 4]) {a b : ℕ} {c : ℂ}
    (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  classical
  -- As `∑ F` is real, `c` is real, so `c = ±1`.
  by_contra hne
  have pow_mod (n : ℕ) : r ^ n % 4 = 1 := by simpa using (hr.pow n).eq
  -- Conjugating `h_eq` replaces `c` by `conj c` and fixes the rest, so `conj c = c`.
  have conj_eq : star c * (r : ℂ) ^ a = (∑ x : X, F x) * (r : ℂ) ^ b := by
    simpa [star_mul', h_real.star_eq, mul_comm] using congrArg star h_eq
  have r_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ by simp [h, Int.ModEq] at hr
  have star_eq : star c = c := mul_right_cancel₀ (pow_ne_zero a r_ne) (conj_eq.trans h_eq.symm)
  have c_sq : c * c = 1 := by
    have h := Complex.conj_mul' c
    rw [← Complex.star_def, star_eq, hc] at h
    simpa using h
  have c_neg : c = -1 := (mul_self_eq_one_iff.1 c_sq).resolve_left hne
  -- With `z = (∑_{x ≠ 0} F x) / 4`, `c = -1` gives `r ^ b z = -(r ^ a + r ^ b) / 4`.
  set z : ℂ := (∑ x ∈ univ.erase (0 : X), F x) / 4 with hz
  have sum_eq : ∑ x : X, F x = 1 + 4 * z := by
    rw [hz, ← add_sum_erase univ F (mem_univ 0), h_zero]
    ring
  have rational : r ^ b • z = ((r ^ a + r ^ b) / -4 : ℚ) := by
    rw [sum_eq, c_neg] at h_eq
    push_cast [zsmul_eq_mul]
    linear_combination (-1 / 4 : ℂ) * h_eq
  -- `z` is an algebraic integer, so the rational number `r ^ b z` is an integer.
  have integral : IsIntegral ℤ z := isIntegral_sum_erase_div_four h_tors h_sq h_inv h_int
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = r ^ b • z :=
    (integral.zsmul _).mem_range_ratCast_iff.1 ⟨_, rational.symm⟩
  have four_dvd : r ^ a + r ^ b = -4 * k := by
    apply Int.cast_injective (α := ℂ)
    push_cast [← hk] at rational ⊢
    linear_combination 4 * rational
  -- But `r ≡ 1` gives `r ^ a + r ^ b ≡ 2 (mod 4)`.
  have two_mod : (r ^ a + r ^ b) % 4 = 2 := by simp [Int.add_emod, pow_mod]
  omega

end TauCeti
