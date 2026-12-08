/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Sums of roots of unity over orbits of order four

Let `X` be a finite abelian group without `2`-torsion and `f : X → X` a map with `f (f x) = -x`.
Then `f 0 = 0`, and off `0` the orbits `{x, f x, -x, -f x}` of `f` have four points. If
`F : X → ℂ` is invariant under `f` and takes values of finite order, then `F` is constant on these
orbits, so `∑_{x ≠ 0} F x` is `4` times a sum of roots of unity: `(∑_{x ≠ 0} F x) / 4` is an
algebraic integer.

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
`F : X → ℂ` is invariant under `f` and takes values of finite order, then
`(∑_{x ≠ 0} F x) / 4` is an algebraic integer. -/
theorem isIntegral_sum_erase_div_four [DecidableEq X] (h_tors : ∀ x : X, -x = x → x = 0)
    {f : X → X} (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_order : ∀ x : X, IsOfFinOrder (F x)) :
    IsIntegral ℤ ((∑ x ∈ univ.erase (0 : X), F x) / 4) := by
  -- Group the sum along the orbits `{x, f x, -x, -f x}`; each contributes `4 F x`.
  let orbit (x : X) : Finset X := {x, f x, -x, -f x}
  rw [sum_div, ← sum_fiberwise_of_maps_to fun _ ↦ mem_image_of_mem orbit]
  refine .sum _ (forall_mem_image.2 fun y hy ↦ ?_)
  have hy_ne : y ≠ 0 := ne_of_mem_erase hy
  -- `f` is odd, and `orbit x` is the orbit `x`, `f x`, `f² x`, `f³ x` of `x` under `f`.
  have h_odd (x : X) : f (-x) = -f x := by rw [← h_sq x, h_sq (f x)]
  have orbit_map (x : X) : orbit (f x) = orbit x := by grind
  have orbit_neg (x : X) : orbit (-x) = orbit x := by rw [← h_sq, orbit_map, orbit_map]
  have f_zero : f 0 = 0 := h_tors _ (by rw [← h_odd, neg_zero])
  have hfy_ne : f y ≠ 0 := fun h ↦ hy_ne (by simpa [h, f_zero] using h_sq y)
  have fibre : {x ∈ univ.erase (0 : X) | orbit x = orbit y} = orbit y := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · simp [← (mem_filter.1 hx).2, orbit]
    · simp only [orbit, mem_insert, mem_singleton] at hx
      obtain rfl | rfl | rfl | rfl := hx <;> simp [hy_ne, hfy_ne, orbit_map, orbit_neg]
  -- A coincidence among the four points would give `-y = y` or `-f y = f y`.
  have h_card : (orbit y).card = 4 := by
    have neg_ne : -y ≠ y := mt (h_tors y) hy_ne
    have neg_map_ne : -f y ≠ f y := mt (h_tors (f y)) hfy_ne
    exact card_eq_four.2 ⟨y, f y, -y, -f y, by grind⟩
  have h_neg (x : X) : F (-x) = F x := by rw [← h_sq, h_inv, h_inv]
  have h_const : ∀ x ∈ orbit y, F x = F y := by simp [orbit, h_inv, h_neg]
  have fibre_sum : ∑ x ∈ orbit y, F x / 4 = F y := by
    simp [← sum_div, sum_congr rfl h_const, h_card]
  simpa only [fibre, fibre_sum] using (h_order y).isIntegral

/-- Let `X` be a finite abelian group without `2`-torsion and `f : X → X` with `f (f x) = -x`. Let
`F : X → ℂ` be invariant under `f`, with values of finite order, `F 0 = 1` and real sum `∑ F`, and
let `r ≡ 1 (mod 4)`. If `‖c‖ = 1` and `c * r ^ a = (∑ F) * r ^ b`, then `c = 1`. -/
theorem eq_one_of_apply_apply_eq_neg (h_tors : ∀ x : X, -x = x → x = 0) {f : X → X}
    (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_order : ∀ x : X, IsOfFinOrder (F x)) (h_zero : F 0 = 1)
    (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD 4]) {a b : ℕ} {c : ℂ}
    (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  classical
  -- As `∑ F` is real, `c` is real, so `c = ±1`.
  by_contra hne
  have pow_mod (n : ℕ) : r ^ n % 4 = 1 := by simpa using (hr.pow n).eq
  -- Conjugating `h_eq` replaces `c` by `conj c = c⁻¹` and fixes the rest, so `c⁻¹ = c`.
  have conj_eq : c⁻¹ * (r : ℂ) ^ a = (∑ x : X, F x) * (r : ℂ) ^ b := by
    simpa [star_mul', ← c.inv_eq_conj hc, h_real.star_eq, mul_comm] using congrArg star h_eq
  have r_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ by simp [h, Int.ModEq] at hr
  have inv_eq : c⁻¹ = c := mul_right_cancel₀ (pow_ne_zero a r_ne) (conj_eq.trans h_eq.symm)
  have c_sq : c * c = 1 := by
    rw [← inv_mul_cancel₀ (norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)), inv_eq]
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
  have integral : IsIntegral ℤ z := isIntegral_sum_erase_div_four h_tors h_sq h_inv h_order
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
