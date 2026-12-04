/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.JacobiSum.Basic

/-!
# Sums over a finite field weighted by the quadratic character

Let `F` be a finite field of odd characteristic with quadratic character `χ`. For `a ≠ 0`, the
value `u = a t²` has `1 + χ(a u)` preimages `t`, by Mathlib's `quadraticChar_card_sqrts`. Hence a
sum over `t` of a function of `a t²` is a sum over `u` weighted by `1 + χ(a u)`. The quadratic
character also sums to zero against any dilation or translation, since it is nontrivial (Mathlib's
`quadraticChar_ne_one`): see `MulChar.sum_apply_mul_eq_zero_of_ne_one` and
`MulChar.sum_apply_add_eq_zero_of_ne_one`. With `q = #F`, the quadratic Jacobi sum
`∑ᵤ χ(u (c - u))` is `χ(-1) (q - 1)` at `c = 0` (through
`MulChar.sum_mul_apply_neg_eq_ite`) and `-χ(-1)` otherwise (through
`MulChar.sum_mul_apply_sub_eq_mul_jacobiSum` and Mathlib's `jacobiSum_nontrivial_inv`).

## Main results

* `TauCeti.sum_comp_mul_sq`: `∑ₜ g(a t²) = ∑ᵤ (1 + χ(a u)) • g(u)` for `a ≠ 0`.
* `TauCeti.sum_quadraticChar_sq`: `∑ᵤ χ(u)² = q - 1`.
* `TauCeti.sum_quadraticChar_mul_sub`: the quadratic Jacobi sum `∑ᵤ χ(u (c - u))` is
  `χ(-1) (q - 1)` at `c = 0` and `-χ(-1)` otherwise.
* `TauCeti.sum_quadraticChar_add_mul_add`: the autocorrelation `∑ᵤ χ(u + b) χ(u + c)` is `q - 1`
  for `b = c` and `-1` otherwise.
* `TauCeti.sum_quadraticChar_sub_sq`: `∑ₜ χ(c - t²) = -χ(-1)` for `c ≠ 0`.
* `TauCeti.quadraticChar_sub_comm`: `χ(a - b) = χ(-1) χ(b - a)`; when `-1` is a square,
  `χ(a - b) = χ(b - a)` (`TauCeti.quadraticChar_sub_comm_of_isSquare_neg_one`).
* `TauCeti.sum_quadraticChar_sub`: `∑ᵤ χ(u - a) = 0`.
* `TauCeti.two_mul_ite_quadraticChar_eq_one`: the indicator of `χ(a) = 1` is
  `(1 + χ(a) - [a = 0]) / 2`.
* `TauCeti.FiniteField.isSquare_neg_one_of_natCard_mod_four_eq_one`: `-1` is a square in a finite
  field with `q ≡ 1 (mod 4)` elements.
* `TauCeti.quadraticChar_ringHomComp_ne_one`: `χ` read in a nontrivial ring of characteristic
  other than `2` is not the trivial character.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Grouping a sum by squares**: for `a ≠ 0` in a finite field of odd characteristic, the value
`u = a t²` has `1 + χ(a u)` preimages `t`, so `∑ₜ g(a t²) = ∑ᵤ (1 + χ(a u)) • g(u)`. -/
theorem sum_comp_mul_sq {M : Type*} [AddCommGroup M] (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (g : F → M) : ∑ t : F, g (a * t ^ 2) = ∑ u : F, (1 + quadraticChar F (a * u)) • g u := by
  -- Group by `s = t²`, which has `χ s + 1` square roots, then substitute `u = a s`.
  have hfib : ∑ t : F, g (a * t ^ 2) = ∑ s : F, (quadraticChar F s + 1) • g (a * s) := by
    rw [← sum_fiberwise univ (fun t : F ↦ t ^ 2) (fun t ↦ g (a * t ^ 2))]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const,
      ← natCast_zsmul, ← quadraticChar_card_sqrts hF s, Set.toFinset_ofPred]
  rw [hfib]
  refine Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun s ↦ ?_
  rw [← mul_assoc, ← sq, map_mul, quadraticChar_sq_one' ha, one_mul, add_comm (1 : ℤ)]

/-- The square of the quadratic character sums to `q - 1`. -/
theorem sum_quadraticChar_sq : ∑ x : F, quadraticChar F x ^ 2 = Fintype.card F - 1 := by
  -- `χ(x) ^ 2` is the trivial character, `1` away from `0`.
  have h := MulChar.sum_one_eq_card_units (R := F) (R' := ℤ)
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
  rw [← h]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [MulChar.map_nonunit (1 : MulChar F ℤ) not_isUnit_zero]
  · rw [quadraticChar_sq_one hx, MulChar.one_apply (IsUnit.mk0 x hx)]

/-- **The quadratic Jacobi sum**: in a finite field of odd characteristic, `∑ᵤ χ(u (c - u))` is
`χ(-1) (q - 1)` for `c = 0` and `-χ(-1)` otherwise. -/
theorem sum_quadraticChar_mul_sub (hF : ringChar F ≠ 2) (c : F) :
    ∑ u : F, quadraticChar F (u * (c - u)) =
      quadraticChar F (-1) * if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  have hη := quadraticChar_isQuadratic F
  simp_rw [map_mul]
  split_ifs with hc
  · subst hc
    simp_rw [zero_sub]
    rw [MulChar.sum_mul_apply_neg_eq_ite, ite_eq_left (by rw [← sq, hη.sq_eq_one]),
      Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · -- With `c` a unit, the sum is `(χ χ)(c) J(χ, χ) = J(χ, χ⁻¹)`.
    have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [hη.inv] at hJ
    have := MulChar.sum_mul_apply_sub_eq_mul_jacobiSum (quadraticChar F) (quadraticChar F)
      (Units.mk0 c hc)
    rw [Units.val_mk0] at this
    rw [this, ← sq, hη.sq_eq_one, MulChar.one_apply (IsUnit.mk0 c hc), one_mul, hJ, mul_neg_one]

/-- **The autocorrelation of the quadratic character**: in a finite field of odd characteristic,
`∑ᵤ χ(u + b) χ(u + c)` is `q - 1` for `b = c` and `-1` otherwise. -/
theorem sum_quadraticChar_add_mul_add (hF : ringChar F ≠ 2) (b c : F) :
    ∑ u : F, quadraticChar F (u + b) * quadraticChar F (u + c) =
      if b = c then (Fintype.card F : ℤ) - 1 else -1 := by
  -- Shift `t = u + b`: then `(u + b) (u + c) = -(t ((b - c) - t))`.
  have h := sum_quadraticChar_mul_sub hF (b - c)
  have hη : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
  calc ∑ u : F, quadraticChar F (u + b) * quadraticChar F (u + c)
      = ∑ t : F, quadraticChar F (-1) * quadraticChar F (t * (b - c - t)) := by
        refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun u ↦ ?_
        simp only [Equiv.coe_addRight, ← map_mul]
        congr 1
        ring
    _ = _ := by
        rw [← mul_sum, h, ← mul_assoc, hη, one_mul]
        simp only [sub_eq_zero]

/-- `∑ₜ χ(c - t²) = -χ(-1)` for `c ≠ 0` in a finite field of odd characteristic. -/
theorem sum_quadraticChar_sub_sq (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ t : F, quadraticChar F (c - t ^ 2) = -quadraticChar F (-1) := by
  -- Group `t` by `u = t²`: the sum is `∑ᵤ (1 + χ(u)) χ(c - u)`, and `∑ᵤ χ(c - u) = 0`.
  have h := sum_comp_mul_sq hF one_ne_zero fun u ↦ quadraticChar F (c - u)
  have h0 : ∑ u : F, quadraticChar F (c - u) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft c) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  simp only [one_mul, smul_eq_mul, add_mul, sum_add_distrib, h0, zero_add, ← map_mul] at h
  rw [h, sum_quadraticChar_mul_sub hF c]
  simp [hc]

/-- The quadratic character of `a - b` is `χ(-1)` times that of `b - a`. -/
theorem quadraticChar_sub_comm (a b : F) :
    quadraticChar F (a - b) = quadraticChar F (-1) * quadraticChar F (b - a) := by
  rw [← map_mul, neg_one_mul, neg_sub]

/-- When `-1` is a square, the quadratic character takes the same value at `a - b` and `b - a`. -/
theorem quadraticChar_sub_comm_of_isSquare_neg_one (h : IsSquare (-1 : F)) (a b : F) :
    quadraticChar F (a - b) = quadraticChar F (b - a) := by
  rw [quadraticChar_sub_comm,
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr h, one_mul]

/-- In odd characteristic, the quadratic character sums to zero against any translation:
`∑ᵤ χ(u - a) = 0`. -/
theorem sum_quadraticChar_sub (hF : ringChar F ≠ 2) (a : F) :
    ∑ u : F, quadraticChar F (u - a) = 0 := by
  simpa [sub_eq_add_neg] using
    MulChar.sum_apply_add_eq_zero_of_ne_one (quadraticChar_ne_one hF) (-a)

/-- The indicator of `χ(a) = 1` is `(1 + χ(a) - [a = 0]) / 2`, since `χ` takes the values `±1` away
from `0`. -/
theorem two_mul_ite_quadraticChar_eq_one (a : F) :
    2 * (if quadraticChar F a = 1 then 1 else 0 : ℤ) =
      1 + quadraticChar F a - if a = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ha]

/-- In odd characteristic, the quadratic character read in a nontrivial ring `R` of
characteristic other than `2` is not the trivial character. -/
theorem quadraticChar_ringHomComp_ne_one {R : Type*} [CommRing R] [Nontrivial R]
    (hF : ringChar F ≠ 2) (hR : ringChar R ≠ 2) :
    (quadraticChar F).ringHomComp (Int.castRingHom R) ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
  refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
  rw [MulChar.ringHomComp_apply, ha, map_neg, map_one]
  exact mt neg_one_eq_one_iff.mp hR

/-- In a finite field with `q ≡ 1 (mod 4)` elements, `-1` is a square. -/
theorem FiniteField.isSquare_neg_one_of_natCard_mod_four_eq_one {K : Type*} [Field K] [Finite K]
    (hK : Nat.card K % 4 = 1) : IsSquare (-1 : K) := by
  have := Fintype.ofFinite K
  exact FiniteField.isSquare_neg_one_iff.mpr (by simp [← Nat.card_eq_fintype_card, hK])

end TauCeti
