/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.KloostermanSum.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Salié's evaluation of the quadratic Kloosterman sum

This file evaluates the Kloosterman sum twisted by the quadratic character of a finite field of odd
characteristic. Let `F` be such a field, `η` its quadratic character, read in a commutative ring
`R`, and `ψ` an additive character of `F` with values in `R`. For every `a` and every `b ≠ 0`,

  `K(η, ψ; a, b) = η(b) g(η, ψ) ∑_{y² = 4ab} ψ(y)`

with the Gauss sum `g(η, ψ)`. The sum over `y` is empty when `a b` is not a square; when
`4ab = y₀²` with `y₀ ≠ 0` it is `ψ(y₀) + ψ(-y₀)`, and for `a = 0` it is `1`.

## Main results

* `TauCeti.kloostermanSum_quadraticChar_eq`: Salié's evaluation.

## Implementation notes

The substitution `x ↦ b x⁻¹` reduces the theorem to `a = 1`. For `K(η, ψ; 1, c)` both sides are
integral combinations of the values `ψ(t)`, and the proof compares the coefficients. So `R` can be
any commutative ring, and `ψ` can be trivial.

## References

* H. Salié, *Über die Kloostermanschen Summen S(u, v; q)*, Math. Z. 34 (1932), 91–109.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §12.4, Lemma 12.4, for prime fields.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- In a finite field of odd characteristic, let `z ≠ 0` and `u² + z² = t u`. Then the values of `η`
at the roots `u` and `t - u`, counted once if they coincide, add up to `η(t - 2z) + η(t + 2z)`. -/
private theorem sum_quadraticChar_pair_eq (hF : ringChar F ≠ 2) {t z u : F} (hz : z ≠ 0)
    (hu : u ^ 2 + z ^ 2 = t * u) : ∑ v ∈ {u, t - u}, quadraticChar F v =
      quadraticChar F (t - 2 * z) + quadraticChar F (t + 2 * z) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp [hz] at hu
  have hη {a b s : F} (hs : s ≠ 0) (h : a * b = s ^ 2) : quadraticChar F a = quadraticChar F b :=
    Int.eq_of_mul_eq_one (by rw [← map_mul, h, quadraticChar_sq_one' hs])
  have hmul : (u - z) * (u + z) = u * (u - (t - u)) := by linear_combination -hu
  by_cases h : u = t - u
  · -- The roots coincide, so `t = 2u` and `z = ±u`.
    obtain rfl : t = 2 * u := by linear_combination -h
    have h2u : 2 * u ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) hu0
    rw [← h, pair_eq_singleton, sum_singleton]
    rw [← h, sub_self, mul_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_neg_eq] at hmul
    rcases hmul with rfl | rfl <;> simpa using hη (a := u) (b := 2 * u + 2 * u) h2u (by ring)
  -- Otherwise all four arguments have the same value of `η` as `u`.
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (hmul ▸ mul_ne_zero hu0 (sub_ne_zero.mpr h))
  rw [sum_pair h, hη (a := t - u) (b := u) hz (by linear_combination -hu),
    hη (a := t - 2 * z) (b := u) h₁ (by linear_combination -hu),
    hη (a := t + 2 * z) (b := u) h₂ (by linear_combination -hu)]

/-- The coefficients of `ψ(t)` in Salié's evaluation of `K(η, ψ; 1, c)` agree: in a finite field of
odd characteristic, `∑_{u² + c = t u} η(u) = ∑_{y² = 4c} η(t - y)` for all `t` and `c`. -/
private theorem sum_quadraticChar_filter_eq (hF : ringChar F ≠ 2) (t c : F) :
    ∑ u with u ^ 2 + c = t * u, quadraticChar F u =
      ∑ y with y ^ 2 = 4 * c, quadraticChar F (t - y) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (2 : F) * 2 ≠ 0 := mul_ne_zero h2 h2
  have hη {a b : F} (h : ¬IsSquare (a * b)) : quadraticChar F a + quadraticChar F b = 0 := by
    rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul] at h
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  -- A root `u` of `u² + c = t u` determines the other one, `t - u`.
  have hU {u : F} (hu : u ^ 2 + c = t * u) : ({v | v ^ 2 + c = t * v} : Finset F) = {u, t - u} := by
    ext v
    have h : v ^ 2 + c = t * v ↔ (v - u) * (v - (t - u)) = 0 :=
      ⟨fun hv ↦ by linear_combination hv - hu, fun hv ↦ by linear_combination hv + hu⟩
    simp [h, sub_eq_zero]
  by_cases hc : IsSquare c
  · obtain ⟨z, rfl⟩ := (isSquare_iff_exists_sq c).mp hc
    have hY : ({y | y ^ 2 = 4 * z ^ 2} : Finset F) = {2 * z, -(2 * z)} := by
      ext y
      simp [show 4 * z ^ 2 = (2 * z) ^ 2 by ring, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hY]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hU (u := 0) (by simp), sum_insert_zero quadraticChar_zero]
      simp
    rw [sum_pair fun h ↦ mul_ne_zero h4 hz (by linear_combination h), sub_neg_eq_add]
    rcases em (∃ u, u ^ 2 + z ^ 2 = t * u) with ⟨u, hu⟩ | hroot
    · rw [hU hu, sum_quadraticChar_pair_eq hF hz hu]
    rw [filter_eq_empty_iff.mpr fun u _ hu ↦ hroot ⟨u, hu⟩, sum_empty, hη]
    exact fun ⟨d, hd⟩ ↦ hroot ⟨(t + d) / 2, by field_simp; linear_combination -hd⟩
  · rw [filter_eq_empty_iff.mpr fun y _ (hy : y ^ 2 = 4 * c) ↦
      hc ⟨y / 2, by field_simp; linear_combination -hy⟩, sum_empty]
    rcases em (∃ u, u ^ 2 + c = t * u) with ⟨u, hu⟩ | hroot
    · rw [hU hu, sum_pair fun h ↦ hc ⟨u, by linear_combination hu - u * h⟩]
      exact hη fun h ↦ hc (by rwa [show u * (t - u) = c by linear_combination -hu] at h)
    · rw [filter_eq_empty_iff.mpr fun u _ hu ↦ hroot ⟨u, hu⟩, sum_empty]

/-- **Salié's evaluation.** Let `F` be a finite field of odd characteristic, `η` its quadratic
character, read in a commutative ring `R`, and `ψ` an additive character of `F` with values in `R`.
For every `a` and every `b ≠ 0`, `K(η, ψ; a, b) = η(b) g(η, ψ) ∑_{y² = 4ab} ψ(y)`. -/
theorem kloostermanSum_quadraticChar_eq {R : Type*} [CommRing R] (hF : ringChar F ≠ 2)
    (ψ : AddChar F R) (a : F) {b : F} (hb : b ≠ 0) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ a b =
      (quadraticChar F).ringHomComp (Int.castRingHom R) b *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ *
          ∑ y with y ^ 2 = 4 * a * b, ψ y := by
  set η := (quadraticChar F).ringHomComp (Int.castRingHom R) with hη
  have hinv : η⁻¹ = η := ((quadraticChar_isQuadratic F).comp _).inv
  have hred : kloostermanSum η ψ a b = η b * kloostermanSum η ψ 1 (b * a) := by
    rw [← kloostermanSum_inv_comm, hinv]
    simpa only [hinv, Units.val_mk0] using kloostermanSum_unit_left η ψ (Units.mk0 b hb) a
  rw [hred, mul_assoc, show 4 * a * b = 4 * (b * a) by ring]
  generalize b * a = c
  congr 1
  calc kloostermanSum η ψ 1 c
      = ∑ u, η u * ψ (u + c * u⁻¹) := by
        rw [kloostermanSum_def, MulChar.sum_mul_eq_sum_units η fun u ↦ ψ (u + c * u⁻¹)]
        simp only [one_mul, Units.val_inv_eq_inv_val]
    _ = ∑ t, ((∑ u with u ^ 2 + c = t * u, quadraticChar F u : ℤ) : R) * ψ t := by
        simp_rw [Int.cast_sum, sum_mul, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_
        rcases eq_or_ne u 0 with rfl | hu
        · simp [MulChar.map_zero]
        · simp only [← div_eq_iff hu, sum_ite_eq, mem_univ, ite_true]
          rw [show (u ^ 2 + c) / u = u + c * u⁻¹ by field_simp]
          simp [hη]
    _ = gaussSum η ψ * ∑ y with y ^ 2 = 4 * c, ψ y := by
        simp_rw [sum_quadraticChar_filter_eq hF, Int.cast_sum, sum_mul]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addRight y), gaussSum, sum_mul]
        simp [hη, AddChar.map_add_eq_mul, mul_assoc]

end TauCeti
