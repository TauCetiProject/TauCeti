/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Group.AddChar.Valuation
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Valuation
import TauCeti.RingTheory.Valuation.Basic

/-!
# Valuations of Gauss sums

The values of additive and multiplicative characters of finite rings are `0` or roots of unity,
so a Gauss sum has valuation at most `1` for every valuation of the coefficients. Over a finite
field, with a primitive additive character, a Gauss sum is a unit at every place not above the
characteristic, by `g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #F`.

## Main results

* `Valuation.map_gaussSum_le_one`, `Valuation.map_gaussSum_eq_one`: a Gauss sum has valuation at
  most `1` for every valuation of the coefficients, and valuation `1`, that is, it is a unit, when
  the valuation is trivial on the characteristic `p` of the finite field and `ψ` is primitive.
* `Valuation.map_gaussSum_mul_div_sub_one_lt_one`: for `ψ` primitive, if `η` is congruent to
  `1` at a valuation `v` on the units, then so is `g(χ η, ψ) / g(χ, ψ)`. Above `p` this is trivial,
  since there the congruence forces `η = 1`.
-/

public section

namespace Valuation

section Ring

variable {R' Γ₀ : Type*} [CommRing R'] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R' Γ₀)

/-- A Gauss sum over a finite ring has valuation at most `1` for every valuation of the
coefficients. -/
theorem map_gaussSum_le_one {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R R')
    (ψ : AddChar R R') : v (gaussSum χ ψ) ≤ 1 :=
  v.map_sum_le fun a _ ↦ by
    rw [map_mul, v.map_addChar_eq_one, mul_one]
    exact v.map_mulChar_le_one χ a

variable {F : Type*} [Field F] [Fintype F]

/-- **Gauss sums are units away from the characteristic.** For a primitive additive character
`ψ` of a finite field `F` and a valuation `v` with `v p = 1`, `p` the characteristic of `F`, every
Gauss sum `g(χ, ψ)` has valuation `1`. For `χ ≠ 1`, both factors of
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #F` have valuation at most `1`; for `χ = 1`, `g(1, ψ) = -1`. -/
theorem map_gaussSum_eq_one [IsDomain R'] (hv : v (ringChar F : R') = 1) (χ : MulChar F R')
    {ψ : AddChar F R'} (hψ : ψ.IsPrimitive) : v (gaussSum χ ψ) = 1 := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rw [gaussSum_one_left (by simpa using hψ one_ne_zero), map_neg, map_one]
  obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
  have h := congrArg v (gaussSum_mul_gaussSum_eq_card hχ hψ)
  rw [map_mul, hn, Nat.cast_pow, map_pow, hv, one_pow] at h
  exact le_antisymm (v.map_gaussSum_le_one χ ψ)
    (h ▸ mul_le_of_le_one_right' (v.map_gaussSum_le_one χ⁻¹ ψ⁻¹))

end Ring

section Field

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {F : Type*} [Field F] [Fintype F]

/-- For a primitive additive character `ψ`, changing `χ` by a character `η` that is congruent to
`1` at `v` on the units changes the Gauss sum by a factor congruent to `1` at `v`. When `v p = 1`
for the characteristic `p`, the difference `g(χ η, ψ) - g(χ, ψ) = ∑ χ(a) (η(a) - 1) ψ(a)` is small
and `g(χ, ψ)` is a unit. When `v p < 1`, the values of `η` on the units are `(q - 1)`-st roots
of unity, and `q - 1` is prime to `p`, so the congruence forces `η = 1`. -/
theorem map_gaussSum_mul_div_sub_one_lt_one (χ : MulChar F K) {η : MulChar F K}
    (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (gaussSum (χ * η) ψ / gaussSum χ ψ - 1) < 1 := by
  rcases (v.map_natCast_le_one (ringChar F)).eq_or_lt with hv | hv
  · have hg : v (gaussSum χ ψ) = 1 := v.map_gaussSum_eq_one hv χ hψ
    have hg0 : gaussSum χ ψ ≠ 0 := by rintro h; simp [h] at hg
    have hdiff : gaussSum (χ * η) ψ - gaussSum χ ψ = ∑ a, χ a * (η a - 1) * ψ a := by
      simp only [gaussSum, ← Finset.sum_sub_distrib, MulChar.coeToFun_mul, Pi.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [div_sub_one hg0, map_div₀, hg, div_one, hdiff]
    refine v.map_sum_lt one_ne_zero fun a _ ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha
    · simp [MulChar.map_zero]
    · rw [map_mul, map_mul, v.map_addChar_eq_one, mul_one, ← Units.val_mk0 ha]
      exact (mul_le_of_le_one_left' (v.map_mulChar_le_one χ _)).trans_lt (hη _)
  -- Above `p`, `v (q - 1) = 1`, so the `(q - 1)`-st root of unity `η a` is `1`.
  have hq : v ((Fintype.card F - 1 : ℕ) : K) = 1 := by
    obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← neg_sub, map_neg, v.map_one_sub_of_lt]
    rw [hn, Nat.cast_pow, map_pow]
    exact pow_lt_one₀ zero_le hv n.ne_zero
  have hη1 : η = 1 := MulChar.ext fun a ↦ by
    rw [MulChar.one_apply_coe]
    refine v.eq_one_of_pow_eq_one_of_sub_one_lt_one ?_ hq (hη a)
    rw [← MulChar.pow_apply_coe, η.pow_card_sub_one_eq_one, MulChar.one_apply_coe]
  have hg0 := TauCeti.gaussSum_ne_zero (AddChar.natCast_card_ne_zero_of_ne_one hψ.ne_one) χ hψ
  rw [hη1, mul_one, div_self hg0, sub_self, map_zero]
  exact zero_le.trans_lt hv

end Field

end Valuation
