/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.SupplementaryLaws
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Sextic
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Residue phases at the primes above two and three

For Eisenstein integers congruent to one modulo three, the cubic symbols of the
primitive cube root `ω` and of `λ = 1 + 2ω` are read off from the denominator modulo
nine. These formulas make the ramified factor in a cubic Gauss sum periodic.
The sextic symbol of four, which occurs in the duplication formula, similarly
depends only on the denominator modulo two.

## References

* A. Dunn and M. Radziwiłł, *Bias in cubic Gauss sums: Patterson's conjecture*, (1.5).
* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*,
  proof of Lemma 4.4.
-/

public section

open NumberField Ideal TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

namespace IsPrimitiveRoot

variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- An Eisenstein integer is one modulo three exactly when it can be written as
`1 + aλ² + bλ³` modulo `λ⁴ = 9`, with `λ = 1 + 2ζ` and rational integers `a, b`. -/
theorem isOneModThree_iff_exists_mod_nine {d : 𝓞 K} :
    IsOneModThree d ↔ ∃ a b : ℤ, (9 : 𝓞 K) ∣ d - (1 + a * (1 + 2 * hζ.toInteger) ^ 2 +
      b * (1 + 2 * hζ.toInteger) ^ 3) := by
  have hw : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  have hl : (1 + 2 * hζ.toInteger) ^ 2 = -3 := by linear_combination 4 * hw
  rw [isOneModThree_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x, y, he⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) t
    refine ⟨-x - y, y, y * hζ.toInteger, ?_⟩
    rw [pow_succ _ 2, hl]
    push_cast
    linear_combination ht - 3 * he
  · rintro ⟨a, b, t, ht⟩
    rw [pow_succ _ 2, hl] at ht
    refine ⟨3 * t - a - b * (1 + 2 * hζ.toInteger), ?_⟩
    linear_combination ht

-- Use the coordinates of -p to apply Eisenstein's prime supplement.
private theorem prime_one_sub_coordinates {p : 𝓞 K} (hp : IsOneModThree p) (h : Prime p) :
    ∃ m n : ℤ, -p = ((3 * m - 1 : ℤ) : 𝓞 K) + ((3 * n : ℤ) : 𝓞 K) * hζ.toInteger ∧
      (powerResidueSymbolIdeal (span {p}) 3
        (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : K) = ζ ^ (2 * m) := by
  obtain ⟨a, b, he⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) (-p)
  have hπ := isPrimaryEisenstein_neg_iff.mpr hp
  have hprime := h.neg
  rw [← he] at hπ hprime
  obtain ⟨ha, hb⟩ := hζ.isPrimaryEisenstein_add_mul_iff.mp hπ
  unfold Int.ModEq at ha hb
  refine ⟨(a + 1) / 3, b / 3, ?_, ?_⟩
  · rw [show 3 * ((a + 1) / 3) - 1 = a by omega, show 3 * (b / 3) = b by omega, he]
  · have hs := hζ.powerResidueSymbolIdeal_mk_one_sub_toInteger hπ hprime
    rwa [he, powerResidueSymbolIdeal_span_singleton_neg] at hs

-- Multiplication adds the two coordinates modulo three. Keep exact coordinates
-- so the induction also works at repeated prime factors.
private theorem one_sub_coordinates {d : 𝓞 K} (hd : IsOneModThree d) :
    ∃ m n : ℤ, -d = ((3 * m - 1 : ℤ) : 𝓞 K) + ((3 * n : ℤ) : 𝓞 K) * hζ.toInteger ∧
      (powerResidueSymbolIdeal (span {d}) 3
        (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : K) = ζ ^ (2 * m) := by
  induction hd using IsOneModThree.induction_on_prime with
  | one => exact ⟨0, 0, by simp, by rw [span_singleton_one, powerResidueSymbolIdeal_top]; simp⟩
  | mul p y h hp hy ih =>
    obtain ⟨m, n, ep, sp⟩ := hζ.prime_one_sub_coordinates hp h
    obtain ⟨r, s, ey, sy⟩ := ih
    refine ⟨m + r - 3 * (m * r - n * s), n + s - 3 * (m * s + n * r - n * s), ?_, ?_⟩
    · rw [show -(p * y) = -((-p) * (-y)) by ring, ep, ey]
      push_cast
      have hw : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
      linear_combination -9 * (n : 𝓞 K) * s * hw
    · rw [← span_singleton_mul_span_singleton,
        powerResidueSymbolIdeal_mul_right (span_singleton_eq_bot.not.mpr hp.ne_zero)
          (span_singleton_eq_bot.not.mpr hy.ne_zero)]
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul]
      simp only [← RingOfIntegers.coe_eq_algebraMap]
      rw [sp, sy, ← zpow_add₀ (hζ.ne_zero (by decide))]
      apply zpow_eq_zpow_of_modEq hζ.pow_eq_one
      unfold Int.ModEq
      omega

/-- **Cubic supplements modulo nine.** If `d ≡ 1 + aλ² + bλ³` modulo nine, where
`λ = 1 + 2ζ`, the cubic symbols of `ζ` and `λ` are `ζ ^ a` and `ζ ^ (-b)`.
The digits may be arbitrary integers and the denominator may be composite. -/
theorem powerResidueSymbolIdeal_of_mod_nine {d : 𝓞 K} {a b : ℤ}
    (hd : (9 : 𝓞 K) ∣ d - (1 + a * (1 + 2 * hζ.toInteger) ^ 2 +
      b * (1 + 2 * hζ.toInteger) ^ 3)) :
    (powerResidueSymbolIdeal (span {d}) 3 (Ideal.Quotient.mk _ hζ.toInteger) : K) = ζ ^ a ∧
    (powerResidueSymbolIdeal (span {d}) 3
      (Ideal.Quotient.mk _ (1 + 2 * hζ.toInteger)) : K) = ζ ^ (-b) := by
  have hw : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  have hl : (1 + 2 * hζ.toInteger) ^ 2 = -3 := by linear_combination 4 * hw
  have h1 := hζ.isOneModThree_iff_exists_mod_nine.mpr ⟨a, b, hd⟩
  rw [pow_succ _ 2, hl] at hd
  obtain ⟨m, n, he, hs⟩ := hζ.one_sub_coordinates h1
  have hd' : ((9 : ℤ) : 𝓞 K) ∣ ((3 * (a + b - m) : ℤ) : 𝓞 K) +
      ((3 * (2 * b - n) : ℤ) : 𝓞 K) * hζ.toInteger := by
    convert hd using 1
    · norm_num
    · push_cast at he ⊢
      linear_combination he
  obtain ⟨hm, hn⟩ := (hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)).mp hd'
  have hπ := isPrimaryEisenstein_neg_iff.mpr h1
  rw [he] at hπ
  have hz := hζ.powerResidueSymbolIdeal_span_add_mul_mk_toInteger hπ
  rw [← he, powerResidueSymbolIdeal_span_singleton_neg] at hz
  have ha : ζ ^ ((3 * m - 1 + 3 * n + 1) / 3) = ζ ^ a := by
    apply zpow_eq_zpow_of_modEq hζ.pow_eq_one
    unfold Int.ModEq
    omega
  rw [ha] at hz
  refine ⟨hz, ?_⟩
  have heq : 1 + 2 * hζ.toInteger = hζ.toInteger * (1 - hζ.toInteger) := by
    linear_combination hw
  rw [heq, map_mul, map_mul]
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul]
  simp only [← RingOfIntegers.coe_eq_algebraMap]
  rw [hz, hs, ← zpow_add₀ (hζ.ne_zero (by decide))]
  apply zpow_eq_zpow_of_modEq hζ.pow_eq_one
  unfold Int.ModEq
  omega

end IsPrimitiveRoot

namespace TauCeti

/-- The sextic symbol of four at `c ≡ 1 (mod 3)` is the cubic symbol of `c` modulo two.
Both sides vanish when the denominator is even. -/
theorem IsOneModThree.sexticResidueSymbol_four [HasEnoughRootsOfUnity (𝓞 K) 6]
    {c : 𝓞 K} (hc : IsOneModThree c) {R : Type*} [CommRing R] (ι : 𝓞 K →+* R) :
    sexticResidueSymbol (span {c}) ι 4 =
      ι (powerResidueSymbolIdeal (span {(2 : 𝓞 K)}) 3 (Ideal.Quotient.mk _ c)) := by
  have h2 : IsOneModThree (-2 : 𝓞 K) :=
    isOneModThree_neg_iff.mpr (isPrimaryEisenstein_ofNat_iff.mpr (by decide))
  have hr := hc.cubic_reciprocity h2
  rw [map_neg, powerResidueSymbolIdeal_neg (by decide), powerResidueSymbolIdeal_span_singleton_neg]
    at hr
  have hfour : (4 : 𝓞 K ⧸ span {c}) = Ideal.Quotient.mk _ (2 : 𝓞 K) ^ 2 := by
    rw [map_ofNat]
    norm_num
  rw [← hr, hfour, map_pow]
  by_cases h : IsCoprime (span {(2 : 𝓞 K)}) (span {c})
  · have hN₂ : (absNorm (span {c})).Coprime 2 :=
      absNorm_coprime_of_isCoprime_span_natCast (by simpa using h.symm)
    have hN₃ := (isPrimaryEisenstein_neg_iff.mpr hc).absNorm_span_singleton_coprime_three
    rw [span_singleton_neg] at hN₃
    rw [← MulChar.pow_apply' _ (by decide : 2 ≠ 0),
      sexticResidueSymbol_sq ι (hN₂.mul_right hN₃), MulChar.ringHomComp_apply]
  · rw [sexticResidueSymbol_apply, powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h,
      powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h, map_zero, zero_pow (by decide)]

end TauCeti
