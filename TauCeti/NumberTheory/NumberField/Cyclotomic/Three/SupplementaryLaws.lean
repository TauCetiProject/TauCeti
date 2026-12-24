/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.RationalResidue
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity

/-!
# Eisenstein’s supplement to cubic reciprocity

For any primary denominator `π = a + b ω` in the Eisenstein integers, the cubic symbol of
`1 - ω` is `ω ^ (2 * ((a + 1) / 3))`
(`IsPrimitiveRoot.powerResidueSymbolIdeal_mk_one_sub_toInteger`). For primes, Williams' argument
applies cubic reciprocity at `a` and `a + b`. It uses the companion formula for the
symbol of `ω` at any primary denominator
(`IsPrimitiveRoot.powerResidueSymbolIdeal_span_add_mul_mk_toInteger`).

For a primitive cube root of unity `ω` and an integer `t ≡ 2 (mod 3)`, the cubic residue
symbol of `1 - ω` at the principal ideal `(t)` is `ω ^ (2 * ((t + 1) / 3))`
(`IsPrimitiveRoot.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger`).
The denominator can be negative or composite. This is the rational-denominator part of
Eisenstein's supplement to cubic reciprocity; composite denominators also occur in Williams'
proof for nonrational primary primes.

The rational calculation uses `(1 - ω)² = -3ω`, the triviality of the cubic residue symbol of
coprime rational integers, and the value of the symbol at a root of unity.

For `d ≡ 1 (mod 3)`, `IsPrimitiveRoot.powerResidueSymbolIdeal_of_mod_nine` reads the cubic
symbols of `ω` and `λ = 1 + 2ω` from the expansion of `d` modulo nine, including composite `d`.

## References

* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §3,
  Williams' proof of equation (4), pp. 66–67.
* A. Dunn and M. Radziwiłł, *Bias in cubic Gauss sums: Patterson's conjecture*, (1.5).
-/

public section

open NumberField Ideal

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- For a primary Eisenstein integer `a + b ζ`, the cubic symbol of `ζ` depends only on
`a + b` modulo nine. This includes composite denominators. -/
theorem powerResidueSymbolIdeal_span_add_mul_mk_toInteger {a b : ℤ}
    (h : TauCeti.IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger)) :
    ((powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
      (Ideal.Quotient.mk _ hζ.toInteger) : 𝓞 K) : K) = ζ ^ ((a + b + 1) / 3) := by
  rw [powerResidueSymbolIdeal_mk_of_pow_eq_one h.absNorm_span_singleton_coprime_three
    hζ.toInteger_cube_eq_one]
  push_cast [hζ.coe_toInteger]
  rw [← zpow_natCast]
  apply TauCeti.zpow_eq_zpow_of_modEq hζ.pow_eq_one
  rw [absNorm_span_singleton, hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  obtain ⟨ha, hb⟩ := hζ.isPrimaryEisenstein_add_mul_iff.mp h
  obtain ⟨m, hm⟩ := ha.symm.dvd
  obtain ⟨n, hn⟩ := Int.modEq_zero_iff_dvd.mp hb
  have ha' : a = 3 * m + 2 := by omega
  have hpos : 0 < a ^ 2 - a * b + b ^ 2 := by
    have ha0 : a ≠ 0 := by omega
    nlinarith [sq_pos_of_ne_zero ha0, sq_nonneg (a - b), sq_nonneg b]
  rw [Int.natCast_ediv, Int.natCast_sub (by omega), Int.natCast_natAbs,
    abs_of_pos hpos, ha', hn]
  have he : (3 * m + 2) ^ 2 - (3 * m + 2) * (3 * n) + (3 * n) ^ 2 =
      9 * (m ^ 2 - m * n + n ^ 2) + 12 * m - 6 * n + 4 := by ring
  rw [he]
  unfold Int.ModEq
  omega

private theorem cubic_symbol_intCast_toInteger {t : ℤ} (ht : t ≡ 2 [ZMOD 3]) :
    ((powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3
      (Ideal.Quotient.mk _ hζ.toInteger) : 𝓞 K) : K) = ζ ^ ((t + 1) / 3) := by
  have h := hζ.powerResidueSymbolIdeal_span_add_mul_mk_toInteger (a := t) (b := 0)
    (by rw [hζ.isPrimaryEisenstein_add_mul_iff]; exact ⟨ht, .refl _⟩)
  rwa [Int.cast_zero, zero_mul, add_zero, add_zero] at h

/-- **The rational-denominator supplement to cubic reciprocity.** For an integer
`t ≡ 2 (mod 3)`, including negative and composite integers, `((1 - ζ) / t)₃` is
`ζ ^ (2 * ((t + 1) / 3))`. The symbol is read in `K` to allow integer exponents. -/
theorem powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger {t : ℤ}
    (ht : t ≡ 2 [ZMOD 3]) :
    ((powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3
      (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) =
        ζ ^ (2 * ((t + 1) / 3)) := by
  -- Squaring uses only the trivial symbol of the rational integer `-3`.
  have ht3 : IsCoprime (-3 : ℤ) t := by
    refine ⟨-((t + 1) / 3), -1, ?_⟩
    unfold Int.ModEq at ht
    omega
  let I : Ideal (𝓞 K) := span {(t : 𝓞 K)}
  let χ := powerResidueSymbolIdeal I 3
  let ω := hζ.toInteger
  have hsq : (1 - ω) ^ 2 = (-3 : ℤ) * ω := by
    have h := IsCyclotomicExtension.Rat.Three.eta_sq hζ
    rw [IsCyclotomicExtension.Rat.Three.coe_eta] at h
    dsimp [ω]
    push_cast
    linear_combination h
  have hχ3 : χ (Ideal.Quotient.mk I ((-3 : ℤ) : 𝓞 K)) = 1 := by
    simpa only [χ, I, map_intCast] using
      powerResidueSymbolIdeal_intCast_three (K := K) ht3
  have hχ2 : χ (Ideal.Quotient.mk I (1 - ω)) ^ 2 = χ (Ideal.Quotient.mk I ω) := by
    rw [← map_pow, ← map_pow, hsq, map_mul, map_mul, hχ3, one_mul]
  have hχω : (χ (Ideal.Quotient.mk I ω) : K) = ζ ^ ((t + 1) / 3) :=
    hζ.cubic_symbol_intCast_toInteger ht
  have hχ0 : χ (Ideal.Quotient.mk I (1 - ω)) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at hχ2
    rw [← hχ2] at hχω
    push_cast at hχω
    exact (zpow_ne_zero _ (hζ.ne_zero (by decide))) hχω.symm
  -- In the group of cube roots, squaring twice is the identity.
  have hχcube : χ (Ideal.Quotient.mk I (1 - ω)) ^ 3 = 1 :=
    powerResidueSymbolIdeal_pow_eq_one (MulChar.apply_ne_zero_iff.mp hχ0)
  have hχ4 : χ (Ideal.Quotient.mk I (1 - ω)) ^ (2 * 2) =
      χ (Ideal.Quotient.mk I (1 - ω)) := by
    rw [show (2 : ℕ) * 2 = 3 + 1 by norm_num, pow_succ, hχcube, one_mul]
  have hω2 : χ (Ideal.Quotient.mk I ω) ^ 2 = χ (Ideal.Quotient.mk I (1 - ω)) := by
    rw [← hχ2, ← pow_mul, hχ4]
  rw [mul_comm 2, zpow_mul, ← hχω, zpow_ofNat, ← map_pow, hω2]

/- The inert prime `2` gives a nontrivial symbol. -/
example : ((powerResidueSymbolIdeal (span {((2 : ℤ) : 𝓞 K)}) 3
    (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = ζ ^ 2 := by
  rw [hζ.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger (by decide)]
  norm_num

/- The composite denominator `-10` and the unit denominator `-1` give the trivial symbol. -/
example : ((powerResidueSymbolIdeal (span {((-10 : ℤ) : 𝓞 K)}) 3
    (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = 1 := by
  rw [hζ.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger (by decide)]
  exact (hζ.zpow_eq_one_iff_dvd _).2 (by decide)

example : ((powerResidueSymbolIdeal (span {((-1 : ℤ) : 𝓞 K)}) 3
    (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = 1 := by
  rw [hζ.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger (by decide)]
  norm_num

open TauCeti

-- In both applications of reciprocity the residue of π modulo t is a rational
-- multiple of x. The rational factor contributes the trivial cubic symbol.
private theorem cubic_reciprocity_of_eq_add_mul {π : 𝓞 K} (hπ : IsPrimaryEisenstein π)
    (hp : Prime π) {t c : ℤ} (ht : ¬ (3 : ℤ) ∣ t) (hc : IsCoprime c t)
    {x : 𝓞 K} (he : π = (t : 𝓞 K) + c * x) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (t : 𝓞 K)) =
      powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ x) := by
  rw [hπ.cubic_reciprocity_intCast hp ht, he,
    map_add, Ideal.Quotient.mk_singleton_self, zero_add, map_mul, map_mul, map_intCast,
    powerResidueSymbolIdeal_intCast_three hc, one_mul]

-- The relation a(1 - ω) = π - (a + b)ω compares the two rational numerators.
private theorem cubic_symbol_mul_one_sub {a b : ℤ} :
    powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ (a : 𝓞 K)) *
      powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ (1 - hζ.toInteger)) =
    powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ ((a + b : ℤ) : 𝓞 K)) *
      powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ hζ.toInteger) := by
  let π := (a : 𝓞 K) + b * hζ.toInteger
  have he : (a : 𝓞 K) * (1 - hζ.toInteger) = π - (((a + b : ℤ) : 𝓞 K) * hζ.toInteger) := by
    dsimp [π]
    push_cast
    ring
  rw [← map_mul, ← map_mul, he, map_sub, Ideal.Quotient.mk_singleton_self, zero_sub,
    powerResidueSymbolIdeal_neg (by decide), map_mul, map_mul]

private theorem powerResidueSymbolIdeal_mk_one_sub_toInteger_of_prime {a b : ℤ}
    (hπ : IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger))
    (hp : Prime ((a : 𝓞 K) + b * hζ.toInteger)) :
    ((powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
      (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = ζ ^ (2 * ((a + 1) / 3)) := by
  obtain ⟨ha, hb⟩ := hζ.isPrimaryEisenstein_add_mul_iff.mp hπ
  by_cases hb0 : b = 0
  · rw [hb0, Int.cast_zero, zero_mul, add_zero]
    exact hζ.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger ha
  have hc := hζ.isCoprime_of_isPrimaryEisenstein_of_prime hπ hp hb0
  have hab : a + b ≡ 2 [ZMOD 3] := by simpa using ha.add hb
  have hc' : IsCoprime (-b) (a + b) := by
    simpa using (hc.symm.add_mul_left_right 1).neg_left
  have ht := cubic_reciprocity_of_eq_add_mul hπ hp (t := a + b)
    (by unfold Int.ModEq at hab; omega) hc' (x := 1 - hζ.toInteger)
    (by push_cast; ring)
  have he := hζ.cubic_symbol_mul_one_sub (a := a) (b := b)
  rw [cubic_reciprocity_of_eq_add_mul hπ hp (t := a)
    (by unfold Int.ModEq at ha; omega) hc.symm rfl, ht] at he
  have hK := congrArg (algebraMap (𝓞 K) K) he
  simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap] at hK
  rw [hζ.cubic_symbol_intCast_toInteger ha,
    hζ.powerResidueSymbolIdeal_span_intCast_mk_one_sub_toInteger hab,
    hζ.powerResidueSymbolIdeal_span_add_mul_mk_toInteger hπ] at hK
  apply mul_left_cancel₀ (zpow_ne_zero ((a + 1) / 3) (hζ.ne_zero (by decide)))
  rw [hK, ← zpow_add₀ (hζ.ne_zero (by decide)), ← zpow_add₀ (hζ.ne_zero (by decide))]
  apply TauCeti.zpow_eq_zpow_of_modEq hζ.pow_eq_one
  unfold Int.ModEq
  omega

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
  · have hs := hζ.powerResidueSymbolIdeal_mk_one_sub_toInteger_of_prime hπ hprime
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

/-- **Eisenstein's supplement to cubic reciprocity.** At a primary denominator `π = a + b ζ`,
the cubic symbol of `1 - ζ` is `ζ ^ (2m)`, where `a = 3m - 1`. The same primitive cube
root is used for the coordinates and the value. -/
theorem powerResidueSymbolIdeal_mk_one_sub_toInteger {a b : ℤ}
    (hπ : IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger)) :
    ((powerResidueSymbolIdeal (span {(a : 𝓞 K) + b * hζ.toInteger}) 3
      (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = ζ ^ (2 * ((a + 1) / 3)) := by
  obtain ⟨m, n, he, hs⟩ := hζ.one_sub_coordinates (isOneModThree_neg_iff.mpr hπ)
  rw [neg_neg] at he
  rw [powerResidueSymbolIdeal_span_singleton_neg] at hs
  -- Divisibility by zero compares the two coordinates exactly.
  have hd : ((0 : ℤ) : 𝓞 K) ∣ ((a - (3 * m - 1) : ℤ) : 𝓞 K) +
      ((b - 3 * n : ℤ) : 𝓞 K) * hζ.toInteger := by
    rw [Int.cast_zero, zero_dvd_iff]
    push_cast at he ⊢
    linear_combination he
  have ha := (hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide) |>.mp hd).1
  rw [zero_dvd_iff] at ha
  rwa [show (a + 1) / 3 = m by omega]

/- The primary prime of norm seven has trivial symbol. -/
example : ((powerResidueSymbolIdeal
    (span {((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger}) 3
    (Ideal.Quotient.mk _ (1 - hζ.toInteger)) : 𝓞 K) : K) = 1 := by
  rw [hζ.powerResidueSymbolIdeal_mk_one_sub_toInteger
    (by rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide)]
  norm_num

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
  obtain ⟨x, y, he⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) (-d)
  have hd' : ((9 : ℤ) : 𝓞 K) ∣ ((3 * (a + b) - 1 - x : ℤ) : 𝓞 K) +
      ((6 * b - y : ℤ) : 𝓞 K) * hζ.toInteger := by
    convert hd using 1
    · norm_num
    · push_cast at he ⊢
      linear_combination -he
  obtain ⟨hm, hn⟩ := (hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)).mp hd'
  have hπ := isPrimaryEisenstein_neg_iff.mpr h1
  rw [← he] at hπ
  have hz := hζ.powerResidueSymbolIdeal_span_add_mul_mk_toInteger hπ
  have hs := hζ.powerResidueSymbolIdeal_mk_one_sub_toInteger hπ
  rw [he, powerResidueSymbolIdeal_span_singleton_neg] at hz hs
  have ha : ζ ^ ((x + y + 1) / 3) = ζ ^ a := by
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
