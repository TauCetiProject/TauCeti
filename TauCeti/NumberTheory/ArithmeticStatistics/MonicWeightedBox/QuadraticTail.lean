/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.MonicWeightedBox.Discriminant
public import TauCeti.NumberTheory.SquareDivisorTail
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.Data.Int.Interval
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Square-divisor tails of monic quadratics

The monic quadratics `x^2 + a x + b` in the weighted box `TauCeti.monicWeightedBox 2 X` have
`|a| < X` and `|b| < X^2`, and discriminant `a^2 - 4 b`. Summing, over this box, the number of
squarefree `m > M` with `m^2` dividing a nonzero discriminant gives at most
`72 X^3 / (M + 1) + 12 X^2` for `X ≥ 1`
(`TauCeti.sum_squareDivisorMultiplicity_monicWeightedBox_two_le`). In particular at most that many
quadratics in the box have a nonzero discriminant divisible by `m^2` for some squarefree `m > M`
(`TauCeti.ncard_monicWeightedBox_two_inter_squareDivisorTail_le`).

Both moduli whose square divides the discriminant strongly or only weakly at every prime factor
are counted. The second theorem therefore bounds the weak union tail on the nonzero-discriminant
locus in degree two, for which Bhargava, Shankar and Wang, *Squarefree values of polynomial
discriminants I*, Invent. Math. 228 (2022), Theorem 1.5(b), give `X^(3 + ε) / M + X^(14/5 + ε)`.
The first theorem is the degree-two case of the summed tail of their Theorem 4.4, which saves only
`1 / √M` in general. Here the exponents `3` and `2` and the saving `1 / M` are better.

The argument is elementary. A discriminant in the box has absolute value below `5 X^2`
(`TauCeti.abs_discr_lt_of_mem_monicWeightedBox_two`), so every counted `m` is at most `⌈3 X⌉`.
A monic quadratic is determined by `(a, b)` (`TauCeti.Polynomial.monicOfCoeff_coeff`), and its
discriminant is `discrim 1 a b` (`Polynomial.Monic.discr_eq_discrim_of_natDegree_eq_two`). For
fixed `a` and `m`, the `b` with `m^2 ∣ a^2 - 4 b` lie in one residue class modulo
`m^2 / gcd(m^2, 4) ≥ m^2 / 4` (`Int.card_Ico_filter_dvd_sub_mul_le`). There are at most `3 X^2`
values of `b` with `|b| < X^2` (`TauCeti.ncard_setOf_abs_intCast_lt_le`), so at most
`12 X^2 / m^2 + 1` of them are admissible. There are at most `3 X` choices of `a` and at most
`4 X` moduli `m ∈ (M, ⌈3 X⌉]`. Summing the first term over `m > M` with
`∑_{m > M} m⁻² ≤ 2 / (M + 1)` gives `72 X^3 / (M + 1)`, and summing the `+1` term over the moduli
and the choices of `a` gives `12 X^2`.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {X : ℝ}

/-- For fixed `a` and `m > 0`, at most `12 X^2 / m^2 + 1` integers `b` with `|b| < X^2` have
`m^2 ∣ a^2 - 4 b`, for `X ≥ 1`. -/
private theorem card_filter_sq_dvd_discrim_le (hX : 1 ≤ X) (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (#{b ∈ Ioo (-⌈X ^ 2⌉) ⌈X ^ 2⌉ | ((m : ℤ) ^ 2) ∣ discrim 1 a b} : ℝ) ≤
      12 * X ^ 2 * ((m : ℝ) ^ 2)⁻¹ + 1 := by
  set B := Ioo (-⌈X ^ 2⌉) ⌈X ^ 2⌉
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have hB : (#B : ℝ) ≤ 3 * X ^ 2 := by
    rw [← Set.ncard_coe_finset, ← setOf_abs_intCast_lt_eq_Ioo]
    exact ncard_setOf_abs_intCast_lt_le hX2
  have hc : -⌈X ^ 2⌉ + 1 ≤ ⌈X ^ 2⌉ := by
    linarith [Int.one_le_ceil_iff.mpr (by linarith : (0 : ℝ) < X ^ 2)]
  have hq : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have h := Int.card_Ico_filter_dvd_sub_mul_le (a ^ 2) 4 hq hc
  rw [Ico_add_one_left_eq_Ioo] at h
  have h' : (#{b ∈ B | ((m : ℤ) ^ 2) ∣ discrim 1 a b} : ℝ) ≤
      Int.gcd ((m : ℤ) ^ 2) 4 * (⌈X ^ 2⌉ - (-⌈X ^ 2⌉ + 1)) / (m : ℝ) ^ 2 + 1 := by
    simp only [discrim, mul_one]
    exact_mod_cast h
  have hlen : ⌈X ^ 2⌉ - (-⌈X ^ 2⌉ + 1) = (#B : ℤ) := by
    rw [show #B = (⌈X ^ 2⌉ - (-⌈X ^ 2⌉ + 1)).toNat by
      rw [← Int.card_Ico, Ico_add_one_left_eq_Ioo], Int.toNat_of_nonneg (by omega)]
  replace hlen : ((⌈X ^ 2⌉ : ℝ) - (-⌈X ^ 2⌉ + 1)) = #B := by exact_mod_cast hlen
  have hg : Int.gcd ((m : ℤ) ^ 2) 4 ≤ 4 := Nat.le_of_dvd four_pos (Int.gcd_dvd_natAbs_right ..)
  have hg' : (Int.gcd ((m : ℤ) ^ 2) 4 : ℝ) ≤ 4 := by exact_mod_cast hg
  rw [hlen] at h'
  refine h'.trans ?_
  rw [div_eq_mul_inv]
  gcongr ?_ * _ + _
  nlinarith [(#B).cast_nonneg (α := ℝ)]

/-- The pairs `(a, b)` with `|a| < X` and `|b| < X^2`, counted with the `m ∈ (M, ⌈3 X⌉]` such that
`m^2 ∣ a^2 - 4 b`, number at most `72 X^3 / (M + 1) + 12 X^2`. -/
private theorem sum_card_filter_sq_dvd_discrim_le (M : ℕ) (hX : 1 ≤ X) :
    ∑ p ∈ Ioo (-⌈X⌉) ⌈X⌉ ×ˢ Ioo (-⌈X ^ 2⌉) ⌈X ^ 2⌉,
      (#{m ∈ Ioc M ⌈3 * X⌉₊ | ((m : ℕ) : ℤ) ^ 2 ∣ discrim 1 p.1 p.2} : ℝ) ≤
        72 * X ^ 3 / (M + 1) + 12 * X ^ 2 := by
  set A := Ioo (-⌈X⌉) ⌈X⌉
  set B := Ioo (-⌈X ^ 2⌉) ⌈X ^ 2⌉
  set N := ⌈3 * X⌉₊
  have hA : (#A : ℝ) ≤ 3 * X := by
    rw [← Set.ncard_coe_finset, ← setOf_abs_intCast_lt_eq_Ioo]
    exact ncard_setOf_abs_intCast_lt_le hX
  have hN : (#(Ioc M N) : ℝ) ≤ 4 * X := by
    rw [Nat.card_Ioc]
    have h3X : 0 ≤ 3 * X := by linarith
    have := Nat.ceil_lt_add_one h3X
    have : ((N - M : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N M
    linarith
  have hinv : ∑ m ∈ Ioc M N, ((m : ℝ) ^ 2)⁻¹ ≤ 2 / (M + 1) := by
    simpa only [Ioo_add_one_right_eq_Ioc] using sum_Ioo_inv_sq_le (α := ℝ) M (N + 1)
  calc ∑ p ∈ A ×ˢ B, (#{m ∈ Ioc M N | ((m : ℕ) : ℤ) ^ 2 ∣ discrim 1 p.1 p.2} : ℝ)
      = ∑ m ∈ Ioc M N, ∑ a ∈ A, (#{b ∈ B | ((m : ℤ) ^ 2) ∣ discrim 1 a b} : ℝ) := by
        have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A ×ˢ B) (t := Ioc M N)
          (r := fun p m ↦ ((m : ℕ) : ℤ) ^ 2 ∣ discrim 1 p.1 p.2)
        simp only [bipartiteAbove, bipartiteBelow] at h
        rw [← Nat.cast_sum, h, Nat.cast_sum]
        exact sum_congr rfl fun m _ ↦ by simp only [card_filter, Nat.cast_sum, sum_product]
    _ ≤ ∑ m ∈ Ioc M N, ∑ _a ∈ A, (12 * X ^ 2 * ((m : ℝ) ^ 2)⁻¹ + 1) :=
        sum_le_sum fun m hm ↦ sum_le_sum fun a _ ↦
          card_filter_sq_dvd_discrim_le hX a (by simp only [mem_Ioc] at hm; omega)
    _ = #A * (12 * X ^ 2 * ∑ m ∈ Ioc M N, ((m : ℝ) ^ 2)⁻¹ + #(Ioc M N)) := by
        simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum]
        ring
    _ ≤ 3 * X * (12 * X ^ 2 * (2 / (M + 1)) + 4 * X) := by
        gcongr
    _ = 72 * X ^ 3 / (M + 1) + 12 * X ^ 2 := by ring

/-- Over the monic quadratics `x^2 + a x + b` with `|a| < X` and `|b| < X^2`, the number of
squarefree `m > M` with `m^2` dividing a nonzero discriminant sums to at most
`72 X^3 / (M + 1) + 12 X^2`, for `X ≥ 1`. -/
theorem sum_squareDivisorMultiplicity_monicWeightedBox_two_le (M : ℕ) (hX : 1 ≤ X) :
    ∑ f ∈ (finite_monicWeightedBox 2 X).toFinset, (squareDivisorMultiplicity discr M f : ℝ) ≤
      72 * X ^ 3 / (M + 1) + 12 * X ^ 2 := by
  set S := (finite_monicWeightedBox 2 X).toFinset
  set N := ⌈3 * X⌉₊
  have hS : ∀ f ∈ S, f ∈ monicWeightedBox 2 X := fun f hf ↦ (Set.Finite.mem_toFinset _).mp hf
  -- Every counted modulus is at most `⌈3 X⌉`, since `|discr f| < 5 X^2 ≤ ⌈3 X⌉^2`.
  have hN (f : ℤ[X]) (hf : f ∈ S) : f.discr.natAbs ≤ N ^ 2 := by
    have h3X : 3 * X ≤ N := Nat.le_ceil _
    have : (f.discr.natAbs : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      nlinarith [abs_discr_lt_of_mem_monicWeightedBox_two (hS f hf)]
    exact_mod_cast this
  calc ∑ f ∈ S, (squareDivisorMultiplicity discr M f : ℝ)
      ≤ ∑ f ∈ S, (#{m ∈ Ioc M N | ((m : ℕ) : ℤ) ^ 2 ∣ f.discr} : ℝ) :=
        sum_le_sum fun f hf ↦ Nat.cast_le.mpr (squareDivisorMultiplicity_le_card_Ioc (hN f hf))
    _ = ∑ p ∈ S.image fun f : ℤ[X] ↦ (f.coeff 1, f.coeff 0),
          (#{m ∈ Ioc M N | ((m : ℕ) : ℤ) ^ 2 ∣ discrim 1 p.1 p.2} : ℝ) := by
        rw [sum_image]
        · refine sum_congr rfl fun f hf ↦ ?_
          obtain ⟨hm, hd, -⟩ := mem_monicWeightedBox.mp (hS f hf)
          rw [hm.discr_eq_discrim_of_natDegree_eq_two hd]
        -- A monic quadratic is determined by its two lower coefficients.
        intro f hf g hg h
        obtain ⟨hfm, hfd, -⟩ := mem_monicWeightedBox.mp (hS f hf)
        obtain ⟨hgm, hgd, -⟩ := mem_monicWeightedBox.mp (hS g hg)
        rw [Prod.mk.injEq] at h
        rw [← Polynomial.monicOfCoeff_coeff hfm hfd, ← Polynomial.monicOfCoeff_coeff hgm hgd,
          Polynomial.monicOfCoeff_inj, funext_iff, Fin.forall_fin_two]
        exact ⟨h.2, h.1⟩
    _ ≤ ∑ p ∈ Ioo (-⌈X⌉) ⌈X⌉ ×ˢ Ioo (-⌈X ^ 2⌉) ⌈X ^ 2⌉,
          (#{m ∈ Ioc M N | ((m : ℕ) : ℤ) ^ 2 ∣ discrim 1 p.1 p.2} : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
        obtain ⟨-, -, hc⟩ := mem_monicWeightedBox.mp (hS f hf)
        have h₁ := hc 1 one_lt_two
        have h₀ := hc 0 two_pos
        rw [mem_product, mem_Ioo_neg_ceil_ceil_iff, mem_Ioo_neg_ceil_ceil_iff]
        exact ⟨by simpa using h₁, by simpa using h₀⟩
    _ ≤ 72 * X ^ 3 / (M + 1) + 12 * X ^ 2 := sum_card_filter_sq_dvd_discrim_le M hX

/-- At most `72 X^3 / (M + 1) + 12 X^2` monic quadratics `x^2 + a x + b` with `|a| < X` and
`|b| < X^2` have a nonzero discriminant divisible by `m^2` for some squarefree `m > M`,
for `X ≥ 1`. -/
theorem ncard_monicWeightedBox_two_inter_squareDivisorTail_le (M : ℕ) (hX : 1 ≤ X) :
    ((monicWeightedBox 2 X ∩ squareDivisorTail discr M).ncard : ℝ) ≤
      72 * X ^ 3 / (M + 1) + 12 * X ^ 2 := by
  have h := (finite_monicWeightedBox 2 X).toFinset.ncard_inter_squareDivisorTail_le_sum discr M
  rw [Set.Finite.coe_toFinset] at h
  exact (Nat.cast_le.mpr h).trans (by
    simpa only [Nat.cast_sum] using sum_squareDivisorMultiplicity_monicWeightedBox_two_le M hX)

end TauCeti
