/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Chebyshev.SignClasses
import TauCeti.NumberTheory.NumberField.Cyclotomic.ShortOrder
import Mathlib.Data.Nat.Log

/-!
# The logarithmic reciprocal sum for short Frobenius orbits

Short or odd-order signed Frobenius classes are discarded in the local gain estimate.
Containment of a real dyadic layer confines their underlying primes to two residue
classes. The truncated reciprocal sum then supplies a `1 / x` budget, uniformly in
the ambient level, host and set of discarded primes. This is the short-orbit part of
Levent Alpöge's `Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Filter Finset IntermediateField NumberField Real _root_.IsCyclotomicExtension.Rat

namespace TauCeti

open TauCeti.IsCyclotomicExtension.Rat

-- The power of two removed from the modulus is common to the entire discarded set.
private theorem sum_log_div_le_of_signedArtin_order {N n j : ℕ} [NeZero N] {L : Type*}
    [Field L] [NumberField L] [_root_.IsCyclotomicExtension {N} ℚ L] (hj : j ≤ n)
    (h : 2 ^ (n + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) {P : Finset ℕ} {B R : ℕ} (hR : R < 2 ^ (j + 1))
    (hP : ∀ p ∈ P, 2 ≤ p → p < B ∧ ∃ hp : p.Coprime N,
      let r := orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)
      r ≤ R ∨ Odd r) :
    ∑ p ∈ P, log p / (p : ℝ) ≤ log B * (1 + log B) * (2 : ℝ) ^ j / (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
  have hs : ∀ p ∈ P, 2 ≤ p → p < B ∧
      ((p : ZMod (2 ^ (k + 2))) = 1 ∨ (p : ZMod (2 ^ (k + 2))) = -1) := by
    intro p hp hp₂
    obtain ⟨hpB, hc, ho⟩ := hP p hp hp₂
    let σ := (galEquivZMod N L).symm (-ZMod.unitOfCoprime p hc)
    have hnd : ¬ 2 ^ (j + 1) ∣ orderOf (σ.restrictNormal E) := by
      intro hd
      rcases ho with hshort | hodd
      · exact (hshort.trans_lt hR).not_ge (Nat.le_of_dvd (orderOf_pos _) hd)
      · exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
          ((pow_dvd_pow 2 (show 1 ≤ j + 1 by omega)).trans hd)) hodd
    have hl := unitsMap_eq_one_or_neg_one_of_not_dvd_orderOf_restrictNormal h E hE _ hnd
    dsimp only [σ] at hl
    rw [MulEquiv.apply_symm_apply, ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime,
      Units.ext_iff, Units.ext_iff] at hl
    exact ⟨hpB, by simpa only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one,
      neg_eq_iff_eq_neg, neg_neg, or_comm] using hl⟩
  refine (sum_log_div_le_of_natCast_eq_one_or_eq_neg_one hs).trans_eq ?_
  push_cast
  rw [pow_add _ k j, pow_add _ k 2]
  norm_num
  field_simp

/-- The short-orbit and odd conjugate primes of a cyclotomic host have total `log p / p`
weight at most `1 / x`. Here short means that the order of the Artin image of `-p` is at most
`x ^ α`; the odd-order case has no order bound. The cutoff satisfies `log (2 * X) ≤ A * x ^ δ`,
and the host contains a real dyadic layer with `x² ≤ 2 ^ n`. The threshold is chosen before
all the host data, the cutoff, and the discarded set. No primality is needed, only coprimality
with the ambient level for the indices `p ≥ 2`. -/
theorem eventually_sum_log_div_le_one_div_of_short_orbit (A α δ : ℝ)
    (hsmall : max α 0 + 2 * max δ 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
        [_root_.IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + 2) ∣ N)
        (E : IntermediateField ℚ L) [Normal ℚ E], realCyclotomicSubfield h ≤ E →
        x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {X : ℝ}, log (2 * X) ≤ A * x ^ δ →
        ∀ P : Finset ℕ,
        (∀ p ∈ P, 2 ≤ p → (p : ℝ) ≤ X ∧ ∃ hp : p.Coprime N,
          let r := orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)
          (r : ℝ) ≤ x ^ α ∨ Odd r) →
        ∑ p ∈ P, log p / (p : ℝ) ≤ 1 / x := by
  let C := max A 0
  let a := max α 0
  let d := max δ 0
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le_rpow hsmall
    (C * (1 + C))] with x hx hbudget
  intro N n _ L _ _ _ h E _ hE hn X hX P hP
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  by_cases hXlt : X < 2
  · have hzero : (∑ p ∈ P, log p / (p : ℝ)) = 0 := sum_eq_zero fun p hp ↦ by
      have hp₂ : ¬ 2 ≤ p := fun hp₂ ↦ hXlt.not_ge ((Nat.cast_le.mpr hp₂).trans (hP p hp hp₂).1)
      have hp' : p = 0 ∨ p = 1 := by omega
      rcases hp' with rfl | rfl <;> simp
    rw [hzero]; positivity
  let j := Nat.log 2 ⌊x ^ a⌋₊
  have hfloor : 1 ≤ ⌊x ^ a⌋₊ := Nat.le_floor (by
    simpa only [Nat.cast_one] using one_le_rpow hx (le_max_right α 0))
  have hj' : (2 : ℝ) ^ j ≤ (⌊x ^ a⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hfloor)
  have hj : (2 : ℝ) ^ j ≤ x ^ a := hj'.trans (Nat.floor_le (by positivity))
  have hjn : j ≤ n := by
    have ha₂ : x ^ a ≤ x ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hx (by
      have := le_max_right δ 0; dsimp only [a]; linarith)
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (hj.trans (ha₂.trans (by simpa only [rpow_two] using hn)))
  let B := ⌊X⌋₊ + 1
  have hlogB : log (B : ℝ) ≤ C * x ^ d := calc
    _ ≤ log (2 * X) := by
      apply log_le_log (by positivity)
      simp only [B, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (by linarith : 0 ≤ X), le_of_not_gt hXlt]
    _ ≤ A * x ^ δ := hX
    _ ≤ C * x ^ δ := mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity)
    _ ≤ _ := by gcongr; exact le_max_left δ 0
  have hsum := sum_log_div_le_of_signedArtin_order hjn h E hE (P := P) (B := B)
    (Nat.lt_pow_succ_log_self (by decide) ⌊x ^ a⌋₊) fun q hq hq₂ ↦ by
      obtain ⟨hqX, hc, hr⟩ := hP q hq hq₂
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hqX), hc, hr.imp_left fun hs ↦
        Nat.le_floor (hs.trans (rpow_le_rpow_of_exponent_le hx (le_max_left α 0)))⟩
  have hdx : 1 ≤ x ^ d := one_le_rpow hx (le_max_right δ 0)
  calc
    _ ≤ log (B : ℝ) * (1 + log B) * (2 : ℝ) ^ j / (2 : ℝ) ^ n := hsum
    _ ≤ (C * x ^ d) * ((1 + C) * x ^ d) * x ^ a / x ^ 2 := by
      gcongr
      linarith only [hlogB, hdx]
    _ = (C * (1 + C) * x ^ (max α 0 + 2 * max δ 0)) / x ^ 2 := by
      simp only [two_mul, rpow_add hx₀, a, d]
      ring
    _ ≤ x ^ (1 : ℝ) / x ^ 2 := div_le_div_of_nonneg_right hbudget (sq_nonneg _)
    _ = 1 / x := by rw [rpow_one]; field_simp

end TauCeti
