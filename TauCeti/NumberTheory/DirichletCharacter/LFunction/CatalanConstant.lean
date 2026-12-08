/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumOverResidueClass

/-!
# Catalan's constant and `L(2, χ₋₃)`

This file defines the two real constants

* `G = ∑_{n ≥ 0} (-1)ⁿ / (2n + 1)²`, Catalan's constant (`TauCeti.catalanConstant`), and
* `L(2, χ₋₃) = ∑_{n ≥ 0} (1 / (3n + 1)² - 1 / (3n + 2)²)` (`TauCeti.lchi3`),

and identifies them with the values at `s = 2` of the Dirichlet `L`-functions of the
nontrivial characters modulo `4` and modulo `3`. The character modulo `4` is Mathlib's `ZMod.χ₄`,
and the character modulo `3` is the quadratic character `quadraticChar (ZMod 3)`, that is, the
Legendre symbol `(· / 3)`, which is the Kronecker symbol `(-3 / ·)`.

These are the special values in the volumes of the hyperbolic three-manifolds attached to the
Gaussian and Eisenstein integers: they appear as the values of the log-sine integrals
`∫₀^θ log (2 sin u) du` at `θ = π/4, π/6, π/3`, and in the factorizations
`ζ_{ℚ(i)}(2) = ζ(2) G` and `ζ_{ℚ(√-3)}(2) = ζ(2) L(2, χ₋₃)`. Mathlib's `catalan` is the sequence
of Catalan numbers, an unrelated object.

The identification is a regrouping of `∑ χ(n) / n²` by residue classes: for `χ₄` the even terms
vanish and the term at `2m + 1` is `(-1)ᵐ / (2m + 1)²`; for the character modulo `3` the terms at
multiples of `3` vanish and the other two classes give the two halves of each summand of
`L(2, χ₋₃)`.

## Main results

* `TauCeti.hasSum_catalanConstant`, `TauCeti.hasSum_lchi3`: the defining series converge.
* `TauCeti.hasSum_χ₄_div_sq`: `∑_{n ≥ 1} χ₄(n) / n² = G`.
* `TauCeti.hasSum_quadraticChar_zmod_three_div_sq`: `∑_{n ≥ 1} (n / 3) / n² = L(2, χ₋₃)`.
* `TauCeti.LFunction_χ₄_two`: `L(2, χ₄) = G` for Mathlib's `DirichletCharacter.LFunction`.
* `TauCeti.LFunction_quadraticChar_zmod_three_two`: `L(2, (· / 3)) = L(2, χ₋₃)`.
* `TauCeti.catalanConstant_pos`, `TauCeti.lchi3_pos`: both constants are positive.

## References

* H. Davenport, *Multiplicative Number Theory*, Chapter 4.
* J. Milnor, *Hyperbolic geometry: the first 150 years*, Bull. AMS 6 (1982), 9–24.
-/

public section

open Finset ZMod

namespace TauCeti

/-- Catalan's constant `G = ∑_{n ≥ 0} (-1)ⁿ / (2n + 1)² = 1 - 1/9 + 1/25 - ⋯ ≈ 0.915966`.
This is not Mathlib's `catalan`, the sequence of Catalan numbers. -/
noncomputable def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1) ^ n / (2 * n + 1 : ℝ) ^ 2

/-- The constant `L(2, χ₋₃) = ∑_{n ≥ 0} (1 / (3n + 1)² - 1 / (3n + 2)²) ≈ 0.781302`, the value at
`s = 2` of the `L`-function of the nontrivial character modulo `3`
(`TauCeti.LFunction_quadraticChar_zmod_three_two`). -/
noncomputable def lchi3 : ℝ :=
  ∑' n : ℕ, (1 / (3 * n + 1 : ℝ) ^ 2 - 1 / (3 * n + 2 : ℝ) ^ 2)

/-- For `a ≥ 1` and `b ≥ 1`, the series `∑ 1 / (a n + b)²` converges. -/
private lemma summable_one_div_mul_add_sq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Summable fun n : ℕ ↦ 1 / (a * n + b) ^ 2 := by
  have hs : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  push_cast
  gcongr
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- The series `∑ (-1)ⁿ / (2n + 1)²` defining Catalan's constant converges (absolutely) to it. -/
theorem hasSum_catalanConstant :
    HasSum (fun n : ℕ ↦ (-1) ^ n / (2 * n + 1 : ℝ) ^ 2) catalanConstant := by
  refine Summable.hasSum (Summable.of_norm ?_)
  simpa [norm_div, norm_pow] using
    summable_one_div_mul_add_sq (a := 2) (b := 1) one_le_two le_rfl

/-- The series `∑ (1 / (3n + 1)² - 1 / (3n + 2)²)` defining `TauCeti.lchi3` converges to it. -/
theorem hasSum_lchi3 :
    HasSum (fun n : ℕ ↦ 1 / (3 * n + 1 : ℝ) ^ 2 - 1 / (3 * n + 2 : ℝ) ^ 2) lchi3 :=
  ((summable_one_div_mul_add_sq (by norm_num) le_rfl).sub
    (summable_one_div_mul_add_sq (by norm_num) one_le_two)).hasSum

/-- Catalan's constant is the sum of the Dirichlet series of `χ₄` at `s = 2`:
`∑_{n ≥ 1} χ₄(n) / n² = G`. The term at `n = 0` is `χ₄(0) / 0 = 0`. -/
theorem hasSum_χ₄_div_sq :
    HasSum (fun n : ℕ ↦ (χ₄ n : ℝ) / (n : ℝ) ^ 2) catalanConstant := by
  have hev (m : ℕ) : (χ₄ (2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2 = 0 := by
    rw [χ₄_nat_eq_if_mod_four]
    simp
  have hodd (m : ℕ) : (χ₄ (2 * m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 =
      (-1) ^ m / (2 * m + 1 : ℝ) ^ 2 := by
    rw [χ₄_eq_neg_one_pow (by omega), show (2 * m + 1) / 2 = m by omega]
    push_cast
    ring
  rw [← zero_add catalanConstant]
  exact HasSum.even_add_odd (f := fun n : ℕ ↦ (χ₄ n : ℝ) / (n : ℝ) ^ 2)
    (hasSum_zero.congr_fun hev) (hasSum_catalanConstant.congr_fun hodd)

/-- `L(2, χ₋₃)` is the sum of the Dirichlet series of the Legendre symbol `(· / 3)` at `s = 2`:
`∑_{n ≥ 1} (n / 3) / n² = L(2, χ₋₃)`. The term at `n = 0` is `0`. -/
theorem hasSum_quadraticChar_zmod_three_div_sq :
    HasSum (fun n : ℕ ↦ (quadraticChar (ZMod 3) n : ℝ) / (n : ℝ) ^ 2) lchi3 := by
  set f : ℕ → ℝ := fun n ↦ (quadraticChar (ZMod 3) n : ℝ) / (n : ℝ) ^ 2
  have hf : Summable f := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
      (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n ↦ ?_
    have hle : ∀ a : ZMod 3, |quadraticChar (ZMod 3) a| ≤ 1 := by decide
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
    gcongr
    exact_mod_cast hle _
  have huniv : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0 : quadraticChar (ZMod 3) 0 = 0 := by decide
  have h1 : quadraticChar (ZMod 3) 1 = 1 := by decide
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by decide
  have hcast (j m : ℕ) : ((j + 3 * m : ℕ) : ZMod 3) = j := by
    rw [Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, add_zero]
  refine hf.hasSum_iff.mpr ?_
  rw [Nat.sumByResidueClasses hf 3, huniv, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, lchi3, (summable_one_div_mul_add_sq (by norm_num) le_rfl).tsum_sub
      (summable_one_div_mul_add_sq (by norm_num) one_le_two)]
  simp only [f, hcast, val_zero, val_one, show (2 : ZMod 3).val = 2 from rfl]
  push_cast
  simp only [h0, h1, h2, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, tsum_zero, zero_add,
    neg_div, tsum_neg, ← sub_eq_add_neg]
  congr 1 <;> exact tsum_congr fun m ↦ by ring

/-- The value at `s = 2` of the `L`-function of the nontrivial character modulo `4` is Catalan's
constant: `L(2, χ₄) = G`. -/
theorem LFunction_χ₄_two :
    DirichletCharacter.LFunction (χ₄.ringHomComp (Int.castRingHom ℂ)) 2 = catalanConstant := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num)]
  refine LSeriesHasSum.LSeries_eq ?_
  refine ((Complex.hasSum_ofReal).mpr hasSum_χ₄_div_sq).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [LSeries.term_of_ne_zero hn, Complex.cpow_ofNat]

/-- The value at `s = 2` of the `L`-function of the nontrivial character modulo `3`, the
Legendre symbol `(· / 3)`, is `TauCeti.lchi3`. -/
theorem LFunction_quadraticChar_zmod_three_two :
    DirichletCharacter.LFunction ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) 2 =
      lchi3 := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num)]
  refine LSeriesHasSum.LSeries_eq ?_
  refine ((Complex.hasSum_ofReal).mpr hasSum_quadraticChar_zmod_three_div_sq).congr_fun
    fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [LSeries.term_of_ne_zero hn, Complex.cpow_ofNat]

/-- `L(2, χ₋₃)` is positive, since every term `1 / (3n + 1)² - 1 / (3n + 2)²` of its defining
series is. -/
theorem lchi3_pos : 0 < lchi3 := by
  have hpos (n : ℕ) : 0 < 1 / (3 * n + 1 : ℝ) ^ 2 - 1 / (3 * n + 2 : ℝ) ^ 2 := by
    rw [sub_pos]
    gcongr
    linarith
  rw [← hasSum_lchi3.tsum_eq]
  exact hasSum_lchi3.summable.tsum_pos (fun n ↦ (hpos n).le) 0 (hpos 0)

/-- Catalan's constant is positive: grouping the terms in pairs,
`G = ∑_{m ≥ 0} (1 / (4m + 1)² - 1 / (4m + 3)²)`, a series of positive terms. -/
theorem catalanConstant_pos : 0 < catalanConstant := by
  set f : ℕ → ℝ := fun n ↦ (-1) ^ n / (2 * n + 1 : ℝ) ^ 2
  have hs : Summable f := hasSum_catalanConstant.summable
  have he : Summable fun k ↦ f (2 * k) := hs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k ↦ f (2 * k + 1) := hs.comp_injective fun a b h ↦ by simpa using h
  have hpos (k : ℕ) : 0 < f (2 * k) + f (2 * k + 1) := by
    have hpair : f (2 * k) + f (2 * k + 1) =
        1 / (4 * k + 1 : ℝ) ^ 2 - 1 / (4 * k + 3 : ℝ) ^ 2 := by
      simp only [f, pow_succ, pow_mul]
      push_cast
      ring
    rw [hpair, sub_pos]
    gcongr
    linarith
  rw [← (he.hasSum.even_add_odd ho.hasSum).unique hasSum_catalanConstant, ← he.tsum_add ho]
  exact (he.add ho).tsum_pos (fun k ↦ (hpos k).le) 0 (hpos 0)

end TauCeti
