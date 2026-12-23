/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.HilbertModular.Siegel.Sum
import TauCeti.Analysis.SpecialFunctions.Integrals.TruncatedParabola
import TauCeti.MeasureTheory.Integral.Lebesgue.ResidueClass
import TauCeti.NumberTheory.HilbertModular.Siegel.ZagierSum
import TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient

/-!
# Siegel's divisor sum as the value of a Dirichlet series

Let `D = b² + 4 a` be a natural number which is not a square. For every real `x`, the sum of
`max 0 (f(x, 1))` over the integral binary quadratic forms `f` of discriminant `D` with negative
leading coefficient is Siegel's divisor sum `siegelDivisorSum D`; this is Zagier's theorem
`TauCeti.HilbertModular.hasSum_max_zero_eval`. This file integrates that constant over
`[0, 1)` and obtains
`siegelDivisorSum D = D ^ (3 / 2) / 6 * ∑ N(n) / n²`, the sum running over `n ≥ 1`, where `N(n)` is
the number of roots of `X² - b X - a` in `ℤ/n`.

The forms with leading coefficient `-n` correspond to the integers `r` with `r² ≡ a + b r mod n`,
and `f(x, 1)` depends on `r` only through `x + r / n`. Adding `n` to `r` therefore translates `x` by
`1`, and for each root of `X² - b X - a` in `ℤ/n` the integrals over `[0, 1)` add up to the integral
over `ℝ` of the positive part of the parabola `t ↦ (D - (2 n t - b)²) / (4 n)`, which is
`D ^ (3 / 2) / (6 n²)`.

The roots of `X² - b X - a` in `ℤ/n` are in bijection with the ideals of `ℤ[ω]`, `ω² = a + b ω`,
whose residue ring is `ℤ/n` (`QuadraticAlgebra.zmodRootEquivIdeal`), so the Dirichlet series is the
one that counts these ideals.

## Main results

* `TauCeti.HilbertModular.siegelDivisorSum_eq_mul_tsum_card_root`: the displayed formula, as an
  identity in `ℝ≥0∞`.

## References

* D. Zagier, *From quadratic functions to modular functions*, in: Number Theory in Progress,
  Vol. 2, de Gruyter (1999), 1147–1178.
* D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic
  field*, Enseign. Math. (2) **22** (1976), 55–95.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.HilbertModular

/-- The positive part of the parabola `t ↦ (D - (2 n t - β)²) / (4 n)` has integral
`D ^ (3 / 2) / (6 n²)`. For `n = 0` both sides are zero. -/
private theorem lintegral_ofReal_parabola (D n : ℕ) (β : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((D - (2 * n * t - β) ^ 2) / (4 * n)) =
      ENNReal.ofReal ((D : ℝ) ^ (3 / 2 : ℝ) / 6 / n ^ 2) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  -- the parabola has centre `m` and half-width `c`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, 2 * n * m = β := ⟨β / (2 * n), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨c, hc, hD⟩ : ∃ c : ℝ, 0 ≤ c ∧ 2 * n * c = √D :=
    ⟨√D / (2 * n), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have h (t : ℝ) : (D - (2 * n * t - β) ^ 2) / (4 * n) = n * (c ^ 2 - (t - m) ^ 2) := by
    rw [← Real.sq_sqrt D.cast_nonneg, ← hD, ← hm]
    field_simp
    ring
  simp_rw [h, lintegral_ofReal_mul_parabola m hc n.cast_nonneg]
  rw [Real.rpow_div_two_eq_sqrt _ D.cast_nonneg, ← hD, Real.rpow_ofNat]
  congr 1
  field_simp
  ring

/-- If the integral form `f` has discriminant `b² + 4 a`, then `b - f.b` is even, and its half `r`
satisfies `r² - b r - a = f.a * f.c`. -/
private theorem half_sub_of_discrim_eq {a b : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : f.discrim = QuadraticAlgebra.discr a b) :
    2 * ((b - f.b) / 2) = b - f.b ∧
      ((b - f.b) / 2) ^ 2 - b * ((b - f.b) / 2) - a = f.a * f.c := by
  -- `b` has the parity of `b² + 4 a`, the discriminant of `x² + b x y - a y²`
  have hb := (⟨1, b, -a⟩ : BinaryQuadraticForm ℤ).discrim_emod_two
  have hfb := f.discrim_emod_two
  rw [QuadraticAlgebra.discr_def] at hf
  rw [BinaryQuadraticForm.discrim_def, discrim] at hb hf hfb
  dsimp only at hb
  have h : 2 * ((b - f.b) / 2) = b - f.b := by omega
  refine ⟨h, mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_⟩
  linear_combination (2 * ((b - f.b) / 2) - b - f.b) * h + hf

/-- Let `D = b² + 4 a`. The integral forms of discriminant `D` with negative leading coefficient are
the forms `-n x² + (b - 2 r) x y - (r² - b r - a) / n y²`, for `n ≥ 1` and the integers `r` such
that `n` divides `r² - b r - a`. -/
private def rootEquivForm {a b : ℤ} {D : ℕ} (hab : QuadraticAlgebra.discr a b = D) :
    {p : ℕ+ × ℤ // (p.1 : ℤ) ∣ p.2 ^ 2 - b * p.2 - a} ≃
      {f : BinaryQuadraticForm ℤ // f.discrim = D ∧ f.a < 0} where
  toFun p := ⟨⟨-p.val.1, b - 2 * p.val.2, -((p.val.2 ^ 2 - b * p.val.2 - a) / p.val.1)⟩, by
    rw [BinaryQuadraticForm.discrim_def, discrim, ← hab, QuadraticAlgebra.discr_def]
    dsimp only
    linear_combination -4 * Int.mul_ediv_cancel' p.property, by simp⟩
  invFun f := ⟨(⟨f.val.a.natAbs, by have := f.property.2; omega⟩, (b - f.val.b) / 2), by
    simp [(half_sub_of_discrim_eq (f.property.1.trans hab.symm)).2]⟩
  left_inv p := Subtype.ext (Prod.ext (PNat.eq (by simp)) (by simp))
  right_inv f := by
    obtain ⟨h₁, h₂⟩ := half_sub_of_discrim_eq (f.property.1.trans hab.symm)
    have ha := f.property.2
    ext
    · simp [abs_of_neg ha]
    · simp [h₁]
    · simp [h₂, abs_of_neg ha, ha.ne]

/-- At `(x, 1)` the form attached to `(n, r)` by `rootEquivForm` takes the value
`(D - (2 n (x + r / n) - b)²) / (4 n)`, which depends on `r` only through `x + r / n`. -/
private theorem eval_rootEquivForm {a b : ℤ} {D : ℕ} (hab : QuadraticAlgebra.discr a b = D)
    (p : {p : ℕ+ × ℤ // (p.1 : ℤ) ∣ p.2 ^ 2 - b * p.2 - a}) (x : ℝ) :
    ((rootEquivForm hab p).val.map (Int.castRingHom ℝ)).eval x 1 =
      (D - (2 * p.val.1 * (x + p.val.2 / p.val.1) - b) ^ 2) / (4 * p.val.1) := by
  have hn : ((p.val.1 : ℕ) : ℝ) ≠ 0 := by simp
  rw [BinaryQuadraticForm.eval_eq_mul_add_sq_sub _ (by simp [rootEquivForm]),
    BinaryQuadraticForm.discrim_map, (rootEquivForm hab p).property.1]
  simp only [rootEquivForm, Equiv.coe_fn_mk, BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
    eq_intCast]
  push_cast
  field_simp
  ring

/-- Zagier's constant function, with the forms described by their leading coefficient `-n` and an
integer `r` which is a root of `X² - b X - a` modulo `n`. -/
private theorem siegelDivisorSum_eq_tsum {a b : ℤ} {D : ℕ}
    (hab : QuadraticAlgebra.discr a b = D) (hD : ¬ IsSquare D) (x : ℝ) :
    (siegelDivisorSum D : ℝ≥0∞) = ∑' n : ℕ+, ∑' r : ℤ,
      (if (r : ZMod n) * r = a • 1 + b • (r : ZMod n) then 1 else 0) *
        ENNReal.ofReal ((D - (2 * n * (x + r / n) - b) ^ 2) / (4 * n)) := by
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := by
    have := QuadraticAlgebra.discr_emod_four_eq_zero_or_one a b
    omega
  have h := hasSum_max_zero_eval hD hD4 x
  rw [← ENNReal.ofReal_natCast, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) h.summable,
    ← (rootEquivForm hab).tsum_eq, ← tsum_prod, ← tsum_subtype_eq_of_support_subset
      (s := {p : ℕ+ × ℤ | (p.1 : ℤ) ∣ p.2 ^ 2 - b * p.2 - a})]
  · refine tsum_congr fun p ↦ ?_
    rw [eval_rootEquivForm, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max,
      ite_eq_left (QuadraticAlgebra.intCast_mul_self_eq_iff_dvd.2 p.property), one_mul]
  · refine Function.support_subset_iff'.2 fun p hp ↦ ?_
    rw [ite_eq_right fun h ↦ hp (QuadraticAlgebra.intCast_mul_self_eq_iff_dvd.1 h), zero_mul]

/-- **Siegel's divisor sum is a value of a Dirichlet series.** Let `D = b² + 4 a` be a natural
number which is not a square, and let `N(n)` be the number of roots of `X² - b X - a` in `ℤ/n`. Then
`siegelDivisorSum D = D ^ (3 / 2) / 6 * ∑ N(n) / n²`, the sum running over `n ≥ 1`.

The hypothesis on `D` cannot be dropped: for `a = 0` and `b = 1`, so `D = 1`, the left side is `0`
and the right side is positive. -/
theorem siegelDivisorSum_eq_mul_tsum_card_root {a b : ℤ} {D : ℕ}
    (hab : QuadraticAlgebra.discr a b = D) (hD : ¬ IsSquare D) :
    (siegelDivisorSum D : ℝ≥0∞) = ENNReal.ofReal ((D : ℝ) ^ (3 / 2 : ℝ) / 6) *
      ∑' n : ℕ+, (Nat.card {u : ZMod n // u * u = a • 1 + b • u} : ℝ≥0∞) *
        ((n : ℕ) : ℝ≥0∞)⁻¹ ^ 2 := by
  -- integrate the constant over `[0, 1)`, one leading coefficient `-n` at a time
  have h1 : (siegelDivisorSum D : ℝ≥0∞) =
      ∫⁻ _ in Ico (0 : ℝ) 1, (siegelDivisorSum D : ℝ≥0∞) := by simp
  rw [h1, lintegral_congr (siegelDivisorSum_eq_tsum hab hD), lintegral_tsum fun n ↦ by fun_prop,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  -- unfold the integral over `[0, 1)` along the residue classes modulo `n`
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by simp
  have hr (r : ℤ) : r • (1 / (n : ℝ)) = r / n := by rw [zsmul_eq_mul, mul_one_div]
  have h := sum_lintegral_eq_setLIntegral_Ico_tsum_add_zsmul (n := n) (θ := 1 / n) (by positivity)
    0 (F := fun u t ↦ (if u * u = a • 1 + b • u then 1 else 0) *
      ENNReal.ofReal ((D - (2 * n * t - b) ^ 2) / (4 * n))) fun u ↦ by fun_prop
  simp only [hr, zero_add, mul_one_div_cancel hn] at h
  rw [← h]
  simp (disch := fun_prop) only [lintegral_const_mul, lintegral_ofReal_parabola]
  rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.inv_pow]
  ring

end TauCeti.HilbertModular
