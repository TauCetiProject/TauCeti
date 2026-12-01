/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Horizontal
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.VerticalDecay
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour

/-!
# Dirichlet L-function bounds on subtracted Perron contours

At a height separated from the absolute ordinates of the nontrivial zeros, the horizontal
half-interval Perron integral is bounded independently of the left endpoint. On the left
vertical edge the integral tends to zero as the abscissa runs through negative half-integers.
Subtracting the endpoint powers before estimation lets both results use only logarithmic
control of the logarithmic derivative on the far left.

For the contour method see D. Koukoulopoulos, *The Distribution of Prime Numbers*, proof of
Theorem 5.1 and Lemma 11.4.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

/-- At height `t`, separation of order `η / log (q (|t| + 2))` from the absolute ordinates of
nontrivial zeros controls the horizontal half-interval Perron integral. Its bound is
`Cη x log²(q (|t| + 2)) / |t|`, uniformly in the conductor, the primitive nonprincipal
character, the sign of `t`, and the left endpoint. The entire horizontal ray up to the
Perron abscissa is zero-free. The integral is parametrized by the real part. -/
theorem exists_norm_integral_logDeriv_LFunction_subtractedPerron_horizontal_le
    {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ {x a t : ℝ}, 4 ≤ x → a ≤ 1 + (Real.log x)⁻¹ →
        1 / 2 ≤ |t| →
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        η / Real.log (q * (|t| + 2)) ≤ |(|t| - |ρ.im|)|) →
      (∀ σ ≤ 1 + (Real.log x)⁻¹, χ.LFunction (σ + t * I) ≠ 0) ∧
      ‖∫ σ in a..(1 + (Real.log x)⁻¹), -logDeriv χ.LFunction (σ + t * I) *
        (((x : ℂ) ^ ((σ : ℂ) + t * I) - ((x / 2 : ℝ) : ℂ) ^ ((σ : ℂ) + t * I)) /
          ((σ : ℂ) + t * I))‖ ≤ C * x * Real.log (q * (|t| + 2)) ^ 2 / |t| := by
  obtain ⟨A, hA, hnear⟩ := exists_norm_logDeriv_LFunction_le_of_ordinate_separation
  obtain ⟨B, hB, hfar⟩ := exists_norm_logDeriv_LFunction_le_on_left_edges
  refine ⟨12 * Real.exp 1 * (A * (6 + η⁻¹) + 6 * B), by positivity, ?_⟩
  intro q _ χ hp hn x a t hx ha ht hsep
  let L := Real.log (q * (|t| + 2))
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hL : 1 / 2 ≤ L := (Real.one_half_le_log_add_two (abs_nonneg t)).trans
    (Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hq))
  have hL₀ : 0 < L := (half_pos one_pos).trans_le hL
  -- Take a single separation valid in the strip and below the absolute ordinate.
  let δ := (2 + L / η)⁻¹
  have hδt : δ ≤ |t| := (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    (le_add_of_nonneg_right (by positivity : 0 ≤ L / η))).trans (by simpa using ht)
  have hδη : δ ≤ η / L := by
    rw [← inv_div]
    exact inv_anti₀ (div_pos hL₀ hη) (le_add_of_nonneg_left (by norm_num))
  have hc : 1 + (Real.log x)⁻¹ ≤ 2 := by
    linarith [inv_le_one_of_one_le₀ (Real.one_lt_log_of_three_le (by linarith : 3 ≤ x)).le]
  have hN (σ : ℝ) (hσ₁ : -1 ≤ σ) (hσ₂ : σ ≤ 1 + (Real.log x)⁻¹) :
      χ.LFunction (σ + t * I) ≠ 0 ∧ ‖logDeriv χ.LFunction (σ + t * I)‖ ≤
        A * (1 + δ⁻¹) * L := by
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add] using hnear χ hp hn (s := σ + t * I)
        (by simpa) (by simpa using hσ₂.trans hc) (inv_pos.mpr (by positivity))
        (by simpa only [add_im, ofReal_im, mul_I_im, zero_add, ofReal_re] using hδt)
        (fun ρ h₁ h₂ h₃ ↦ by
          simpa only [add_im, ofReal_im, mul_I_im, zero_add, ofReal_re] using
            hδη.trans (hsep ρ h₁ h₂ h₃))
  have hF (σ : ℝ) (hσ : σ < -1) := hfar hp hn ((σ : ℂ) + t * I)
    (by simpa using hσ.le) (Or.inr (by simpa using ht))
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · rcases le_or_gt (-1) σ with hs | hs
    · exact (hN σ hs hσ).1
    · exact (hF σ hs).1
  · have hEdge := norm_integral_subtracted_perron_horizontal_le_of_log_bound
      (f := fun s ↦ -logDeriv χ.LFunction s) (t := t) hx ha
        (abs_pos.mp (by linarith)) hq hB.le
        (fun σ hσ hs ↦ by simpa only [norm_neg] using (hN σ hs hσ.2).2)
        (fun σ _ hs ↦ by simpa only [norm_neg] using (hF σ hs).2)
    refine hEdge.trans ?_
    have h1 : 1 + δ⁻¹ ≤ (6 + η⁻¹) * L := by
      simp only [δ, inv_inv, div_eq_mul_inv]
      linarith
    have h2 : 1 + L ≤ 6 * L ^ 2 := by nlinarith
    calc
      _ ≤ 12 * Real.exp 1 * (A * ((6 + η⁻¹) * L) * L + B * (6 * L ^ 2)) * x / |t| := by
        gcongr
      _ = _ := by dsimp only [L]; ring

end TauCeti

namespace DirichletCharacter

open TauCeti

/-- The subtracted Perron integral of `−L′/L` vanishes in the limit along left edges at
`−n−3/2`. Both cutoffs must exceed one, but need not be ordered, and the ordinate segment is
arbitrary and fixed. The integral is parametrized by the imaginary part. -/
theorem tendsto_integral_logDeriv_LFunction_subtractedPerron_left {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    {a b u v : ℝ} (ha : 1 < a) (hb : 1 < b) :
    let c (n : ℕ) : ℝ := -(n : ℝ) - 3 / 2
    Tendsto (fun n ↦ ∫ t in u..v, -logDeriv χ.LFunction ((c n : ℂ) + t * I) *
      (((b : ℂ) ^ ((c n : ℂ) + t * I) - (a : ℂ) ^ ((c n : ℂ) + t * I)) /
        ((c n : ℂ) + t * I))) atTop (𝓝 0) := by
  intro c
  obtain ⟨B, _, hfar⟩ := exists_norm_logDeriv_LFunction_le_on_left_edges
  apply tendsto_integral_subtractedPerron_vertical_of_log_bound
    (c := c) (g := fun s ↦ -logDeriv χ.LFunction s) (C := B) (q := (q : ℝ)) ha hb
  · simpa only [c, Function.comp_def, neg_add_rev, sub_eq_add_neg, add_comm] using
      tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right _ (3 / 2 : ℝ) tendsto_natCast_atTop_atTop)
  · refine .of_forall fun n t _ ↦ ?_
    have hre : ((c n : ℂ) + t * I).re = c n := by simp
    have hleft : c n ≤ -1 := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hhalf : ∃ j : ℤ, ((c n : ℂ) + t * I).re = (j : ℝ) - 1 / 2 := by
      refine ⟨-(n : ℤ) - 1, ?_⟩
      simp only [hre, c, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      ring
    simpa only [norm_neg] using (hfar hp hn _ (by simpa only [hre] using hleft) (Or.inl hhalf)).2

end DirichletCharacter
