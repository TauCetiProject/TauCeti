/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.RealCutoff
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt

/-!
# Sharp prime-power sums for nonprincipal characters under GRH

Shift the truncated Perron integral for `-L'/L` to `Re s = σ + δ` inside a zero-free box.
The logarithmic derivative costs one logarithm at a fixed distance from the boundary.
The integral of the absolute Perron kernel costs another. This permits the full height
`T = x` without smoothing, including for imprimitive characters and prime-power cutoffs.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §§17–20, for Perron inversion
  and the application of zero-free regions to primes in progressions.
* `TauCeti.exists_norm_logDeriv_LFunction_le_of_zeroFree_box` supplies the finite-height
  analytic bound. The vertical integral uses the logarithmic estimate in
  `TauCeti.norm_intervalIntegral_vertical_le`.
-/

public section

open Asymptotics Filter Finset TauCeti
open scoped ArithmeticFunction.vonMangoldt

namespace DirichletCharacter

/-- A zero-free box of height `2x` for a nonprincipal character gives a uniform bound
for its sharp von Mangoldt sum. Only the distance `δ` to the boundary enters the constant.
In particular the modulus may grow with the cutoff up to `2x`. -/
theorem exists_norm_sum_mul_vonMangoldt_le_of_zeroFree_box {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {x σ : ℝ}, 3 ≤ x → (q : ℝ) ≤ 2 * x → 1 / 2 ≤ σ → σ + δ ≤ 1 →
        (∀ z : ℂ, σ < z.re → |z.im| ≤ 2 * x → χ.LFunction z ≠ 0) →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ C * x ^ (σ + δ) * Real.log x ^ 2 := by
  obtain ⟨A, hA, hp⟩ := exists_norm_sum_Ioc_floor_le_of_eq_LSeries_of_differentiableAt
  obtain ⟨B, hB, hb⟩ := exists_norm_logDeriv_LFunction_le_of_zeroFree_box
  let D := B * (1 + 1 / δ ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨A + (8 + 4 * Real.exp 1) * D * 2, by positivity, ?_⟩
  intro q _ χ hχ x σ hx hq hσ hσδ hzero
  have hx₀ : 0 < x := by linarith
  have he (s : ℂ) (hs : 1 < s.re) :
      LSeries (fun n ↦ χ n * (Λ n : ℂ)) s = (-logDeriv χ.LFunction) s := by
    rw [Pi.neg_apply, χ.logDeriv_LFunction_eq_neg_LSeries hs, neg_neg]
    simp only [Pi.mul_def]
  have hlog : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx₀.ne', two_mul]
    exact add_le_add_left (Real.log_le_log two_pos (by linarith)) _
  have hF (s : ℂ) (hs : σ + δ ≤ s.re) (hi : |s.im| ≤ x) :
      DifferentiableAt ℂ (-logDeriv χ.LFunction) s ∧
        ‖(-logDeriv χ.LFunction) s‖ ≤ D * (2 * Real.log x) := by
    have hn := hzero s (by linarith) (by linarith)
    refine ⟨((χ.analyticAt_LFunction (.inr hχ)).logDeriv hn).differentiableAt.neg, ?_⟩
    rw [Pi.neg_apply, norm_neg]
    exact (hb χ hχ hq hσ hδ hzero hs (by linarith)).trans (mul_le_mul_of_nonneg_left hlog hD.le)
  have hpow := Real.one_le_rpow (show 1 ≤ x by linarith) (show 0 ≤ σ + δ by linarith)
  refine (hp _ (fun n _ ↦ χ.norm_mul_vonMangoldt_le n) (-logDeriv χ.LFunction)
    he hx (by linarith) hσδ hF).trans ?_
  linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ A * Real.log x ^ 2 by positivity)]

/-- For a nonprincipal character, GRH gives a square-root bound with an arbitrary
positive exponent loss for the sharp twisted von Mangoldt sum. -/
theorem isBigO_sum_mul_vonMangoldt_of_dirichletGRH {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (h : DirichletGRH χ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) =O[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd : 1 / 2 + δ < 1 / 2 + ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C, _, hC⟩ := exists_norm_sum_mul_vonMangoldt_le_of_zeroFree_box hδ
  refine IsBigO.trans (IsBigO.of_bound C ?_)
    (TauCeti.Real.isLittleO_rpow_mul_log_pow_rpow_atTop hd 2).isBigO
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (q : ℝ)] with x hx hq
  have : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ (1 / 2 + δ) * Real.log x ^ 2),
    ← mul_assoc]
  exact hC χ hχ hx (by linarith) le_rfl
    (by linarith [show δ ≤ 1 / 2 from min_le_right _ _])
    (fun z hz _ ↦ (χ.dirichletGRH_iff_LFunction_ne_zero.mp h) z hz (.inl hχ))

end DirichletCharacter
