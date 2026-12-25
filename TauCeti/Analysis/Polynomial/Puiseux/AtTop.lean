/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Puiseux branches at infinity

A monic polynomial `Q(t, Y)` over `ℂ[t]` that is separable for all large `|t|` splits, for real
`t → ∞`, into linear factors `Y - t ^ D u_i(t ^ (-1 / N))`, where the `u_i` are analytic at `0`
(`Polynomial.Monic.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`). This is the local Puiseux theorem
`TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow` applied at `s = 1 / t` to the
polynomial with roots scaled by `s ^ D`, which is monic with polynomial coefficients in `s`.

## Main results

* `Polynomial.Monic.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`: Puiseux branches at infinity.
-/

public section

open Metric Polynomial Set

namespace TauCeti

/-- **Puiseux branches at infinity.** Let `Q(t, Y)` be monic in `Y` with coefficients in `ℂ[t]`,
and separable in `Y` at every `t` with `|t| > R`. Then there are `N ≠ 0`, `D`, a threshold `T`
and functions `u_i`, analytic at `0`, such that for every real `t > T` the specialization
`Q(t, Y)` is the product of the linear factors `Y - t ^ D u_i(t ^ (-1 / N))`. -/
theorem _root_.Polynomial.Monic.exists_map_evalRingHom_eq_prod_X_sub_C_atTop {Q : ℂ[X][X]}
    (hQ : Q.Monic) {R : ℝ} (hsep : ∀ t : ℂ, R < ‖t‖ → (Q.map (evalRingHom t)).Separable) :
    ∃ (N D : ℕ) (T : ℝ) (u : Fin Q.natDegree → ℂ → ℂ), N ≠ 0 ∧ (∀ i, AnalyticAt ℂ (u i) 0) ∧
      ∀ t : ℝ, T < t → Q.map (evalRingHom (t : ℂ)) =
        ∏ i, (X - C ((t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)))) := by
  obtain ⟨D, F, hmonic, hdeg, hscale⟩ :=
    hQ.exists_map_evalRingHom_eq_scaleRoots_map_evalRingHom_inv
  -- Apply the local Puiseux theorem to `F` at `s = 0`.
  set R₀ := (max R 0 + 1)⁻¹
  have hR₀ : 0 < R₀ := inv_pos.mpr (by positivity)
  have hF : ∀ k < Q.natDegree,
      AnalyticOnNhd ℂ (fun y ↦ (F.map (evalRingHom y)).coeff k) (ball 0 R₀) := fun k _ y _ ↦ by
    simpa only [coeff_map, coe_evalRingHom] using
      AnalyticOnNhd.eval_polynomial (F.coeff k) y (mem_univ y)
  have hsepF : ∀ y ∈ ball (0 : ℂ) R₀, y ≠ 0 → (F.map (evalRingHom y)).Separable := by
    intro y hy hy0
    rw [hscale y hy0]
    refine (hsep y⁻¹ ?_).scaleRoots (hy0.isUnit.pow D)
    rw [mem_ball_zero_iff] at hy
    rw [norm_inv]
    calc R < max R 0 + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
      _ = R₀⁻¹ := (inv_inv _).symm
      _ < ‖y‖⁻¹ := inv_strictAnti₀ (norm_pos_iff.mpr hy0) hy
  set N := Q.natDegree.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  set R' := min R₀ 1
  have hR' : 0 < R' := lt_min hR₀ one_pos
  have hR'le : R' ^ N ≤ R₀ :=
    (pow_le_of_le_one hR'.le (min_le_right _ _) hN).trans (min_le_left _ _)
  obtain ⟨u, hu, hfac, -⟩ := TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow
    (F := fun y ↦ F.map (evalRingHom y)) (c := 0) hF (fun y _ ↦ hmonic.map _)
    (fun y _ ↦ (hmonic.natDegree_map _).trans hdeg) hsepF hN hR'le dvd_rfl
  refine ⟨N, D, (R' ^ N)⁻¹, u, hN, fun i ↦ hu i 0 (mem_ball_self hR'), fun t ht ↦ ?_⟩
  -- Substitute `s = t⁻¹ = ζ ^ N` with `ζ = t ^ (-1 / N)` and undo the scaling of the roots.
  have ht0 : 0 < t := (inv_pos.mpr (pow_pos hR' N)).trans ht
  have hζball : ((t ^ (-(N : ℝ)⁻¹) : ℝ) : ℂ) ∈ ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, Complex.norm_real]
    exact mem_ball_zero_iff.mp (Real.rpow_neg_inv_natCast_mem_ball hR' hN ht)
  have hpow : (((t ^ (-(N : ℝ)⁻¹) : ℝ) : ℂ)) ^ N = (t : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.rpow_neg ht0.le, inv_pow, Real.rpow_inv_natCast_pow ht0.le hN,
      Complex.ofReal_inv]
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h := hfac _ hζball
  rw [zero_add, hpow, hscale _ (inv_ne_zero ht0'), inv_inv] at h
  have h2 := congrArg (fun p ↦ p.scaleRoots ((t : ℂ) ^ D)) h
  simp only [← scaleRoots_mul, ← mul_pow, inv_mul_cancel₀ ht0', one_pow, scaleRoots_one,
    prod_scaleRoots, X_sub_C_scaleRoots] at h2
  exact h2.trans (Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm])

end TauCeti
