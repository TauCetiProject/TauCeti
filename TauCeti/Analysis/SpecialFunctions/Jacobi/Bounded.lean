/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Jacobi.Bounds

/-!
# Bounded Jacobi functions

For real `α ≥ -1/2` and real `β` with `ρ = α + β + 1 ≥ 0`, the Jacobi function `φ_λ^{(α,β)}` is
bounded on `ℝ` exactly when `|Im λ| ≤ ρ` (`Complex.bddAbove_jacobiFunction_iff`). In particular
this holds for `α ≥ β ≥ -1/2`, the parameters of the spherical functions of the rank-one
Riemannian symmetric spaces of noncompact type, where the bounded spherical functions are those
with spectral parameter in the strip `|Im λ| ≤ ρ`.

Since `φ_{-λ} = φ_λ` it suffices to treat `Im λ ≤ 0`. On the real line `|φ_λ| ≤ 1` is the energy
bound `Complex.norm_jacobiFunction_le_one`. For `Im λ < 0` the asymptotics
`φ_λ(t) e^{(ρ - iλ) t} → c(λ)` as `t → ∞` (`Complex.tendsto_jacobiFunction_mul_exp`) give
`|φ_λ(t)| = |φ_λ(t) e^{(ρ - iλ) t}| e^{-(ρ + Im λ) t}`. If `-Im λ ≤ ρ`, the second factor is at most
`1` for `t ≥ 0` and the first is bounded, being continuous with a limit at infinity. If
`-Im λ > ρ`, the Harish-Chandra `c`-function does not vanish
(`TauCeti.cFunction_ne_zero_of_im_lt`), so a bound on `φ_λ` would force the limit `c(λ)` to be
`0`. The evenness `φ_λ(-t) = φ_λ(t)` covers negative `t`.

## Main results

* `Complex.bddAbove_jacobiFunction_iff`: `φ_λ` is bounded on `ℝ` if and only if `|Im λ| ≤ ρ`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.4.6, pp. 348–350.
* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.

The proof is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVK/RankOne/JacobiEstimates.lean` (`bddAbove_jacobiFunction_iff`).
-/

public section

open Filter Set TauCeti
open scoped Topology

namespace Complex

/-- The modulus of `φ_λ(t) e^{(ρ - iλ) t}`, with `ρ = α + β + 1`, is `|φ_λ(t)| e^{(ρ + Im λ) t}`. -/
private theorem norm_jacobiFunction_mul_exp (α β : ℝ) (lam : ℂ) (t : ℝ) :
    ‖jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t)‖ =
      ‖jacobiFunction α β lam t‖ * Real.exp ((α + β + 1 + lam.im) * t) := by
  rw [norm_mul, norm_exp]
  congr 2
  simp

/-- For `Im λ < 0` and `-Im λ ≤ ρ`, the Jacobi function `φ_λ` is bounded on `ℝ`. -/
private theorem bddAbove_jacobiFunction_of_im_neg {α β : ℝ} {lam : ℂ} (hneg : lam.im < 0)
    (h : -lam.im ≤ α + β + 1) : BddAbove (range fun t : ℝ => ‖jacobiFunction α β lam t‖) := by
  -- `q t = φ_λ(t) e^{(ρ - iλ) t}` is bounded on `[0, ∞)`, and `|φ_λ(t)| ≤ |q t|` there.
  set q := fun t : ℝ => jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t) with hq_def
  have hqc : Continuous q :=
    ((continuous_jacobiFunction α β).comp (continuous_const.prodMk continuous_id)).mul
      (by fun_prop)
  obtain ⟨s, hs, hsb⟩ :=
    Metric.exists_isBounded_image_of_tendsto (tendsto_jacobiFunction_mul_exp α β lam hneg)
  obtain ⟨R, hR⟩ := mem_atTop_sets.mp hs
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := 0) (b := R)).image hqc).isBounded.union
    hsb).exists_norm_le
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  wlog ht : 0 ≤ t generalizing t
  · simpa only [jacobiFunction_neg] using this (-t) (by linarith)
  have hφq : ‖jacobiFunction α β lam t‖ ≤ ‖q t‖ := by
    rw [hq_def, norm_jacobiFunction_mul_exp]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith) ht))
  refine hφq.trans (hC _ ?_)
  rcases le_total t R with htR | hRt
  · exact .inl (mem_image_of_mem q ⟨ht, htR⟩)
  · exact .inr (mem_image_of_mem q (hR t hRt))

/-- **Bounded Jacobi functions**: for real `α ≥ -1/2` and real `β` with `ρ = α + β + 1 ≥ 0`, the
Jacobi function `φ_λ` is bounded on `ℝ` if and only if `|Im λ| ≤ ρ`. -/
theorem bddAbove_jacobiFunction_iff {α β : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1) (lam : ℂ) :
    BddAbove (range fun t : ℝ => ‖jacobiFunction α β lam t‖) ↔ |lam.im| ≤ α + β + 1 := by
  wlog hIm : lam.im ≤ 0 generalizing lam
  · simpa only [jacobiFunction_neg_spectral, neg_im, abs_neg] using
      this (-lam) (by rw [neg_im]; linarith)
  rcases hIm.lt_or_eq with hneg | hzero
  swap
  · -- On the real line the energy bound applies.
    have hreal : lam = (lam.re : ℂ) := Complex.ext (by simp) (by simp [hzero])
    refine iff_of_true ⟨1, ?_⟩ (by simpa [hzero] using hρ)
    rintro _ ⟨t, rfl⟩
    rw [hreal]
    exact norm_jacobiFunction_le_one hα hρ lam.re t
  rw [abs_of_neg hneg]
  refine ⟨fun ⟨C, hC⟩ => ?_, bddAbove_jacobiFunction_of_im_neg hneg⟩
  -- A bound `C` on `φ_λ` gives `|φ_λ(t) e^{(ρ - iλ) t}| ≤ C e^{(ρ + Im λ) t} → 0` if
  -- `-Im λ > ρ`, so the limit `c(λ)` would be `0`.
  by_contra! hbad
  have hdecay : Tendsto (fun t : ℝ => C * Real.exp ((α + β + 1 + lam.im) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : α + β + 1 + lam.im < 0))).const_mul C
  have hq0 : Tendsto (fun t : ℝ => jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t))
      atTop (𝓝 0) := squeeze_zero_norm (fun t => by
    rw [norm_jacobiFunction_mul_exp]
    exact mul_le_mul_of_nonneg_right (hC (mem_range_self t)) (Real.exp_nonneg _)) hdecay
  refine cFunction_ne_zero_of_im_lt (by rw [ofReal_re]; linarith) ?_
    (tendsto_nhds_unique (tendsto_jacobiFunction_mul_exp α β lam hneg) hq0)
  have hre : ((α : ℂ) + β + 1).re = α + β + 1 := by simp
  rw [hre, abs_of_nonneg hρ]
  linarith

end Complex
