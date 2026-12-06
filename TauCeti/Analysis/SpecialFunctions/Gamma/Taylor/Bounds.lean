/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Gauss.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues

/-!
# Taylor lower bounds for `log Γ` at `1`

Near `1`, `log Γ(1 + t) = -γ t + ζ(2) t² / 2 + O(t³)` with `ζ(2) = π² / 6 = ψ′(1)`. This file
proves explicit one-sided versions of this expansion on the real axis: a third-order lower bound
to the right of `1` and a second-order lower bound to the left of `1`. Both follow by integrating
twice from `1`, using that `ψ′` decreases on `(0, ∞)` and the Lipschitz bound
`ψ′(1) - ψ′(1 + s) ≤ (1 + π² / 6) s`, which comes from Gauss' series `ψ′(x) = ∑ₙ 1 / (x + n)²`.

## Main results

* `Real.deriv_digamma_one_sub_deriv_digamma_one_add_le`:
  `ψ′(1) - ψ′(1 + s) ≤ (1 + π² / 6) s` for `s ≥ 0`.
* `Real.log_Gamma_one_add_ge`: `-γ t + π² t² / 12 - 4 t³ / 9 ≤ log Γ(1 + t)` for `t ≥ 0`.
* `Real.log_Gamma_one_sub_ge`: `γ r + π² r² / 12 ≤ log Γ(1 - r)` for `0 ≤ r < 1`.

Adapted from `DLMF/Gamma/Inequalities.lean` in
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).
-/

public section

open Set
open scoped Real

namespace Real

/-- A Lipschitz bound for `ψ′` to the right of `1`: `ψ′(1) - ψ′(1 + s) ≤ (1 + π² / 6) s` for
`s ≥ 0`. -/
theorem deriv_digamma_one_sub_deriv_digamma_one_add_le {s : ℝ} (hs : 0 ≤ s) :
    deriv digamma 1 - deriv digamma (1 + s) ≤ (1 + π ^ 2 / 6) * s := by
  have hreg {z : ℝ} (hz : 0 < z) : ∀ m : ℕ, z ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  have hζ := hasSum_deriv_digamma (hreg one_pos)
  rw [deriv_digamma_one] at hζ
  have hg : HasSum (fun n : ℕ ↦ s * (1 / ((1 : ℝ) + n) ^ 2 + if n = 0 then 1 else 0))
      ((1 + π ^ 2 / 6) * s) := by
    rw [mul_comm, add_comm 1]
    exact (hζ.add (hasSum_ite_eq 0 (1 : ℝ))).mul_left s
  refine hasSum_le (fun n ↦ ?_) ((hasSum_deriv_digamma (hreg one_pos)).sub
    (hasSum_deriv_digamma (hreg (by linarith)))) hg
  -- With `a = 1 + n`: `a⁻² - (a + s)⁻² = s (2a + s) / (a² (a + s)²) ≤ 2 s / a³`.
  have ha : (1 : ℝ) ≤ 1 + n := by linarith [n.cast_nonneg (α := ℝ)]
  have key : 1 / ((1 : ℝ) + n) ^ 2 - 1 / (1 + s + n) ^ 2 ≤ 2 * s / (1 + n) ^ 3 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h0 : 0 ≤ s * (1 + n) ^ 2 * (s * (1 + n) + 2 * s ^ 2 + 3 * s * (1 + n)) := by positivity
    nlinarith
  refine key.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
    linarith
  · have h2 : (2 : ℝ) ≤ 1 + n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hn.ne', ite_false, add_zero]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [mul_nonneg hs (sq_nonneg ((1 : ℝ) + n))]

/-- Third-order Taylor lower bound for `log Γ` to the right of `1`:
`-γ t + π² t² / 12 - 4 t³ / 9 ≤ log Γ(1 + t)` for `t ≥ 0`. -/
theorem log_Gamma_one_add_ge {t : ℝ} (ht : 0 ≤ t) :
    -eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3 ≤
      log (Gamma (1 + t)) := by
  have hreg {s : ℝ} (hs : 0 ≤ s) : ∀ m : ℕ, 1 + s ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  -- `g` is the derivative of the difference `h` of both sides; `g' ≥ 0` by the Lipschitz bound.
  set g : ℝ → ℝ := fun s ↦ digamma (1 + s) + eulerMascheroniConstant - π ^ 2 / 6 * s +
    4 / 3 * s ^ 2
  have hgd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt g (deriv digamma (1 + s) - π ^ 2 / 6 + 8 / 3 * s) s := by
    have h1 := (differentiableAt_digamma (hreg hs)).hasDerivAt.comp_const_add 1 s
    have h2 := ((h1.add_const eulerMascheroniConstant).sub
      ((hasDerivAt_id s).const_mul (π ^ 2 / 6))).add (((hasDerivAt_id s).pow 2).const_mul (4 / 3))
    exact h2.congr_deriv (by simp; ring)
  have hgmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hgd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have := deriv_digamma_one_sub_deriv_digamma_one_add_le (le_of_lt hs)
    rw [deriv_digamma_one] at this
    have hπ : π ^ 2 / 6 ≤ 5 / 3 := by nlinarith [pi_lt_d2, pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hπ (le_of_lt hs)]
  have hg0 : g 0 = 0 := by simp [g, digamma_one]
  set h : ℝ → ℝ := fun s ↦ log (Gamma (1 + s)) -
    (-eulerMascheroniConstant * s + π ^ 2 / 6 * s ^ 2 / 2 - 4 / 9 * s ^ 3)
  have hhd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt h (g s) s := by
    have h1 := (hasDerivAt_log_Gamma (hreg hs)).comp_const_add 1 s
    have h2 := h1.sub ((((hasDerivAt_id s).const_mul (-eulerMascheroniConstant)).add
      (((hasDerivAt_id s).pow 2).const_mul (π ^ 2 / 6) |>.div_const 2)).sub
      (((hasDerivAt_id s).pow 3).const_mul (4 / 9)))
    exact h2.congr_deriv (by simp [g]; ring)
  have hhmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hhd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs ↦ hg0 ▸ hgmono (mem_Ici.2 le_rfl) (interior_subset hs) (interior_subset hs)
  have := hhmono (mem_Ici.2 le_rfl) ht ht
  simpa [h] using this

/-- Second-order Taylor lower bound for `log Γ` to the left of `1`:
`γ r + π² r² / 12 ≤ log Γ(1 - r)` for `0 ≤ r < 1`. -/
theorem log_Gamma_one_sub_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    eulerMascheroniConstant * r + π ^ 2 / 6 * r ^ 2 / 2 ≤ log (Gamma (1 - r)) := by
  have hreg {s : ℝ} (hs : s < 1) : ∀ m : ℕ, 1 - s ≠ -(m : ℝ) := fun m h ↦ by
    linarith [m.cast_nonneg (α := ℝ)]
  -- `k₁` is the derivative of the difference `k` of both sides; `k₁' ≥ 0` as `ψ′` decreases.
  set k₁ : ℝ → ℝ := fun s ↦ -digamma (1 - s) - eulerMascheroniConstant - π ^ 2 / 6 * s
  have hk₁d (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivAt k₁ (deriv digamma (1 - s) - π ^ 2 / 6) s := by
    have h1 := (differentiableAt_digamma (hreg hs.2)).hasDerivAt.comp_const_sub 1 s
    have h2 := (h1.neg.sub_const eulerMascheroniConstant).sub
      ((hasDerivAt_id s).const_mul (π ^ 2 / 6))
    exact h2.congr_deriv (by simp)
  have hk₁mono : MonotoneOn k₁ (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hk₁d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk₁d s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ico] at hs
    have := antitoneOn_deriv_digamma (mem_Ioi.2 (by linarith [hs.2])) (mem_Ioi.2 one_pos)
      (by linarith [hs.1] : 1 - s ≤ 1)
    rw [deriv_digamma_one] at this
    linarith
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hk₁0 : k₁ 0 = 0 := by simp [k₁, digamma_one]
  set k : ℝ → ℝ := fun s ↦ log (Gamma (1 - s)) -
    (eulerMascheroniConstant * s + π ^ 2 / 6 * s ^ 2 / 2)
  have hkd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivAt k (k₁ s) s := by
    have h1 := (hasDerivAt_log_Gamma (hreg hs.2)).comp_const_sub 1 s
    have h2 := h1.sub (((hasDerivAt_id s).const_mul eulerMascheroniConstant).add
      (((hasDerivAt_id s).pow 2).const_mul (π ^ 2 / 6) |>.div_const 2))
    exact h2.congr_deriv (by simp [k₁]; ring)
  have hkmono : MonotoneOn k (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hkd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hkd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs ↦ hk₁0 ▸ hk₁mono h0 (interior_subset hs) (interior_subset hs).1
  have := hkmono h0 ⟨hr0, hr1⟩ hr0
  simpa [k] using this

end Real
