/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian bounds for the heat kernel and its derivatives

On a finite-dimensional real inner product space `E` of dimension `n`, the heat kernel
`K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))` is controlled by the heat kernel at a later time:
trading time for decay absorbs polynomial weights and translations. This file records the bounds
used to differentiate heat convolutions under the integral sign:

* the comparison `K_s ≤ (s' / s)^(n/2) K_{s'}` for `0 < s ≤ s'`;
* translations: `K_t(z + h) ≤ 2^(n/2) exp(‖h‖² / (4t)) K_{2t}(z)`;
* polynomial weights: `(1 + ‖x‖)^m K_t(x) ≤ C K_{2t}(x)` for some `C > 0`, and, for `α ≥ 0`,
  `‖x‖^α K_t(x) ≤ C t^(α / 2) K_{2t}(x)` with `C` independent of `t > 0`;
* the sharp Gaussian bounds of orders zero and one,
  `K_t(x) ≤ (4π)^(-n/2) t^(-n/2) exp(-‖x‖² / (8t))` and
  `‖∇K_t(x)‖ ≤ (4π)^(-n/2) e^(-1/2) t^(-(n+1)/2) exp(-‖x‖² / (8t))`, whose constants are the
  least possible: the first bound is attained at `x = 0`, the second where `‖x‖ = 2√t`;
* derivatives of every order, against every polynomial weight:
  `(1 + ‖x‖)^p ‖D^k K_t(x)‖ ≤ C K_{2t}(x)` for some `C > 0`, so that each derivative is
  integrable and is dominated, uniformly on translates of any bounded radius, by an integrable
  function.

The derivative bound comes from Mathlib's Faà di Bruno estimate
`norm_iteratedFDeriv_comp_le` for `exp ∘ (-‖·‖² / (4t))`, together with the temperate growth of
`‖·‖²`.

## Main declarations

* `TauCeti.heatKernel_le_mul_heatKernel`: comparison of heat kernels at two times.
* `TauCeti.heatKernel_eq_mul_heatKernel_two_mul`: `K_t = 2^(n/2) exp(-‖x‖² / (8t)) K_{2t}`.
* `TauCeti.heatKernel_add_le`: the translation bound.
* `TauCeti.exists_one_add_norm_pow_mul_heatKernel_le`: polynomial weights.
* `TauCeti.exists_norm_rpow_mul_heatKernel_le`: absorbing the weight `‖x‖^α` into `K_{2t}`, with a
  constant independent of the time.
* `TauCeti.isLeast_heatKernel_le_mul_rpow_mul_exp`: the sharp Gaussian bound on `K_t`.
* `TauCeti.norm_fderiv_heatKernel_le` and
  `TauCeti.isLeast_norm_fderiv_heatKernel_le_mul_rpow_mul_exp`: the sharp Gaussian bound on `∇K_t`.
* `TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le` and
  `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le`: Gaussian bounds on all derivatives, with and
  without polynomial weights.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_const`: every derivative is bounded.
* `TauCeti.integrable_iteratedFDeriv_heatKernel_comp`: every derivative composed with an
  almost everywhere strongly measurable map is integrable against any finite measure.
* `TauCeti.integrable_heatKernel_comp`, `TauCeti.integrable_fderiv_heatKernel_comp`, and
  `TauCeti.integrable_laplacian_heatKernel_comp`: the kernel, derivative and Laplacian cases.
* `TauCeti.exists_integrable_norm_iteratedFDeriv_heatKernel_add_le`: integrable domination of the
  derivatives on translates of any bounded radius.
* `TauCeti.memLp_iteratedFDeriv_heatKernel`, `TauCeti.memLp_gradient_heatKernel` and
  `TauCeti.memLp_laplacian_heatKernel`: the derivatives, the gradient and the Laplacian of `K_t`
  lie in every `Lᵠ`.
* `TauCeti.integrable_iteratedFDeriv_heatKernel`: every derivative is integrable.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Real
open scoped ENNReal Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalizing constant of the heat kernel in dimension `n` at time `t` is `2^(n/2)` times the
one at time `2t`, for every real `t`. -/
private theorem rpow_heatKernel_const_eq (n : ℕ) (t : ℝ) :
    (4 * π * t) ^ (-(n : ℝ) / 2) = 2 ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
  rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring, mul_rpow_of_nonneg_left two_pos.le,
    ← mul_assoc, ← rpow_add two_pos]
  simp [neg_div]

/-- **Comparison of heat kernels.** For `0 < s ≤ s'`, `K_s ≤ (s' / s)^(n/2) K_{s'}`. -/
theorem heatKernel_le_mul_heatKernel {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (x : E) :
    heatKernel s x ≤ (s' / s) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel s' x := by
  have hs' : 0 < s' := hs.trans_le hss'
  have hc : (4 * π * s) ^ (-(finrank ℝ E : ℝ) / 2) =
      (s' / s) ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * s') ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [show 4 * π * s' = s' / s * (4 * π * s) by field_simp,
      mul_rpow (x := s' / s) (y := 4 * π * s) (by positivity) (by positivity), ← mul_assoc,
      ← rpow_add (by positivity)]
    simp [neg_div]
  have hexp : -‖x‖ ^ 2 / (4 * s) ≤ -‖x‖ ^ 2 / (4 * s') := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [heatKernel_apply, heatKernel_apply, hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) (by positivity))
    (by positivity)

/-- The heat kernel at time `t` is the heat kernel at time `2t` times a Gaussian factor:
`K_t(x) = 2^(n/2) exp(-‖x‖² / (8t)) K_{2t}(x)`. This holds for every real `t`; for `t ≤ 0` both
sides are junk values, by Mathlib's conventions for real powers and division by zero. -/
theorem heatKernel_eq_mul_heatKernel_two_mul {t : ℝ} (x : E) :
    heatKernel t x =
      2 ^ ((finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) * heatKernel (2 * t) x := by
  rw [heatKernel_apply, heatKernel_apply, rpow_heatKernel_const_eq (finrank ℝ E) t,
    show -‖x‖ ^ 2 / (4 * t) = -‖x‖ ^ 2 / (8 * t) + -‖x‖ ^ 2 / (4 * (2 * t)) by field_simp; ring,
    exp_add]
  ring

/-- **Translating the heat kernel.** `K_t(z + h) ≤ 2^(n/2) exp(‖h‖² / (4t)) K_{2t}(z)`: a
translate of the heat kernel is dominated by the heat kernel at twice the time. -/
theorem heatKernel_add_le {t : ℝ} (ht : 0 < t) (z h : E) :
    heatKernel t (z + h) ≤
      2 ^ ((finrank ℝ E : ℝ) / 2) * exp (‖h‖ ^ 2 / (4 * t)) * heatKernel (2 * t) z := by
  -- `‖z‖² ≤ 2‖z + h‖² + 2‖h‖²` trades the translation for a slower Gaussian.
  have hz : ‖z‖ ^ 2 ≤ 2 * ‖z + h‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    simpa [mul_add] using norm_sub_sq_le_two_mul z (0 : E) (-h)
  have hexp : -‖z + h‖ ^ 2 / (4 * t) ≤ ‖h‖ ^ 2 / (4 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) := by
    have : ‖h‖ ^ 2 / (4 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) - -‖z + h‖ ^ 2 / (4 * t) =
        (2 * ‖z + h‖ ^ 2 + 2 * ‖h‖ ^ 2 - ‖z‖ ^ 2) / (8 * t) := by
      field_simp
      ring
    exact sub_nonneg.1 (this ▸ div_nonneg (by linarith) (by positivity))
  rw [heatKernel_apply, heatKernel_apply, rpow_heatKernel_const_eq (finrank ℝ E) t]
  calc (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) *
        exp (-‖z + h‖ ^ 2 / (4 * t))
      ≤ 2 ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) *
        (exp (‖h‖ ^ 2 / (4 * t)) * exp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by
        rw [← exp_add]
        gcongr
    _ = _ := by ring

/-- **Polynomial weights.** For every `m`, `(1 + ‖x‖)^m K_t(x) ≤ C K_{2t}(x)` for some
positive `C`. -/
theorem exists_one_add_norm_pow_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∃ C > 0, ∀ x : E, (1 + ‖x‖) ^ m * heatKernel t x ≤ C * heatKernel (2 * t) x := by
  refine ⟨2 ^ ((finrank ℝ E : ℝ) / 2) * (m ! * exp (1 + 2 * t)), by positivity, fun x => ?_⟩
  set r := ‖x‖
  -- `(1 + r)^m ≤ m! exp(1 + r)` and `r - r² / (8t) ≤ 2t`.
  have hpow : (1 + r) ^ m ≤ m ! * exp (1 + r) := by
    have := pow_div_factorial_le_exp (1 + r) (by positivity) m
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hquad : 1 + r + -r ^ 2 / (8 * t) ≤ 1 + 2 * t := by
    have : 1 + 2 * t - (1 + r + -r ^ 2 / (8 * t)) = (r - 4 * t) ^ 2 / (8 * t) := by
      field_simp
      ring
    exact sub_nonneg.1 (this ▸ div_nonneg (sq_nonneg _) (by positivity))
  have hK := (heatKernel_pos (E := E) (by positivity : 0 < 2 * t) x).le
  rw [heatKernel_eq_mul_heatKernel_two_mul (t := t)]
  calc (1 + r) ^ m * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (-r ^ 2 / (8 * t)) * heatKernel (2 * t) x)
      = 2 ^ ((finrank ℝ E : ℝ) / 2) * ((1 + r) ^ m * exp (-r ^ 2 / (8 * t))) *
          heatKernel (2 * t) x := by ring
    _ ≤ 2 ^ ((finrank ℝ E : ℝ) / 2) * (m ! * exp (1 + 2 * t)) * heatKernel (2 * t) x := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hK
        calc (1 + r) ^ m * exp (-r ^ 2 / (8 * t)) ≤ m ! * exp (1 + r) * exp (-r ^ 2 / (8 * t)) := by
              gcongr
          _ = m ! * exp (1 + r + -r ^ 2 / (8 * t)) := by rw [exp_add (1 + r)]; ring
          _ ≤ m ! * exp (1 + 2 * t) := by gcongr

/-- **Scale-invariant polynomial weights.** For `α ≥ 0` there is a constant `C > 0`, independent of
the time, with `‖x‖^α K_t(x) ≤ C t^(α/2) K_{2t}(x)` for all `t > 0` and all `x`. -/
theorem exists_norm_rpow_mul_heatKernel_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E,
      ‖x‖ ^ α * heatKernel t x ≤ C * t ^ (α / 2) * heatKernel (2 * t) x := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) one_pos ⌈α⌉₊
  simp only [mul_one] at hC
  refine ⟨C, hC0, fun t ht x => ?_⟩
  set y : E := (√t)⁻¹ • x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hxα : ‖x‖ ^ α = t ^ (α / 2) * ‖y‖ ^ α := by
    have hx : ‖x‖ = √t * ‖y‖ := by
      rw [norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg t),
        mul_inv_cancel_left₀ (sqrt_pos.2 ht).ne']
    rw [hx, mul_rpow (sqrt_nonneg t) hy, rpow_div_two_eq_sqrt _ ht.le]
  have hyα : ‖y‖ ^ α ≤ (1 + ‖y‖) ^ ⌈α⌉₊ :=
    calc ‖y‖ ^ α ≤ (1 + ‖y‖) ^ α := rpow_le_rpow hy (by linarith) hα
      _ ≤ (1 + ‖y‖) ^ (⌈α⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)
      _ = (1 + ‖y‖) ^ ⌈α⌉₊ := rpow_natCast _ _
  rw [heatKernel_eq_mul_heatKernel_one_smul ht.le, mul_comm 2 t,
    heatKernel_mul_eq_mul_heatKernel_smul ht.le, hxα]
  calc t ^ (α / 2) * ‖y‖ ^ α * ((√t)⁻¹ ^ finrank ℝ E * heatKernel 1 y)
      = t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * (‖y‖ ^ α * heatKernel 1 y) := by ring
    _ ≤ t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * ((1 + ‖y‖) ^ ⌈α⌉₊ * heatKernel 1 y) := by
        gcongr
        exact (heatKernel_pos one_pos y).le
    _ ≤ t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * (C * heatKernel 2 y) :=
        mul_le_mul_of_nonneg_left (hC y) (by positivity)
    _ = C * t ^ (α / 2) * ((√t)⁻¹ ^ finrank ℝ E * heatKernel 2 y) := by ring

/-- **Weighted Gaussian bounds on the derivatives of the heat kernel.** For every order `k` and
every weight exponent `p` there is a positive constant `C` with
`(1 + ‖x‖)^p ‖D^k K_t(x)‖ ≤ C K_{2t}(x)` for all `x`. -/
theorem exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le {t : ℝ} (ht : 0 < t)
    (k p : ℕ) :
    ∃ C > 0, ∀ x : E,
      (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ k (heatKernel t) x‖ ≤ C * heatKernel (2 * t) x := by
  set c : ℝ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  set q : E → ℝ := fun x => -‖x‖ ^ 2 / (4 * t)
  have hKq : heatKernel t = c • (exp ∘ q) := funext fun x => by
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, q, c, heatKernel_apply]
  have hq : q.HasTemperateGrowth := by
    have : q = (fun _ => -(4 * t)⁻¹) * fun x : E => ‖x‖ ^ 2 :=
      funext fun x => by simp only [q, Pi.mul_apply]; ring
    rw [this]
    exact (Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E)
  obtain ⟨j, C₀, hC₀, hj⟩ := hq.norm_iteratedFDeriv_le_uniform k
  obtain ⟨C₁, hC₁₀, hC₁⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) ht (j * k + p)
  refine ⟨k ! * (1 + C₀) ^ k * C₁, by positivity, fun x => ?_⟩
  -- Faà di Bruno: `‖D^k (exp ∘ q)(x)‖ ≤ k! exp(q x) D^k` with `D = (1 + C₀)(1 + ‖x‖)^j`.
  set D : ℝ := (1 + C₀) * (1 + ‖x‖) ^ j
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  have hcomp : ‖iteratedFDeriv ℝ k (exp ∘ q) x‖ ≤ k ! * exp (q x) * D ^ k := by
    refine norm_iteratedFDeriv_comp_le contDiff_exp hq.1 (by exact_mod_cast le_top) x
      (fun i _ => ?_) (fun i hi hik => ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
        norm_of_nonneg (exp_pos _).le]
    · exact (hj i hik x).trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity) :
        C₀ * (1 + ‖x‖) ^ j ≤ D).trans (le_self_pow₀ hD₁ (by omega)))
  rw [hKq, iteratedFDeriv_const_smul_apply ((contDiff_exp.comp hq.1).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, norm_of_nonneg (by positivity)]
  calc (1 + ‖x‖) ^ p * (c * ‖iteratedFDeriv ℝ k (exp ∘ q) x‖)
      ≤ (1 + ‖x‖) ^ p * (c * (k ! * exp (q x) * D ^ k)) := by gcongr
    _ = k ! * (1 + C₀) ^ k * ((1 + ‖x‖) ^ (j * k + p) * heatKernel t x) := by
        rw [heatKernel_apply, pow_add, pow_mul]
        simp only [D, q, c, mul_pow]
        ring
    _ ≤ k ! * (1 + C₀) ^ k * (C₁ * heatKernel (2 * t) x) :=
        mul_le_mul_of_nonneg_left (hC₁ x) (by positivity)
    _ = k ! * (1 + C₀) ^ k * C₁ * heatKernel (2 * t) x := by ring

/-- **Gaussian bounds on the derivatives of the heat kernel.** For every order `k` there is a
positive constant `C` with `‖D^k K_t(x)‖ ≤ C K_{2t}(x)` for all `x`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ C > 0, ∀ x : E, ‖iteratedFDeriv ℝ k (heatKernel t) x‖ ≤ C * heatKernel (2 * t) x := by
  simpa using exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) ht k 0

/-- **Every derivative of the heat kernel is bounded.** For `t > 0` and every order `k` there is a
constant `C` with `‖D^k K_t(x)‖ ≤ C` for all `x`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_const {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (heatKernel t) x‖ ≤ C := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht k
  exact ⟨_, fun x ↦ (hC x).trans
    (mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) x) hC₀.le)⟩

/-! ### The sharp Gaussian bounds of orders zero and one -/

section Sharp

/-- **The sharp Gaussian bound on the heat kernel.** For `t > 0`,
`K_t(x) ≤ (4π)^(-n/2) t^(-n/2) exp(-‖x‖² / (8t))`, and `(4π)^(-n/2)` is the least constant `C`
with `K_t(x) ≤ C t^(-n/2) exp(-‖x‖² / (8t))` for all `t > 0` and `x`: equality holds at `x = 0`. -/
theorem isLeast_heatKernel_le_mul_rpow_mul_exp :
    IsLeast {C : ℝ | ∀ t, 0 < t → ∀ x : E,
        heatKernel t x ≤ C * t ^ (-(finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t))}
      ((4 * π) ^ (-(finrank ℝ E : ℝ) / 2)) := by
  refine ⟨fun t ht x ↦ ?_, fun C hC ↦ ?_⟩
  · rw [heatKernel_apply, mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  · simpa [heatKernel_apply] using hC 1 one_pos 0

/-- `s exp(-s² / 2) ≤ exp(-1/2)` for every real `s`, with equality at `s = 1`. -/
private theorem mul_exp_neg_sq_div_two_le (s : ℝ) : s * exp (-(s ^ 2 / 2)) ≤ exp (-(1 / 2)) := by
  -- `s ≤ (s² + 1) / 2 ≤ exp ((s² - 1) / 2)`.
  have h : s ≤ exp ((s ^ 2 - 1) / 2) := by
    nlinarith [add_one_le_exp ((s ^ 2 - 1) / 2), sq_nonneg (s - 1)]
  calc s * exp (-(s ^ 2 / 2)) ≤ exp ((s ^ 2 - 1) / 2) * exp (-(s ^ 2 / 2)) := by gcongr
    _ = exp (-(1 / 2)) := by rw [← exp_add]; ring_nf

variable [CompleteSpace E]

/-- **The sharp Gaussian bound on the gradient of the heat kernel.** For `t > 0`,
`‖∇K_t(x)‖ ≤ (4π)^(-n/2) e^(-1/2) t^(-(n+1)/2) exp(-‖x‖² / (8t))`. -/
theorem norm_fderiv_heatKernel_le {t : ℝ} (ht : 0 < t) (x : E) :
    ‖fderiv ℝ (heatKernel t) x‖ ≤ (4 * π) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-(1 / 2)) *
      t ^ (-(finrank ℝ E + 1 : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  -- With `s = ‖x‖ / (2√t)`, the claim is `s exp(-s² / 2) ≤ e^(-1/2)` after removing
  -- the common factor `(4π)^(-n/2) t^(-n/2) exp(-‖x‖² / (8t)) / √t`.
  have hs := mul_exp_neg_sq_div_two_le (‖x‖ / (2 * √t))
  have hst : (‖x‖ / (2 * √t)) ^ 2 / 2 = ‖x‖ ^ 2 / (8 * t) := by
    rw [div_pow, mul_pow, sq_sqrt ht.le]
    ring
  have ht' : t ^ (-(n + 1) / 2) = t ^ (-n / 2) * (√t)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg ht.le, ← rpow_add ht]
    ring_nf
  have hexp : exp (-‖x‖ ^ 2 / (4 * t)) = exp (-‖x‖ ^ 2 / (8 * t)) * exp (-‖x‖ ^ 2 / (8 * t)) := by
    rw [← exp_add]
    ring_nf
  rw [norm_fderiv_heatKernel ht.le, heatKernel_apply,
    mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le, ht', hexp]
  rw [hst, ← neg_div] at hs
  have key : ‖x‖ / (2 * t) * exp (-‖x‖ ^ 2 / (8 * t)) ≤ exp (-(1 / 2)) * (√t)⁻¹ := by
    have : ‖x‖ / (2 * t) = ‖x‖ / (2 * √t) * (√t)⁻¹ := by
      field_simp
      rw [sq_sqrt ht.le]
    rw [this, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  calc ‖x‖ / (2 * t) * ((4 * π) ^ (-n / 2) * t ^ (-n / 2) *
        (exp (-‖x‖ ^ 2 / (8 * t)) * exp (-‖x‖ ^ 2 / (8 * t))))
      = (4 * π) ^ (-n / 2) * t ^ (-n / 2) * exp (-‖x‖ ^ 2 / (8 * t)) *
        (‖x‖ / (2 * t) * exp (-‖x‖ ^ 2 / (8 * t))) := by ring
    _ ≤ (4 * π) ^ (-n / 2) * t ^ (-n / 2) * exp (-‖x‖ ^ 2 / (8 * t)) *
        (exp (-(1 / 2)) * (√t)⁻¹) := by gcongr
    _ = _ := by ring

/-- **The gradient bound is sharp.** On a nontrivial space, `(4π)^(-n/2) e^(-1/2)` is the least
constant `C` with `‖∇K_t(x)‖ ≤ C t^(-(n+1)/2) exp(-‖x‖² / (8t))` for all `t > 0` and `x`: equality
holds where `‖x‖ = 2√t`. -/
theorem isLeast_norm_fderiv_heatKernel_le_mul_rpow_mul_exp [Nontrivial E] :
    IsLeast {C : ℝ | ∀ t, 0 < t → ∀ x : E, ‖fderiv ℝ (heatKernel t) x‖ ≤
        C * t ^ (-(finrank ℝ E + 1 : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t))}
      ((4 * π) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-(1 / 2))) := by
  refine ⟨fun t ht x ↦ norm_fderiv_heatKernel_le ht x, fun C hC ↦ ?_⟩
  -- Test at `t = 1` and a point `x` with `‖x‖ = 2`.
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 2)
  have h := hC 1 one_pos x
  rw [norm_fderiv_heatKernel zero_le_one, heatKernel_apply, hx] at h
  have h1 : exp (-(2 : ℝ) ^ 2 / (4 * 1)) = exp (-(1 / 2)) * exp (-(1 / 2)) := by
    rw [← exp_add]; norm_num
  have h2 : exp (-(2 : ℝ) ^ 2 / (8 * 1)) = exp (-(1 / 2)) := by norm_num
  rw [h1, h2] at h
  simp only [mul_one, one_rpow] at h
  nlinarith [exp_pos (-(1 / 2))]

end Sharp

section FiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {z : Ω → E}

/-- Every derivative of the heat kernel composed with an almost everywhere strongly measurable
map is integrable against any finite measure. -/
theorem integrable_iteratedFDeriv_heatKernel_comp {t : ℝ} (ht : 0 < t) (k : ℕ)
    (hz : AEStronglyMeasurable z μ) :
    Integrable (fun ω ↦ iteratedFDeriv ℝ k (heatKernel t) (z ω)) μ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht k
  exact Integrable.of_bound
    (((contDiff_heatKernel t).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).comp_aestronglyMeasurable hz) C (.of_forall fun ω ↦ hC (z ω))

/-- The heat kernel composed with an almost everywhere strongly measurable map is integrable
against any finite measure. -/
theorem integrable_heatKernel_comp {t : ℝ} (ht : 0 < t) (hz : AEStronglyMeasurable z μ) :
    Integrable (fun ω ↦ heatKernel t (z ω)) μ := by
  exact (integrable_iteratedFDeriv_heatKernel_comp ht 0 hz).congr'
    ((contDiff_heatKernel t (k := 0)).continuous.comp_aestronglyMeasurable hz)
    (.of_forall fun ω ↦ norm_iteratedFDeriv_zero)

/-- The derivative of the heat kernel composed with an almost everywhere strongly measurable
map is integrable against any finite measure. -/
theorem integrable_fderiv_heatKernel_comp {t : ℝ} (ht : 0 < t)
    (hz : AEStronglyMeasurable z μ) :
    Integrable (fun ω ↦ fderiv ℝ (heatKernel t) (z ω)) μ := by
  exact (integrable_iteratedFDeriv_heatKernel_comp ht 1 hz).congr'
    (((contDiff_heatKernel t (k := ⊤)).continuous_fderiv (by simp)).comp_aestronglyMeasurable hz)
    (.of_forall fun ω ↦ norm_iteratedFDeriv_one _)

/-- The Laplacian of the heat kernel composed with an almost everywhere strongly measurable
map is integrable against any finite measure. -/
theorem integrable_laplacian_heatKernel_comp [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t)
    (hz : AEStronglyMeasurable z μ) :
    Integrable (fun ω ↦ Laplacian.laplacian (heatKernel t : E → ℝ) (z ω)) μ := by
  let L := ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  exact (L.integrable_comp (integrable_iteratedFDeriv_heatKernel_comp ht 2 hz)).congr
    (.of_forall fun ω ↦ (laplacian_eq_traceL_iteratedFDeriv _ _).symm)

end FiniteMeasure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every derivative of the heat kernel is dominated, uniformly on translates of norm at most
`R`, by an integrable function (a multiple of `K_{4t}`). -/
theorem exists_integrable_norm_iteratedFDeriv_heatKernel_add_le {t : ℝ} (ht : 0 < t) (k : ℕ)
    (R : ℝ) :
    ∃ w : E → ℝ, Integrable w ∧
      ∀ z h, ‖h‖ ≤ R → ‖iteratedFDeriv ℝ k (heatKernel t) (z + h)‖ ≤ w z := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht k
  have h2t : 0 < 2 * t := by positivity
  refine ⟨fun z => C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * (2 * t)))) *
    heatKernel (2 * (2 * t)) z, (integrable_heatKernel (by positivity)).const_mul _,
    fun z h hh => (hC (z + h)).trans ?_⟩
  calc C * heatKernel (2 * t) (z + h)
      ≤ C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (‖h‖ ^ 2 / (4 * (2 * t))) *
          heatKernel (2 * (2 * t)) z) := by gcongr; exact heatKernel_add_le h2t z h
    _ ≤ C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * (2 * t))) *
          heatKernel (2 * (2 * t)) z) := by
        gcongr
        · exact (heatKernel_pos (by positivity) z).le
    _ = _ := by ring

/-- At every positive time `t`, each derivative `D^m K_t` of the heat kernel belongs to every `Lᵠ`,
`0 ≤ q ≤ ∞`: it is dominated by a multiple of `K_{2t}`. -/
theorem memLp_iteratedFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (m : ℕ) {q : ℝ≥0∞} :
    MemLp (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) q volume := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht m
  refine ((memLp_heatKernel (E := E) (by positivity : 0 < 2 * t)).const_mul C).of_le
    ((contDiff_heatKernel t).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  exact (hC x).trans (le_abs_self _)

/-- Every derivative of the heat kernel is integrable. -/
theorem integrable_iteratedFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) :=
  memLp_one_iff_integrable.1 (memLp_iteratedFDeriv_heatKernel ht m)

/-- At every positive time `t`, the gradient `∇K_t` of the heat kernel belongs to every `Lᵠ`,
`0 ≤ q ≤ ∞`. -/
theorem memLp_gradient_heatKernel {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} :
    MemLp (gradient (heatKernel t : E → ℝ)) q volume := by
  have hc : Continuous (gradient (heatKernel t : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero)
  refine (memLp_iteratedFDeriv_heatKernel ht 1).of_le hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

/-- At every positive time `t`, the Laplacian `Δ K_t` of the heat kernel belongs to every `Lᵠ`,
`0 ≤ q ≤ ∞`: it is dominated by a multiple of `K_{2t}`. -/
theorem memLp_laplacian_heatKernel {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} :
    MemLp (Laplacian.laplacian (heatKernel t : E → ℝ)) q volume := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht 2
  refine ((memLp_heatKernel (E := E) (by positivity : 0 < 2 * t)).const_mul
    (finrank ℝ E * C)).of_le (contDiff_heatKernel t).continuous_laplacian.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hK := heatKernel_pos (E := E) (by positivity : 0 < 2 * t) x
  calc ‖Laplacian.laplacian (heatKernel t : E → ℝ) x‖
      ≤ finrank ℝ E * ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ :=
        norm_laplacian_le_norm_iteratedFDeriv_two _ x
    _ ≤ finrank ℝ E * (C * heatKernel (2 * t) x) := by gcongr; exact hC x
    _ = ‖finrank ℝ E * C * heatKernel (2 * t) x‖ := by
        rw [Real.norm_of_nonneg (by positivity)]
        ring

end TauCeti
