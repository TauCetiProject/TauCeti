/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Newton.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Checks for the Newton map

* `x ↦ M x + c`: with `M` invertible, the Newton map is the constant `-M⁻¹ c`; otherwise it is
  the identity.
* `x ↦ x² - 2` from `2`: the iterates begin `2, 3/2, 17/12, 577/408`.
* `x ↦ x²`: the Newton map is `x ↦ x / 2` everywhere, so from `x₀` the iterates are `x₀ / 2ᵏ`.
  They converge to the zero `0`, whose derivative is not invertible, only linearly: no bound
  `|x_(k+1)| ≤ c |x_k|²` holds when `x₀ ≠ 0`.
-/

public section

open Filter Topology Polynomial

namespace TauCeti.Examples.Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- For `f x = M x + c` with `M` invertible, the Newton map is the constant `-M⁻¹ c`. -/
theorem newtonMap_apply_add_const {M : E →L[ℝ] F} (hM : M.IsInvertible) (c : F) (x : E) :
    newtonMap (fun y ↦ M y + c) x = -M.inverse c := by
  have hf : (fun y ↦ M y + c) = ⇑(M.toContinuousAffineMap + ContinuousAffineMap.const ℝ E c) := by
    funext; simp
  rw [hf, ContinuousAffineMap.newtonMap_eq_of_isInvertible _ (by simpa using hM)]
  simp

/-- For `f x = M x + c` with `M` not invertible, the Newton map is the identity. -/
theorem newtonMap_apply_add_const_of_not_isInvertible {M : E →L[ℝ] F} (hM : ¬ M.IsInvertible)
    (c : F) (x : E) : newtonMap (fun y ↦ M y + c) x = x := by
  have hf : (fun y ↦ M y + c) = ⇑(M.toContinuousAffineMap + ContinuousAffineMap.const ℝ E c) := by
    funext; simp
  rw [hf, ContinuousAffineMap.newtonMap_eq_self_of_not_isInvertible _ (by simpa using hM)]

/-- The Newton map of `x ↦ x² - 2` is `x ↦ x - (x² - 2) / (2x)`, also at the critical point `0`,
which both sides fix. -/
theorem newtonMap_sq_sub_two (x : ℝ) :
    newtonMap (fun x : ℝ ↦ x ^ 2 - 2) x = x - (x ^ 2 - 2) / (2 * x) := by
  have h : (fun x : ℝ ↦ x ^ 2 - 2) = fun x ↦ (X ^ 2 - C 2 : ℝ[X]).eval x := by
    funext; simp
  rw [h, ← newtonMap_eq_newtonMap_eval, newtonMap_apply, Ring.inverse_eq_inv']
  norm_num [div_eq_inv_mul]

/-- The first Newton iterates of `x ↦ x² - 2` from `2` are `3/2`, `17/12` and `577/408`. -/
theorem newtonSeq_sq_sub_two :
    newtonSeq (fun x : ℝ ↦ x ^ 2 - 2) 2 1 = 3 / 2 ∧
      newtonSeq (fun x : ℝ ↦ x ^ 2 - 2) 2 2 = 17 / 12 ∧
      newtonSeq (fun x : ℝ ↦ x ^ 2 - 2) 2 3 = 577 / 408 := by
  have h1 : newtonSeq (fun x : ℝ ↦ x ^ 2 - 2) 2 1 = 3 / 2 := by
    rw [newtonSeq_succ, newtonSeq_zero, newtonMap_sq_sub_two]
    norm_num
  have h2 : newtonSeq (fun x : ℝ ↦ x ^ 2 - 2) 2 2 = 17 / 12 := by
    rw [newtonSeq_succ, h1, newtonMap_sq_sub_two]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [newtonSeq_succ, h2, newtonMap_sq_sub_two]
  norm_num

/-- The Newton map of `x ↦ x²` halves every point, including the double zero `0`, which it
fixes. -/
theorem newtonMap_sq (x : ℝ) : newtonMap (fun x : ℝ ↦ x ^ 2) x = x / 2 := by
  have h : (fun x : ℝ ↦ x ^ 2) = fun x ↦ (X ^ 2 : ℝ[X]).eval x := by
    funext; simp
  rw [h, ← newtonMap_eq_newtonMap_eval, newtonMap_apply, Ring.inverse_eq_inv']
  simp only [aeval_X_pow, derivative_X_pow, map_mul, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp
    ring

/-- The Newton iterates of `x ↦ x²` from `x₀` are `x₀ / 2ᵏ`. -/
theorem newtonSeq_sq (x₀ : ℝ) (k : ℕ) : newtonSeq (fun x : ℝ ↦ x ^ 2) x₀ k = x₀ / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonSeq_succ, ih, newtonMap_sq, pow_succ, div_div]

/-- The derivative of `x ↦ x²` at its zero `0` is not invertible. -/
theorem not_isInvertible_fderiv_sq_zero : ¬ (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0).IsInvertible := by
  rw [(hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.isInvertible_zero_iff, not_subsingleton]

/-- The Newton iterates of `x ↦ x²` converge to its zero `0` from every starting point. -/
theorem tendsto_newtonSeq_sq (x₀ : ℝ) :
    Tendsto (newtonSeq (fun x : ℝ ↦ x ^ 2) x₀) atTop (𝓝 0) := by
  have h : newtonSeq (fun x : ℝ ↦ x ^ 2) x₀ = fun k ↦ x₀ * 2⁻¹ ^ k := by
    funext k
    rw [newtonSeq_sq, div_eq_mul_inv, inv_pow]
  rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
    (2 : ℝ)⁻¹ < 1)).const_mul x₀

/-- The Newton iterates of `x ↦ x²` from `x₀ ≠ 0` do not converge quadratically: no constant `c`
gives `|x_(k+1)| ≤ c |x_k|²` for every `k`. -/
theorem not_exists_quadratic_bound_newtonSeq_sq {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ c : ℝ, ∀ k, |newtonSeq (fun x : ℝ ↦ x ^ 2) x₀ (k + 1)| ≤
      c * |newtonSeq (fun x : ℝ ↦ x ^ 2) x₀ k| ^ 2 := by
  rintro ⟨c, hc⟩
  have ha : 0 < |x₀| := abs_pos.2 hx₀
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * c * |x₀|) (by norm_num : (1 : ℝ) < 2)
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have h := hc k
  rw [newtonSeq_sq, newtonSeq_sq, abs_div, abs_div, abs_pow, abs_pow, abs_two, pow_succ, div_pow,
    div_le_iff₀ (by positivity)] at h
  have h' : |x₀| * (2 ^ k) ^ 2 ≤ 2 * c * |x₀| ^ 2 * 2 ^ k := by
    calc |x₀| * (2 ^ k) ^ 2 ≤ c * (|x₀| ^ 2 / (2 ^ k) ^ 2) * (2 ^ k * 2) * (2 ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 2 * c * |x₀| ^ 2 * 2 ^ k := by field_simp
  nlinarith [mul_pos (sub_pos.2 hk) (mul_pos ha ht)]

end TauCeti.Examples.Newton
