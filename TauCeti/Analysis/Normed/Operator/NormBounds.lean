/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Linarith

/-!
# Norm bounds from squared-norm comparison

A uniform bound on the squared-norm error of a linear map on unit vectors yields
two-sided multiplicative bounds on the norms of all vectors.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

namespace LinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- If the squared-norm error of a real linear map on unit vectors is at most `(c - 1) / c`
for `1 ≤ c`, then it stretches all norms by factors between `1 / c` and `c`. -/
theorem norm_bounds_of_unit_sq_error (L : V →ₗ[ℝ] W) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ u : V, ‖u‖ = 1 → |‖L u‖ ^ 2 - ‖u‖ ^ 2| ≤ (c - 1) / c) (v : V) :
    ‖L v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖L v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  let u : V := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨hlow, hupp⟩ := abs_le.mp (h u hu)
  rw [hu, one_pow] at hlow hupp
  have hunitUpper : ‖L u‖ ≤ c := by
    apply (sq_le_sq₀ (norm_nonneg _) hcpos.le).1
    nlinarith [div_le_self (sub_nonneg.2 hc) hc, sq_nonneg (c - 1)]
  have hunitLower : 1 ≤ c * ‖L u‖ := by
    have hinv : 0 ≤ c⁻¹ := inv_nonneg.2 hcpos.le
    have hratio : (c - 1) / c = 1 - c⁻¹ := by field_simp
    rw [mul_comm, ← div_le_iff₀ hcpos, one_div]
    apply (sq_le_sq₀ hinv (norm_nonneg _)).1
    nlinarith [mul_nonneg hinv (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc))]
  have hvu : ‖v‖ • u = v := by simp [u, smul_smul, hv]
  have hm : ‖L v‖ = ‖v‖ * ‖L u‖ := by
    calc
      ‖L v‖ = ‖L (‖v‖ • u)‖ := congrArg (fun w ↦ ‖L w‖) hvu.symm
      _ = ‖v‖ * ‖L u‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
  rw [hm]
  constructor <;> nlinarith [norm_nonneg v]

end LinearMap
