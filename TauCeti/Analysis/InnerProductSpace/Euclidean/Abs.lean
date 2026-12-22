/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Entrywise absolute values and the Euclidean norm

The Euclidean norm of a real coordinate vector depends only on the absolute values of its
entries, and it is monotone in them. Together with Cauchy–Schwarz for the dot product `⬝ᵥ`, these
are the facts that turn entrywise rounding error bounds into normwise ones.

## Main results

* `EuclideanSpace.norm_toLp_abs`: `‖|z|‖₂ = ‖z‖₂`.
* `EuclideanSpace.norm_toLp_le_of_abs_le`: an entrywise bound `|zᵢ| ≤ |wᵢ|` gives
  `‖z‖₂ ≤ ‖w‖₂`.
* `EuclideanSpace.abs_dotProduct_le_norm_toLp_mul`: Cauchy–Schwarz, `|w ⬝ᵥ x| ≤ ‖w‖₂ ‖x‖₂`.
* `EuclideanSpace.norm_toLp_sub_le_of_abs_sub_le`,
  `EuclideanSpace.norm_toLp_le_of_abs_sub_le`: an entrywise relative perturbation
  `|v' - v| ≤ η |v|` gives `‖v' - v‖₂ ≤ η ‖v‖₂` and `‖v'‖₂ ≤ (1 + η) ‖v‖₂`.
* `EuclideanSpace.norm_toLp_sub_dotProduct_smul_sub_le`: under the same perturbation, the
  rank-one updates `x - (v'ᵀ x) v'` and `x - (vᵀ x) v` differ by at most
  `η (2 + η) ‖v‖₂² ‖x‖₂`.
-/

public section

open Matrix

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm of `|z|` is that of `z`. -/
@[simp]
theorem norm_toLp_abs (z : ι → ℝ) : ‖WithLp.toLp 2 |z|‖ = ‖WithLp.toLp 2 z‖ := by
  simp [EuclideanSpace.norm_eq]

/-- An entrywise bound `|zᵢ| ≤ |wᵢ|` bounds the Euclidean norms. -/
theorem norm_toLp_le_of_abs_le {z w : ι → ℝ} (h : ∀ i, |z i| ≤ |w i|) :
    ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (h i)

/-- Cauchy–Schwarz for `⬝ᵥ`: `|w ⬝ᵥ x| ≤ ‖w‖₂ ‖x‖₂`. -/
theorem abs_dotProduct_le_norm_toLp_mul (w x : ι → ℝ) :
    |w ⬝ᵥ x| ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 x‖ := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 x)
  rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at this

/-- An entrywise relative perturbation `|v' - v| ≤ η |v|` gives `‖v' - v‖₂ ≤ η ‖v‖₂`. -/
theorem norm_toLp_sub_le_of_abs_sub_le {η : ℝ} {v v' : ι → ℝ} (hη : 0 ≤ η)
    (h : ∀ i, |v' i - v i| ≤ η * |v i|) :
    ‖WithLp.toLp 2 (v' - v)‖ ≤ η * ‖WithLp.toLp 2 v‖ := by
  have : ‖WithLp.toLp 2 (v' - v)‖ ≤ ‖WithLp.toLp 2 (η • |v|)‖ :=
    norm_toLp_le_of_abs_le fun i ↦ by simpa [abs_mul, abs_of_nonneg hη] using h i
  rwa [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hη, norm_toLp_abs] at this

/-- An entrywise relative perturbation `|v' - v| ≤ η |v|` gives `‖v'‖₂ ≤ (1 + η) ‖v‖₂`. -/
theorem norm_toLp_le_of_abs_sub_le {η : ℝ} {v v' : ι → ℝ} (hη : 0 ≤ η)
    (h : ∀ i, |v' i - v i| ≤ η * |v i|) :
    ‖WithLp.toLp 2 v'‖ ≤ (1 + η) * ‖WithLp.toLp 2 v‖ := by
  have := norm_add_le (WithLp.toLp 2 (v' - v)) (WithLp.toLp 2 v)
  rw [← WithLp.toLp_add, sub_add_cancel] at this
  linarith [norm_toLp_sub_le_of_abs_sub_le hη h]

/-- If `|v' - v| ≤ η |v|` entrywise, the rank-one updates `x - (v'ᵀ x) v'` and `x - (vᵀ x) v`
differ by at most `η (2 + η) ‖v‖₂² ‖x‖₂` in the Euclidean norm. For `vᵀ v = 2` these are a
reflector and its perturbation applied to `x`. -/
theorem norm_toLp_sub_dotProduct_smul_sub_le {η : ℝ} {v v' : ι → ℝ} (hη : 0 ≤ η)
    (h : ∀ i, |v' i - v i| ≤ η * |v i|) (x : ι → ℝ) :
    ‖WithLp.toLp 2 ((x - (v' ⬝ᵥ x) • v') - (x - (v ⬝ᵥ x) • v))‖ ≤
      η * (2 + η) * ‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 x‖ := by
  set X := ‖WithLp.toLp 2 x‖
  set N := ‖WithLp.toLp 2 v‖
  have hd := norm_toLp_sub_le_of_abs_sub_le hη h
  have heq : (x - (v' ⬝ᵥ x) • v') - (x - (v ⬝ᵥ x) • v) =
      -((v ⬝ᵥ x) • (v' - v) + ((v' - v) ⬝ᵥ x) • v') := by
    rw [sub_dotProduct, smul_sub, sub_smul]
    abel
  rw [heq, WithLp.toLp_neg, norm_neg, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ N * X * (η * N) + η * N * X * ((1 + η) * N) :=
        add_le_add
          (mul_le_mul (abs_dotProduct_le_norm_toLp_mul v x) hd (norm_nonneg _) (by positivity))
          (mul_le_mul ((abs_dotProduct_le_norm_toLp_mul (v' - v) x).trans
              (mul_le_mul_of_nonneg_right hd (by positivity)))
            (norm_toLp_le_of_abs_sub_le hη h) (norm_nonneg _) (by positivity))
    _ = η * (2 + η) * N ^ 2 * X := by ring

end EuclideanSpace
