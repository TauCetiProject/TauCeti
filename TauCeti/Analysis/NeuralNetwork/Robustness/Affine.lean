/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
public import TauCeti.Analysis.Normed.Module.Dual.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Pi
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Exact robustness certificates for affine classifiers

An affine classifier on a real normed space `X` has logits `f y j = φ j y + b j` for continuous
linear functionals `φ j` and biases `b j`. The gap of the class `i` over `j` at `y` is
`f y i - f y j = (φ i - φ j) y + (b i - b j)`, an affine function whose slope has operator norm
`‖φ i - φ j‖`, the dual norm of the row `φ i - φ j`. On an open ball of radius `r > 0` about `x`
the infimum of this gap is `(f x i - f x j) - r * ‖φ i - φ j‖`, so the ball is certified with
class `i` exactly when every gap is positive at `x` and at least `r * ‖φ i - φ j‖` there. Unlike
the Lipschitz-margin certificates of `TauCeti.Analysis.NeuralNetwork.Robustness.Margin`, this
criterion is exact, and it computes the certified radius:
`inf_{j ≠ i} max (f x i - f x j) 0 / ‖φ i - φ j‖` in `ℝ≥0∞`, a term with a positive gap and
`φ i = φ j` being `⊤`.

For a matrix classifier `y ↦ W *ᵥ y + b` the dual norms are explicit. On `η → ℝ`, whose norm is
the sup norm, the dual norm of the row `W i - W j` is its `ℓ¹` norm `∑ p, |W i p - W j p|`; on
`EuclideanSpace ℝ η` it is its `ℓ²` norm. For the identity classifier `y ↦ y` the row difference
`eᵢ - eⱼ` has `ℓ¹` norm `2` and `ℓ²` norm `√2`.

## Main declarations

* `TauCeti.certifiedOn_ball_affine_iff`: the exact certificate on a ball for an affine
  classifier.
* `TauCeti.certifiedRadius_affine`: the certified radius of an affine classifier.
* `TauCeti.certifiedOn_ball_mulVec_add_iff`, `TauCeti.certifiedRadius_mulVec_add`: the same for a
  matrix classifier on `η → ℝ` with the sup norm.
* `TauCeti.certifiedOn_ball_mulVec_ofLp_add_iff`, `TauCeti.certifiedRadius_mulVec_ofLp_add`: the
  same for a matrix classifier on `EuclideanSpace ℝ η`.
* `TauCeti.certifiedRadius_ofLp_eq_iInf`, `TauCeti.certifiedRadius_id_eq_iInf`: the certified
  radius of the identity classifier on `EuclideanSpace ℝ ι` and on `ι → ℝ` with the sup norm.
-/

public section

open Metric Matrix WithLp
open scoped NNReal ENNReal

namespace TauCeti

section Affine

variable {X ι : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {φ : ι → StrongDual ℝ X} {b : ι → ℝ} {i : ι} {x : X}

/-- **Exact certificate for an affine classifier.** For `r > 0`, the affine classifier
`y ↦ (φ j y + b j)_j` is certified on the open ball of radius `r` about `x` with class `i` if and
only if every gap `g_j = (φ i x + b i) - (φ j x + b j)` with `j ≠ i` is positive and at least
`r * ‖φ i - φ j‖`. -/
theorem certifiedOn_ball_affine_iff {r : ℝ} (hr : 0 < r) :
    CertifiedOn (fun y j => φ j y + b j) (ball x r) i ↔
      ∀ j, j ≠ i → 0 < φ i x + b i - (φ j x + b j) ∧
        r * ‖φ i - φ j‖ ≤ φ i x + b i - (φ j x + b j) := by
  -- The `j`-th inequality at `y` says that `(φ j - φ i) y < b i - b j`.
  have key (j : ι) : (φ j x - φ i x < b i - b j ∧ φ j x - φ i x + r * ‖φ i - φ j‖ ≤ b i - b j) ↔
      ∀ y ∈ ball x r, φ j y - φ i y < b i - b j := by
    simpa [norm_sub_rev (φ j)] using
      StrongDual.re_apply_lt_and_add_mul_norm_le_iff (f := φ j - φ i) (x := x) (u := b i - b j) hr
  constructor
  · intro h j hj
    obtain ⟨h₁, h₂⟩ := (key j).2 fun y hy => by linarith [h.lt hy hj]
    constructor <;> linarith
  · refine fun h => certifiedOn_iff.2 fun y hy j hj => ?_
    have := (key j).1 ⟨by linarith [(h j hj).1], by linarith [(h j hj).2]⟩ y hy
    linarith

/-- **Certified radius of an affine classifier.** The certified radius of the affine classifier
`y ↦ (φ j y + b j)_j` at `x` for class `i` is the infimum over `j ≠ i` of the gap
`(φ i x + b i) - (φ j x + b j)`, truncated at `0`, divided by the dual norm `‖φ i - φ j‖`, computed
in `ℝ≥0∞`. A term with a positive gap and `φ i = φ j` is `⊤`, and a term with a nonpositive gap is
`0`, matching `certifiedRadius_eq_zero` when `i` is not predicted at `x`. -/
theorem certifiedRadius_affine :
    certifiedRadius (fun y j => φ j y + b j) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal (φ i x + b i - (φ j x + b j)) / ‖φ i - φ j‖ₑ := by
  have key (r : ℝ≥0) : (r : ℝ≥0∞) ≤ certifiedRadius (fun y j => φ j y + b j) x i ↔
      (r : ℝ≥0∞) ≤ ⨅ (j) (_ : j ≠ i),
        ENNReal.ofReal (φ i x + b i - (φ j x + b j)) / ‖φ i - φ j‖ₑ := by
    simp only [le_iInf_iff, ← certifiedOn_ball_iff_le_certifiedRadius]
    rcases eq_zero_or_pos r with rfl | hr
    · simp
    rw [certifiedOn_ball_affine_iff (by exact_mod_cast hr)]
    refine forall₂_congr fun j _ => ?_
    rcases lt_or_ge 0 (φ i x + b i - (φ j x + b j)) with hg | hg
    · rw [and_iff_right hg, coe_le_ofReal_div_enorm_iff hg]
    · simp [hg.not_gt, ENNReal.ofReal_of_nonpos hg, hr.ne']
  exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr => (key r).1 hr.le)
    (ENNReal.le_of_forall_nnreal_lt fun r hr => (key r).2 hr.le)

end Affine

section Matrix

variable {ι η : Type*} [Fintype η] {W : Matrix ι η ℝ} {b : ι → ℝ} {i : ι}

/-- The rows of `W`, as continuous linear functionals on `η → ℝ`. -/
private noncomputable def rowCLM (W : Matrix ι η ℝ) (j : ι) : StrongDual ℝ (η → ℝ) :=
  (ContinuousLinearMap.proj j).comp (Matrix.mulVecLin W).toContinuousLinearMap

private theorem rowCLM_apply (W : Matrix ι η ℝ) (j : ι) (y : η → ℝ) :
    rowCLM W j y = (W *ᵥ y) j := (rfl)

/-- The dual norm of a difference of rows of `W` on `η → ℝ` with the sup norm is the `ℓ¹` norm
of that difference. -/
private theorem norm_rowCLM_sub_rowCLM (W : Matrix ι η ℝ) (i j : ι) :
    ‖rowCLM W i - rowCLM W j‖ = ∑ p, |W i p - W j p| := by
  classical
  rw [StrongDual.norm_eq_sum_norm_apply_single]
  simp [rowCLM_apply, Real.norm_eq_abs]

/-- The matrix classifier `y ↦ W *ᵥ y + b` is the affine classifier of the rows of `W`. -/
private theorem affine_eq_rowCLM (W : Matrix ι η ℝ) (b : ι → ℝ) :
    (fun y => W *ᵥ y + b) = fun y j => rowCLM W j y + b j := by
  ext y j
  simp [rowCLM_apply]

/-- **Exact certificate for a matrix classifier in the sup norm.** For `r > 0`, the classifier
`y ↦ W *ᵥ y + b` on `η → ℝ` is certified on the sup-norm ball of radius `r` about `x` with class
`i` if and only if every gap `g_j = (W *ᵥ x + b) i - (W *ᵥ x + b) j` with `j ≠ i` is positive
and at least `r * ∑ p, |W i p - W j p|`, the `ℓ¹` norm of the row difference. -/
theorem certifiedOn_ball_mulVec_add_iff {x : η → ℝ} {r : ℝ} (hr : 0 < r) :
    CertifiedOn (fun y => W *ᵥ y + b) (ball x r) i ↔
      ∀ j, j ≠ i → 0 < (W *ᵥ x + b) i - (W *ᵥ x + b) j ∧
        r * ∑ p, |W i p - W j p| ≤ (W *ᵥ x + b) i - (W *ᵥ x + b) j := by
  rw [affine_eq_rowCLM]
  simpa [rowCLM_apply, norm_rowCLM_sub_rowCLM] using
    certifiedOn_ball_affine_iff (φ := rowCLM W) (b := b) (i := i) (x := x) hr

/-- **Certified radius of a matrix classifier in the sup norm.** The certified radius of
`y ↦ W *ᵥ y + b` at `x : η → ℝ` for class `i` and the sup norm is the infimum over `j ≠ i` of the
gap, truncated at `0`, divided by the `ℓ¹` norm `∑ p, |W i p - W j p|` of the row difference. -/
theorem certifiedRadius_mulVec_add {x : η → ℝ} :
    certifiedRadius (fun y => W *ᵥ y + b) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((W *ᵥ x + b) i - (W *ᵥ x + b) j) /
        ENNReal.ofReal (∑ p, |W i p - W j p|) := by
  rw [affine_eq_rowCLM, certifiedRadius_affine]
  simp [rowCLM_apply, ← ofReal_norm, norm_rowCLM_sub_rowCLM]

/-- The matrix classifier `y ↦ W *ᵥ ofLp y + b` on Euclidean space is the affine classifier of the
inner products with the rows of `W`. -/
private theorem affine_eq_innerSL (W : Matrix ι η ℝ) (b : ι → ℝ) :
    (fun y : EuclideanSpace ℝ η => W *ᵥ ofLp y + b) =
      fun y j => innerSL ℝ (toLp 2 (W j)) y + b j := by
  ext y j
  simp [innerSL_toLp_row_apply]

/-- The dual norm of a difference of rows of `W` on Euclidean space is the `ℓ²` norm of that
difference. -/
private theorem norm_innerSL_sub_innerSL (W : Matrix ι η ℝ) (i j : ι) :
    ‖innerSL ℝ (toLp 2 (W i)) - innerSL ℝ (toLp 2 (W j))‖ = ‖toLp 2 (W i - W j)‖ := by
  rw [← map_sub, ← WithLp.toLp_sub, innerSL_apply_norm]

/-- **Exact certificate for a matrix classifier in `ℓ²`.** For `r > 0`, the classifier
`y ↦ W *ᵥ ofLp y + b` on `EuclideanSpace ℝ η` is certified on the ball of radius `r` about `x` with
class `i` if and only if every gap `g_j` with `j ≠ i` is positive and at least
`r * ‖toLp 2 (W i - W j)‖`, the `ℓ²` norm of the row difference. -/
theorem certifiedOn_ball_mulVec_ofLp_add_iff {x : EuclideanSpace ℝ η} {r : ℝ} (hr : 0 < r) :
    CertifiedOn (fun y : EuclideanSpace ℝ η => W *ᵥ ofLp y + b) (ball x r) i ↔
      ∀ j, j ≠ i → 0 < (W *ᵥ ofLp x + b) i - (W *ᵥ ofLp x + b) j ∧
        r * ‖toLp 2 (W i - W j)‖ ≤ (W *ᵥ ofLp x + b) i - (W *ᵥ ofLp x + b) j := by
  rw [affine_eq_innerSL, certifiedOn_ball_affine_iff hr]
  simp [innerSL_toLp_row_apply, norm_innerSL_sub_innerSL]

/-- **Certified radius of a matrix classifier in `ℓ²`.** The certified radius of
`y ↦ W *ᵥ ofLp y + b` at `x : EuclideanSpace ℝ η` for class `i` and the Euclidean norm is the
infimum over `j ≠ i` of the gap, truncated at `0`, divided by the `ℓ²` norm of the row
difference. -/
theorem certifiedRadius_mulVec_ofLp_add {x : EuclideanSpace ℝ η} :
    certifiedRadius (fun y : EuclideanSpace ℝ η => W *ᵥ ofLp y + b) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((W *ᵥ ofLp x + b) i - (W *ᵥ ofLp x + b) j) /
        ‖toLp 2 (W i - W j)‖ₑ := by
  rw [affine_eq_innerSL, certifiedRadius_affine]
  simp only [← ofReal_norm, norm_innerSL_sub_innerSL]
  simp [innerSL_toLp_row_apply]

end Matrix

section Identity

variable {ι : Type*} [Fintype ι]

/-- **Certified radius of the identity classifier in `ℓ²`.** The certified radius of the identity
classifier `y ↦ y` on `EuclideanSpace ℝ ι` with class `i` at `x` is the infimum in `ℝ≥0∞` of
`max 0 (x i - x j) / √2` over the rivals `j ≠ i`, so it is `⊤` when `i` has no rival. When `x`
predicts `i` and `i` has a rival, it is the Euclidean distance from `x` to the nearest tie
hyperplane `y i = y j` with `j ≠ i`; when `x` does not predict `i`, it is `0`. -/
theorem certifiedRadius_ofLp_eq_iInf (x : EuclideanSpace ℝ ι) (i : ι) :
    certifiedRadius (fun y : EuclideanSpace ℝ ι => ofLp y) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((x i - x j) / √2) := by
  classical
  have h := certifiedRadius_mulVec_ofLp_add (W := (1 : Matrix ι ι ℝ)) (b := 0) (x := x) (i := i)
  simp only [one_mulVec, add_zero] at h
  rw [h]
  refine iInf_congr fun j ↦ iInf_congr fun hj ↦ ?_
  have hrow (k : ι) : (1 : Matrix ι ι ℝ) k = Pi.single k 1 := funext fun _ ↦ one_eq_pi_single
  rw [hrow, hrow, toLp_sub, PiLp.toLp_single, PiLp.toLp_single, ← ofReal_norm,
    EuclideanSpace.norm_single_one_sub_single_one hj, ENNReal.ofReal_div_of_pos (by positivity)]

/-- **Certified radius of the identity classifier in the sup norm.** The certified radius of the
identity classifier `y ↦ y` on `ι → ℝ`, with the sup norm, with class `i` at `x` is the infimum in
`ℝ≥0∞` of `max 0 (x i - x j) / 2` over the rivals `j ≠ i`, so it is `⊤` when `i` has no rival. -/
theorem certifiedRadius_id_eq_iInf (x : ι → ℝ) (i : ι) :
    certifiedRadius (fun y : ι → ℝ => y) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((x i - x j) / 2) := by
  classical
  have h := certifiedRadius_mulVec_add (W := (1 : Matrix ι ι ℝ)) (b := 0) (x := x) (i := i)
  simp only [one_mulVec, add_zero] at h
  rw [h]
  refine iInf_congr fun j ↦ iInf_congr fun hj ↦ ?_
  simp only [one_eq_pi_single]
  rw [Fintype.sum_abs_pi_single_sub_pi_single hj.symm, abs_one, two_nsmul, one_add_one_eq_two,
    ← ENNReal.ofReal_div_of_pos two_pos]

end Identity

end TauCeti
