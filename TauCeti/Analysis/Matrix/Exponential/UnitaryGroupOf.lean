/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# The exponential and local logarithm of the unitary Lie algebra of a Hermitian form

Let `J` be a complex matrix, the Gram matrix of a Hermitian form, and let `𝔲(J)` be its unitary
Lie algebra `Matrix.unitaryLieAlgebraOf J`. The matrix exponential maps `𝔲(J)` into the unitary
group `Matrix.unitaryGroupOf J`. Conversely, on the open Frobenius ball `‖g - 1‖ < 1 / 2` about
the identity in `Matrix.unitaryGroupOf J`, the Banach-algebra logarithm `NormedSpace.log` lands in
`𝔲(J)` (`TauCeti.log_mem_unitaryLieAlgebraOf`), providing a local inverse `TauCeti.logU` to
`TauCeti.expU` with norm bound `‖logU g‖ ≤ -log (1 - ‖g - 1‖) ≤ 2 ‖g - 1‖`.

## Main definitions

* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of
  `Matrix.unitaryGroupOf J`.
* `TauCeti.logU`: the matrix logarithm of an element `g ∈ Matrix.unitaryGroupOf J` with
  Frobenius distance `‖g - 1‖ < 1 / 2` from the identity, as an element of `𝔲(J)`.

## Main results

* `TauCeti.hasDerivAt_const_mul_expU_smul_const`: the derivative of the curve
  `s ↦ g * expU (s • Y)`.
* `TauCeti.log_mem_unitaryLieAlgebraOf`: `NormedSpace.log g ∈ 𝔲(J)` when `‖g - 1‖ < 1 / 2`.
* `TauCeti.expU_logU` and `TauCeti.logU_expU`: `logU` and `expU` are mutually inverse near `1`
  and `0`.
* `TauCeti.norm_logU_le_neg_log_one_sub` and `TauCeti.norm_logU_le`: Frobenius norm bounds on
  `logU g`.
* `TauCeti.logU_inv`: `logU g⁻¹ = -logU g` when both `g` and `g⁻¹` lie in the radius-`1 / 2` ball.

## Provenance

Adapted from `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.DiscreteSeries.exp_logOneAdd`, `New.DiscreteSeries.logOneAdd_mem_unitaryLie`, and
`New.DiscreteSeries.norm_logOneAdd_le` (`src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean`)
of `grh-lean` (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the sign-matrix group `U (signMatrix ε)` to
`Matrix.unitaryGroupOf J` for an arbitrary Gram matrix `J` and expressed via Mathlib's
`NormedSpace.log`.
-/

public section

section Operator

open Matrix
open scoped Matrix.Norms.Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The exponential of an element of `𝔲(J)`, as an element of the unitary group
`U(J) = Matrix.unitaryGroupOf J`: the unit `TauCeti.expUnit X` of the matrix algebra. -/
noncomputable def expU (X : unitaryLieAlgebraOf J) : Matrix.unitaryGroupOf J :=
  ⟨expUnit (X : Matrix n n ℂ), by
    have h : SemiconjBy J (X : Matrix n n ℂ) (-(X : Matrix n n ℂ)ᴴ) := by
      -- `SemiconjBy` unfolds to this commutation relation.
      change J * (X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᴴ * J
      rw [neg_mul, conjTranspose_coe_unitaryLieAlgebraOf, neg_neg]
    have key := h.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg] at key
    -- Restate `key` with the exponential of `Xᴴ`, so `Matrix.exp_conjTranspose` applies.
    have key2 : NormedSpace.exp ((X : Matrix n n ℂ)ᴴ) * J
        * NormedSpace.exp (X : Matrix n n ℂ) = J := key
    rw [Matrix.exp_conjTranspose] at key2
    rw [Matrix.mem_unitaryGroupOf_iff, expUnit_coe, star_eq_conjTranspose]
    exact key2⟩

/-- The matrix underlying `expU X` is the matrix exponential of `X`. -/
@[simp]
theorem coe_expU (X : unitaryLieAlgebraOf J) :
    (expU X).val.val = NormedSpace.exp (X : Matrix n n ℂ) :=
  expUnit_coe _

/-- The exponential of `0 ∈ 𝔲(J)` is the identity of `U(J)`. -/
@[simp]
theorem expU_zero : expU (0 : unitaryLieAlgebraOf J) = 1 := by
  ext
  simp

/-- The derivative of the curve `s ↦ g * expU (s • Y)` in `U(J)`: at time `t` it is the
value of the curve times `Y`. -/
theorem hasDerivAt_const_mul_expU_smul_const (Y : unitaryLieAlgebraOf J)
    (g : Matrix.unitaryGroupOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val)
      ((g * expU (t • Y)).val.val * (Y : Matrix n n ℂ)) t := by
  have key : HasDerivAt (fun s : ℝ ↦ g.val.val * NormedSpace.exp (s • (Y : Matrix n n ℂ)))
      (g.val.val * (NormedSpace.exp (t • (Y : Matrix n n ℂ)) * (Y : Matrix n n ℂ))) t :=
    (hasDerivAt_exp_smul_const (Y : Matrix n n ℂ) t).const_mul _
  refine (key.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  simp [Matrix.mul_assoc]

end TauCeti

end Operator

namespace TauCeti

section FrobeniusLog

open Matrix
open scoped Matrix.Norms.Frobenius

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

private local instance : CompleteSpace (Matrix n n ℂ) :=
  FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)

/-- The Frobenius-norm exponential agrees with the `ℓ∞` operator-norm exponential on finite
complex matrices, as both topologies agree with the product topology. -/
private theorem exp_frobenius_eq_exp_operator (X : Matrix n n ℂ) :
    @NormedSpace.exp (Matrix n n ℂ) _ _ (by infer_instance) X =
      @NormedSpace.exp (Matrix n n ℂ) _ _
        (let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ); inferInstance) X := by
  have hf := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hcont : @Continuous (Matrix n n ℂ) (Matrix n n ℂ)
      (by infer_instance)
      (let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ); inferInstance) id := by
    let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
    exact continuous_id
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := n) (α := ℂ)
  let _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  have ho := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  exact (hf.map (AddMonoidHom.id _) hcont).unique ho

/-- On the open unit Frobenius ball about `1`, `exp (log M) = M`. -/
private theorem exp_log_of_norm_sub_one_lt_one {M : Matrix n n ℂ} (hM : ‖M - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log M) = M := by
  have hball : Metric.ball (1 : Matrix n n ℂ) 1 = Metric.eball (1 : Matrix n n ℂ) 1 := by
    ext x
    simp [Metric.mem_ball, Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one]
  have hlog : AnalyticOnNhd ℝ (NormedSpace.log : Matrix n n ℂ → Matrix n n ℂ)
      (Metric.ball 1 1) := by
    rw [hball]
    exact (NormedSpace.log_hasFPowerSeriesOnBall ℝ (Matrix n n ℂ)).analyticOnNhd
  have hcomp : AnalyticOnNhd ℝ (fun x : Matrix n n ℂ ↦ NormedSpace.exp (NormedSpace.log x))
      (Metric.ball 1 1) :=
    fun x hx ↦ (NormedSpace.exp_analytic (NormedSpace.log x)).comp (hlog x hx)
  exact hcomp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball (1 : Matrix n n ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (NormedSpace.eventually_exp_log (Matrix n n ℂ)) (by rwa [Metric.mem_ball, dist_eq_norm])

/-- On the open Frobenius ball of radius `log 2` about `0`, `log (exp X) = X`. -/
private theorem log_exp_of_norm_lt_log_two {X : Matrix n n ℂ} (hX : ‖X‖ < Real.log 2) :
    NormedSpace.log (NormedSpace.exp X) = X := by
  have hball : Metric.ball (1 : Matrix n n ℂ) 1 = Metric.eball (1 : Matrix n n ℂ) 1 := by
    ext x
    simp [Metric.mem_ball, Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one]
  have hlog : AnalyticOnNhd ℝ (NormedSpace.log : Matrix n n ℂ → Matrix n n ℂ)
      (Metric.ball 1 1) := by
    rw [hball]
    exact (NormedSpace.log_hasFPowerSeriesOnBall ℝ (Matrix n n ℂ)).analyticOnNhd
  have hexp_mem : ∀ Y ∈ Metric.ball (0 : Matrix n n ℂ) (Real.log 2),
      NormedSpace.exp Y ∈ Metric.ball (1 : Matrix n n ℂ) 1 := fun Y hY ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hY
    rw [Metric.mem_ball, dist_eq_norm]
    have hY' : ‖NormedSpace.exp Y - 1‖ ≤ Real.exp ‖Y‖ - 1 := by
      have hm := (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Y)
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul] at hm
      have hr : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * ‖Y‖ ^ (k + 1))
          (Real.exp ‖Y‖ - 1) := by
        simpa [← Real.exp_eq_exp_ℝ] using
          (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖Y‖)
      exact hm.norm_le_of_bounded hr fun k ↦ by
        rw [norm_smul_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' Y k.succ_pos) (by positivity)
    linarith [Real.exp_lt_exp.mpr hY, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  have hcomp : AnalyticOnNhd ℝ (fun Y : Matrix n n ℂ ↦ NormedSpace.log (NormedSpace.exp Y))
      (Metric.ball 0 (Real.log 2)) :=
    fun Y hY ↦ (hlog _ (hexp_mem Y hY)).comp (NormedSpace.exp_analytic Y)
  exact hcomp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball (0 : Matrix n n ℂ) (Real.log 2)).isPreconnected
    (Metric.mem_ball_self (Real.log_pos one_lt_two))
    (NormedSpace.eventually_log_exp (Matrix n n ℂ)) (by rwa [Metric.mem_ball, dist_zero_right])

/-- For `‖M - 1‖ < 1` in Frobenius norm, `‖log M‖ ≤ -Real.log (1 - ‖M - 1‖)`. -/
private theorem norm_log_le_neg_log_one_sub {M : Matrix n n ℂ} (hM : ‖M - 1‖ < 1) :
    ‖NormedSpace.log M‖ ≤ -Real.log (1 - ‖M - 1‖) := by
  have hreal : HasSum (fun k : ℕ ↦ ‖M - 1‖ ^ k / (k : ℝ)) (-Real.log (1 - ‖M - 1‖)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖M - 1‖)
      (by rwa [abs_of_nonneg (norm_nonneg _)])
    exact (hasSum_nat_add_iff' 1).mp (by simpa [Nat.cast_add_one] using h)
  refine (NormedSpace.hasSum_log_of_norm_sub_one_lt_one ℝ hM).norm_le_of_bounded hreal fun k ↦ ?_
  rcases k with _ | k
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' (M - 1) k.succ_pos) (Nat.cast_nonneg _)

/-- For `‖M - 1‖ < 1` in Frobenius norm, `(log M)ᴴ = log Mᴴ`. -/
private theorem log_conjTranspose_of_norm_sub_one_lt_one {M : Matrix n n ℂ} (hM : ‖M - 1‖ < 1) :
    (NormedSpace.log M)ᴴ = NormedSpace.log Mᴴ := by
  have hM' : ‖Mᴴ - 1‖ < 1 := by
    rw [← conjTranspose_one, ← conjTranspose_sub, ← star_eq_conjTranspose, norm_star]
    exact hM
  let adj : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap
  have h1 :=
    (NormedSpace.hasSum_log_of_norm_sub_one_lt_one ℝ hM).map adj.toAddMonoidHom adj.continuous
  refine h1.unique ((NormedSpace.hasSum_log_of_norm_sub_one_lt_one ℝ hM').congr_fun fun k ↦ ?_)
  simp [adj, star_eq_conjTranspose]

/-- For `‖M - 1‖ < 2⁻¹` in Frobenius norm, `log M⁻¹ = -log M`. -/
private theorem log_inv_of_norm_sub_one_lt_half {M : Matrix n n ℂ} (hM : ‖M - 1‖ < 2⁻¹) :
    NormedSpace.log M⁻¹ = -NormedSpace.log M := by
  have h1 : ‖M - 1‖ < 1 := hM.trans (by norm_num)
  have hlog_lt : ‖-NormedSpace.log M‖ < Real.log 2 := by
    rw [norm_neg]
    calc ‖NormedSpace.log M‖ ≤ -Real.log (1 - ‖M - 1‖) := norm_log_le_neg_log_one_sub h1
      _ < -Real.log (2⁻¹ : ℝ) := neg_lt_neg (Real.log_lt_log (by norm_num) (by linarith))
      _ = Real.log 2 := by rw [Real.log_inv, neg_neg]
  have hexp_neg : NormedSpace.exp (-NormedSpace.log M) = M⁻¹ := by
    have hmul : NormedSpace.exp (-NormedSpace.log M) * M = 1 := by
      have hcomm : Commute (-NormedSpace.log M) (NormedSpace.log M) := (Commute.refl _).neg_left
      conv_rhs => rw [← NormedSpace.exp_zero (𝔸 := Matrix n n ℂ),
        ← neg_add_cancel (NormedSpace.log M),
        Matrix.exp_add_of_commute _ _ hcomm, exp_log_of_norm_sub_one_lt_one h1]
    exact (Matrix.inv_eq_left_inv hmul).symm
  rw [← hexp_neg, log_exp_of_norm_lt_log_two hlog_lt]

/-- On the open unit Frobenius ball about `1`, `SemiconjBy J A B` passes to logarithms. -/
private theorem semiconjBy_log_of_norm_sub_one_lt_one {A B : Matrix n n ℂ}
    (hJ : SemiconjBy J A B) (hA : ‖A - 1‖ < 1) (hB : ‖B - 1‖ < 1) :
    SemiconjBy J (NormedSpace.log A) (NormedSpace.log B) := by
  have hsub : SemiconjBy J (A - 1) (B - 1) := by
    rw [SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, hJ.eq]
  have hL := (NormedSpace.hasSum_log_of_norm_sub_one_lt_one ℝ hA).mul_left J
  have hR := (NormedSpace.hasSum_log_of_norm_sub_one_lt_one ℝ hB).mul_right J
  exact hL.unique (hR.congr_fun fun k ↦ by
    rw [mul_smul_comm, smul_mul_assoc, (hsub.pow_right k).eq])

/-- If `g ∈ Matrix.unitaryGroupOf J` lies within Frobenius distance `1 / 2` of the identity, then
its Banach-algebra logarithm `NormedSpace.log g` lies in the unitary Lie algebra `𝔲(J)`. -/
theorem log_mem_unitaryLieAlgebraOf (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    NormedSpace.log (g.val.val : Matrix n n ℂ) ∈ Matrix.unitaryLieAlgebraOf J := by
  set M : Matrix n n ℂ := g.val.val
  have h1 : ‖M - 1‖ < 1 := hg.trans (by norm_num)
  have hinv_sub : ‖M⁻¹ - 1‖ < 1 := by
    have hmul : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit)
    have heq : M⁻¹ - 1 = -(M - 1) - (M⁻¹ - 1) * (M - 1) := by
      have h : (M⁻¹ - 1) * (1 + (M - 1)) = -(M - 1) := by
        rw [add_sub_cancel, sub_mul, one_mul, hmul]
        abel
      rw [mul_add, mul_one] at h
      exact eq_sub_of_add_eq h
    have hbound : ‖M⁻¹ - 1‖ ≤ ‖M - 1‖ + ‖M⁻¹ - 1‖ * ‖M - 1‖ :=
      calc ‖M⁻¹ - 1‖ = ‖-(M - 1) - (M⁻¹ - 1) * (M - 1)‖ := congrArg norm heq
        _ ≤ ‖-(M - 1)‖ + ‖(M⁻¹ - 1) * (M - 1)‖ := norm_sub_le _ _
        _ ≤ ‖M - 1‖ + ‖M⁻¹ - 1‖ * ‖M - 1‖ := add_le_add (norm_neg _).le (norm_mul_le _ _)
    nlinarith [norm_nonneg (M⁻¹ - 1)]
  have hinv_lt : ‖(M⁻¹)ᴴ - 1‖ < 1 := by
    rw [← conjTranspose_one, ← conjTranspose_sub, ← star_eq_conjTranspose, norm_star]
    exact hinv_sub
  have hform : Mᴴ * J * M = J := by
    simpa only [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using g.property
  have hsemi : SemiconjBy J M (M⁻¹)ᴴ := by
    rw [SemiconjBy]
    have hinv : (M⁻¹)ᴴ * Mᴴ = 1 := by
      rw [← conjTranspose_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit),
        conjTranspose_one]
    calc J * M = (M⁻¹)ᴴ * (Mᴴ * J * M) := by simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = (M⁻¹)ᴴ * J := by rw [hform]
  have hlog := semiconjBy_log_of_norm_sub_one_lt_one hsemi h1 hinv_lt
  rw [← log_conjTranspose_of_norm_sub_one_lt_one hinv_sub,
    log_inv_of_norm_sub_one_lt_half hg, conjTranspose_neg] at hlog
  rw [Matrix.mem_unitaryLieAlgebraOf_iff]
  have hlog' : J * NormedSpace.log M = -(NormedSpace.log M)ᴴ * J := hlog.eq
  rw [neg_mul] at hlog'
  exact neg_eq_iff_eq_neg.mp hlog'.symm

/-- The local matrix logarithm `logU : U(J) → 𝔲(J)` on the open Frobenius ball `‖g - 1‖ < 1 / 2`
about the identity. -/
noncomputable def logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) : Matrix.unitaryLieAlgebraOf J :=
  ⟨NormedSpace.log (g.val.val : Matrix n n ℂ), log_mem_unitaryLieAlgebraOf g hg⟩

/-- The matrix underlying `logU g hg` is `NormedSpace.log g`. -/
@[simp]
theorem coe_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) =
      NormedSpace.log (g.val.val : Matrix n n ℂ) := by
  simp [logU]

/-- The logarithm of the identity in `Matrix.unitaryGroupOf J` is `0`. -/
@[simp]
theorem logU_one (h1 : ‖((1 : Matrix.unitaryGroupOf J).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (1 : Matrix.unitaryGroupOf J) h1 = 0 := by
  ext
  simp [NormedSpace.log_one]

/-- On the open Frobenius ball `‖g - 1‖ < 1 / 2`, `expU` inverts `logU`. -/
theorem expU_logU (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    expU (logU g hg) = g := by
  ext i j
  have h : (expU (logU g hg)).val.val = (g.val.val : Matrix n n ℂ) := by
    rw [coe_expU, coe_logU, ← exp_frobenius_eq_exp_operator,
      exp_log_of_norm_sub_one_lt_one (hg.trans (by norm_num))]
  exact congrFun (congrFun h i) j

/-- For `X ∈ 𝔲(J)` with Frobenius norm `‖X‖ < log 2` and `‖exp X - 1‖ < 1 / 2`, `logU` inverts
`expU`. -/
theorem logU_expU (X : Matrix.unitaryLieAlgebraOf J) (hX : ‖(X : Matrix n n ℂ)‖ < Real.log 2)
    (hX' : ‖((expU X).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU (expU X) hX' = X := by
  ext i j
  have h : ((logU (expU X) hX' : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) =
      (X : Matrix n n ℂ) := by
    rw [coe_logU, coe_expU, ← exp_frobenius_eq_exp_operator, log_exp_of_norm_lt_log_two hX]
  exact congrFun (congrFun h i) j

/-- Sharp logarithmic bound on the Frobenius norm of `logU g`. -/
theorem norm_logU_le_neg_log_one_sub (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      -Real.log (1 - ‖(g.val.val : Matrix n n ℂ) - 1‖) :=
  norm_log_le_neg_log_one_sub (hg.trans (by norm_num))

/-- Linear bound on the Frobenius norm of `logU g`: for `‖g - 1‖ < 1 / 2`,
`‖logU g‖ ≤ 2 ‖g - 1‖`. -/
theorem norm_logU_le (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    ‖((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ)‖ ≤
      2 * ‖(g.val.val : Matrix n n ℂ) - 1‖ := by
  set r : ℝ := ‖(g.val.val : Matrix n n ℂ) - 1‖
  have hr_pos : 0 < 1 - r := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hr_pos
  refine (norm_logU_le_neg_log_one_sub g hg).trans ?_
  have hdiv : (1 - r)⁻¹ - 1 ≤ 2 * r := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hr_pos]
    nlinarith [norm_nonneg ((g.val.val : Matrix n n ℂ) - 1)]
  linarith

/-- On the radius-`1 / 2` Frobenius ball, `logU` sends inverses to negatives. -/
theorem logU_inv (g : Matrix.unitaryGroupOf J)
    (hg : ‖(g.val.val : Matrix n n ℂ) - 1‖ < 2⁻¹)
    (hg' : ‖((g⁻¹).val.val : Matrix n n ℂ) - 1‖ < 2⁻¹) :
    logU g⁻¹ hg' = -logU g hg := by
  ext i j
  have hinv : ((g⁻¹).val.val : Matrix n n ℂ) = (g.val.val : Matrix n n ℂ)⁻¹ := by
    have hmul : ((g⁻¹).val.val : Matrix n n ℂ) * (g.val.val : Matrix n n ℂ) = 1 := by
      simpa only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_one, Units.val_one] using
        congrArg (fun u : Matrix.unitaryGroupOf J ↦ u.val.val) (inv_mul_cancel g)
    exact (Matrix.inv_eq_left_inv hmul).symm
  have h : ((logU g⁻¹ hg' : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) =
      -((logU g hg : Matrix.unitaryLieAlgebraOf J) : Matrix n n ℂ) := by
    rw [coe_logU, coe_logU, hinv, log_inv_of_norm_sub_one_lt_half hg]
  exact congrFun (congrFun h i) j

end FrobeniusLog

end TauCeti
