/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Data.ENNReal.Holder
import TauCeti.LinearAlgebra.Dimension.LinearMap

/-!
# Diagonal matrices between finite `Lᵖ` products

For a finite family `σ` of scalars, `TauCeti.matrixCLM q p (Matrix.diagonal σ)` is the diagonal
operator `D_σ x = (σᵢ xᵢ)ᵢ` from `ℓ^q(ι)` to `ℓ^p(ι)` (`TauCeti.matrixCLM_diagonal_apply`). Its rank
is the number of nonzero `σᵢ` (`TauCeti.rank_matrixCLM_diagonal`). Its norm depends on the order of
the two exponents.

* If `p ≤ q` and `1/p = 1/r + 1/q`, Hölder's inequality gives `‖D_σ‖ ≤ ‖σ‖_r`
  (`TauCeti.norm_matrixCLM_diagonal_le`). Over `ℝ` or `ℂ` this is an equality
  (`TauCeti.norm_matrixCLM_diagonal`): for `r < ∞` it is attained at `x = (|σᵢ|^(r/q))ᵢ`. The
  estimate behind this, for the vectors `(|σᵢ|^(r/q) eᵢ)ᵢ` with `|eᵢ| ≤ 1`, is
  `TauCeti.rpow_sum_le_of_norm_matrixCLM_diagonal_le`.
* If `q ≤ p`, then `‖D_σ‖ = max |σᵢ|` (`TauCeti.norm_matrixCLM_diagonal_of_le`).
-/

public section

open Finset
open scoped ENNReal
open WithLp (toLp ofLp)

namespace TauCeti

variable {𝕜 ι : Type*} [Fintype ι] {p q : ℝ≥0∞}

/-- The operator `matrixCLM q p (Matrix.diagonal σ)` multiplies the `i`-th coordinate by `σ i`. -/
theorem matrixCLM_diagonal_apply {R : Type*} [CommRing R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousMul R] [DecidableEq ι] (σ : ι → R) (x : PiLp q fun _ : ι ↦ R) :
    matrixCLM q p (Matrix.diagonal σ) x = toLp p fun i ↦ σ i * x i := by
  ext i
  simp [Matrix.mulVec_diagonal]

/-- The rank of a diagonal operator between finite `Lᵖ` products is the number of nonzero diagonal
entries. -/
theorem rank_matrixCLM_diagonal [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    [DecidableEq ι] [DecidableEq 𝕜] (σ : ι → 𝕜) :
    (matrixCLM q p (Matrix.diagonal σ)).rank = Fintype.card {i // σ i ≠ 0} := by
  have h : (matrixCLM q p (Matrix.diagonal σ)).toLinearMap =
      (WithLp.linearEquiv p 𝕜 (ι → 𝕜)).symm.toLinearMap ∘ₗ
        (Matrix.diagonal σ).mulVecLin ∘ₗ (WithLp.linearEquiv q 𝕜 (ι → 𝕜)).toLinearMap := by
    ext x : 1
    simp [Matrix.toLpLin_apply]
  rw [h, LinearMap.rank_equiv_comp_comp, LinearMap.rank_diagonal]

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A diagonal operator from `ℓ^q` to `ℓ^p` has norm at most the `ℓ^r` norm of its diagonal, for
`1/p = 1/r + 1/q`. -/
theorem norm_matrixCLM_diagonal_le (r : ℝ≥0∞) [r.HolderTriple q p] (σ : ι → 𝕜) :
    ‖matrixCLM q p (Matrix.diagonal σ)‖ ≤ ‖toLp r σ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (PiLp.norm_nonneg' _) fun x ↦ by
    simpa [matrixCLM_diagonal_apply] using PiLp.norm_toLp_smul_le r q (r := p) σ (ofLp x)

/-- A diagonal operator from `ℓ^q` to `ℓ^p` with `q ≤ p` has as norm the largest modulus of its
diagonal entries. -/
theorem norm_matrixCLM_diagonal_of_le (hqp : q ≤ p) (σ : ι → 𝕜) :
    ‖matrixCLM q p (Matrix.diagonal σ)‖ = ‖σ‖ := by
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · refine (PiLp.norm_le_mul_of_forall_norm_le_mul (y := toLp p (ofLp x)) (C := ‖σ‖)
      fun i ↦ ?_).trans ?_
    · simpa [matrixCLM_diagonal_apply] using
        mul_le_mul_of_nonneg_right (norm_le_pi_norm σ i) (norm_nonneg (x i))
    · gcongr
      exact x.norm_toLp_ofLp_le_of_le (zero_lt_one.trans_le hq).ne' hqp
  · have h := (matrixCLM q p (Matrix.diagonal σ)).le_opNorm (PiLp.single q i (1 : 𝕜))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ ((PiLp.norm_apply_le _ i).trans h)
    rw [matrixCLM_diagonal_apply]
    simp

end NontriviallyNormedField

section RCLike

variable [RCLike 𝕜]

/-- The identity of exponents behind `norm_toLp_mul_weight_mul`. -/
private theorem mul_rpow_mul_rpow_eq {P R t a b : ℝ} (hP : 0 < P) (hR : 0 < R)
    (h : P⁻¹ = R⁻¹ + t) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * (a ^ (R * t) * b)) ^ P = a ^ R * b ^ P := by
  have hexp : (1 + R * t) * P = R := by
    have : 1 + R * t = R * P⁻¹ := by rw [h, mul_add, mul_inv_cancel₀ hR.ne']
    rw [this, inv_mul_cancel_right₀ hP.ne']
  rw [← mul_assoc, Real.mul_rpow (by positivity) hb]
  nth_rewrite 1 [← Real.rpow_one a]
  rw [← Real.rpow_add_of_nonneg ha zero_le_one (by positivity), ← Real.rpow_mul ha, hexp]

/-- The norm of `(σᵢ |σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^p`, for `1/p = 1/r + 1/q`. -/
private theorem norm_toLp_mul_weight_mul {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hR : 0 < r.toReal)
    (hinv : p.toReal⁻¹ = r.toReal⁻¹ + q.toReal⁻¹) (σ e : ι → 𝕜) :
    ‖toLp p fun i ↦ σ i * (((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i)‖ =
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [PiLp.norm_eq_sum hP, one_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_rpow_mul_rpow_eq hP hR hinv (by positivity) (norm_nonneg _) (norm_nonneg _),
    norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

/-- The norm of `(|σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^q`, for `|eᵢ| ≤ 1` and `p ≤ q`. -/
private theorem norm_toLp_weight_mul_le {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hpq : p ≤ q)
    (σ : ι → 𝕜) {e : ι → 𝕜} (he : ∀ i, ‖e i‖ ≤ 1) :
    ‖toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i‖ ≤
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ q.toReal⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa [PiLp.norm_eq_ciSup] using Real.iSup_le he zero_le_one
  have hpq' := ENNReal.toReal_mono hq hpq
  have hQ : 0 < q.toReal := hP.trans_le hpq'
  rw [PiLp.norm_eq_sum hQ, one_div]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
    (by positivity)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel_right₀ hQ.ne']
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (he i) hP.le hpq'

variable [DecidableEq ι]

/-- The test vector for lower bounds on the norm of a diagonal operator from `ℓ^q` to `ℓ^p`, for
`1/p = 1/r + 1/q` with `p > 0` and `r < ∞`. If `|eᵢ| ≤ 1` for all `i` and `D_σ` stretches the vector
`(|σᵢ|^(r/q) eᵢ)ᵢ` by a factor of at most `c`, then `(∑ᵢ |σᵢ|^r |eᵢ|^p)^(1/r) ≤ c`. -/
theorem rpow_sum_le_of_norm_matrixCLM_diagonal_le {r : ℝ≥0∞} [r.HolderTriple q p] (hp : p ≠ 0)
    (hr : r ≠ ∞) (σ : ι → 𝕜) {e : ι → 𝕜} (he : ∀ i, ‖e i‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖matrixCLM q p (Matrix.diagonal σ)
        (toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i)‖ ≤
      c * ‖toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i‖) :
    (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ (1 / r.toReal) ≤ c := by
  have hpr : p ≤ r := ENNReal.HolderTriple.le r q p
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hr hpr)
  have hR : 0 < r.toReal := hP.trans_le (ENNReal.toReal_mono hr hpr)
  have hinv := ENNReal.toReal_inv_add_inv_eq_inv hp (ENNReal.HolderTriple.inv_add_inv_eq_inv r q p)
  have hx := norm_toLp_weight_mul_le (r := r) hP (ENNReal.HolderTriple.le q r p) σ he
  have hD : matrixCLM q p (Matrix.diagonal σ)
      (toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i) =
      toLp p fun i ↦ σ i * (((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i) :=
    matrixCLM_diagonal_apply _ _
  rw [hD, norm_toLp_mul_weight_mul hP hR hinv.symm] at h
  set S : ℝ := ∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ by positivity
  rw [one_div]
  rcases hS.eq_or_lt with hS0 | hS0
  · rwa [← hS0, Real.zero_rpow (inv_pos.2 hR).ne']
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hS0 q.toReal⁻¹)
  rw [← Real.rpow_add hS0, hinv]
  exact h.trans (mul_le_mul_of_nonneg_left hx hc)

/-- For `1/p = 1/r + 1/q`, the norm of a diagonal operator from `ℓ^q` to `ℓ^p` is the `ℓ^r` norm of
its diagonal. -/
theorem norm_matrixCLM_diagonal [Fact (1 ≤ p)] [Fact (1 ≤ q)] (r : ℝ≥0∞) [hr : r.HolderTriple q p]
    (σ : ι → 𝕜) : ‖matrixCLM q p (Matrix.diagonal σ)‖ = ‖toLp r σ‖ := by
  refine (norm_matrixCLM_diagonal_le r σ).antisymm ?_
  rcases eq_or_ne r ∞ with rfl | hr'
  · obtain rfl : p = q := by simpa using hr.inv_eq
    rw [norm_matrixCLM_diagonal_of_le le_rfl, PiLp.norm_toLp]
  · have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr0 : r ≠ 0 := (hp0.bot_lt.trans_le (ENNReal.HolderTriple.le r q p)).ne'
    rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hr0 hr')]
    simpa using rpow_sum_le_of_norm_matrixCLM_diagonal_le (q := q) hp0 hr' σ
      (e := 1) (by simp) (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _)

end RCLike

end TauCeti
