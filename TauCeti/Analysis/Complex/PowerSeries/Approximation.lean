/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Approximating holomorphic functions on a disc or bounded set by Taylor polynomials

A holomorphic function on an open disc `ball c s` in `ℂ`, with values in a complex Banach space,
is the uniform limit on every smaller closed disc `closedBall c r`, `r < s`, of the partial sums of
its Taylor series at `c`. These partial sums are polynomial in `z - c`, hence entire. So the
function is uniformly approximated on `closedBall c r` by entire functions. For a scalar entire
function `f : ℂ → ℂ`, its Taylor series at `0` has infinite radius of convergence, giving uniform
approximation by `Polynomial ℂ` on every bounded set `K ⊆ ℂ`
(`Differentiable.exists_polynomial_norm_sub_lt`). By radial dilation, any function continuous on
`closedBall c R` and holomorphic on `ball c R` is first uniformly approximated on `closedBall c R`
by a function holomorphic on a strictly larger open disc `ball c R₁` (`R < R₁`)
(`ContinuousOn.exists_differentiableOn_ball_norm_sub_lt`).

A boundary norm bound gives an explicit geometric bound for the Taylor truncation error on
a smaller closed disc (`TauCeti.norm_sub_taylor_partialSum_le`), including the empty sum and
radius zero. This turns polynomial truncation into a certified uniform approximation.

This is the disc case of Runge's approximation theorem. It is the correction step in the
solution of the inhomogeneous Cauchy–Riemann equation on a disc by exhaustion, where local
solutions on an increasing sequence of discs are made to converge by subtracting entire
approximations of their holomorphic differences.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  proof of Theorem 13.2.
* A. Rainer, *Advanced Complex Analysis*, proof of Theorem 11.1.
-/

public section

open Metric
open scoped NNReal ENNReal

/-- A function continuous on a closed disc `closedBall c R` and holomorphic on the open disc
`ball c R` is uniformly approximated on `closedBall c R` by a function holomorphic on a strictly
larger open disc `ball c R₁` (`R < R₁`). -/
theorem ContinuousOn.exists_differentiableOn_ball_norm_sub_lt {W : Type*}
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] {f : ℂ → W} {c : ℂ} {R ε : ℝ}
    (hc : ContinuousOn f (closedBall c R)) (hd : DifferentiableOn ℂ f (ball c R)) (hε : 0 < ε) :
    ∃ R₁ > R, ∃ g : ℂ → W, DifferentiableOn ℂ g (ball c R₁) ∧
      ∀ z ∈ closedBall c R, ‖f z - g z‖ < ε := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · exact ⟨0, hR, 0, differentiableOn_const 0, by simp [closedBall_eq_empty.2 hR]⟩
  · exact ⟨1, zero_lt_one, fun _ ↦ f c, differentiableOn_const _, by simp [hε]⟩
  · obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall c R).uniformContinuousOn_of_continuous hc) ε hε
    set t : ℝ := min (1 / 2) (δ / (2 * R))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    set r : ℝ := 1 - t
    have hr_pos : 0 < r := by linarith [min_le_left (1 / 2) (δ / (2 * R))]
    have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have ht_norm : ‖1 - (r : ℂ)‖ = t := by
      simp [r, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    refine ⟨R / r, (lt_div_iff₀ hr_pos).mpr (by nlinarith),
      fun z ↦ f (AffineMap.homothety c (r : ℂ) z), ?_, fun z hz ↦ ?_⟩
    · refine hd.comp
        (by simp only [AffineMap.coe_homothety, vsub_eq_sub, vadd_eq_add]; fun_prop :
          DifferentiableOn ℂ (AffineMap.homothety c (r : ℂ)) (ball c (R / r))) fun z hz ↦ ?_
      rw [mem_ball, dist_homothety_center, hr_norm, dist_comm]
      exact (lt_div_iff₀' hr_pos).mp (mem_ball.mp hz)
    · have hrz_mem : AffineMap.homothety c (r : ℂ) z ∈ closedBall c R := by
        rw [mem_closedBall, dist_homothety_center, hr_norm, dist_comm]
        nlinarith [mem_closedBall.mp hz, dist_nonneg (x := z) (y := c)]
      have hdist_lt : dist z (AffineMap.homothety c (r : ℂ) z) < δ := by
        rw [dist_comm, dist_homothety_self, ht_norm, dist_comm]
        calc t * dist z c ≤ (δ / (2 * R)) * R :=
              mul_le_mul (min_le_right _ _) (mem_closedBall.mp hz) dist_nonneg (by positivity)
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ
      simpa [dist_eq_norm] using hδ_bound z hz _ hrz_mem hdist_lt

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- A holomorphic function on an open disc `ball c s` is approximated uniformly on every smaller
closed disc `closedBall c r`, `r < s`, by entire functions. -/
theorem DifferentiableOn.exists_differentiable_norm_sub_lt {h : ℂ → W} {c : ℂ} {r s ε : ℝ}
    (hh : DifferentiableOn ℂ h (ball c s)) (hrs : r < s) (hε : 0 < ε) :
    ∃ P : ℂ → W, Differentiable ℂ P ∧ ∀ z ∈ closedBall c r, ‖h z - P z‖ < ε := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, differentiable_const 0, by simp [closedBall_eq_empty.2 hr]⟩
  -- The Taylor series at `c` converges on `ball c t` and uniformly on `ball c t'`, where
  -- `r < t' < t < s`.
  set t : ℝ≥0 := ((r + s) / 2).toNNReal
  have ht : (t : ℝ) = (r + s) / 2 := Real.coe_toNNReal _ (by linarith)
  set t' : ℝ≥0 := ((3 * r + s) / 4).toNNReal
  have ht' : (t' : ℝ) = (3 * r + s) / 4 := Real.coe_toNNReal _ (by linarith)
  have hps := DifferentiableOn.hasFPowerSeriesOnBall
    (hh.mono (closedBall_subset_ball (by rw [ht]; linarith)))
    (by rw [← NNReal.coe_pos, ht]; linarith)
  have hu := hps.tendstoUniformlyOn (r' := t')
    (ENNReal.coe_lt_coe.2 (by rw [← NNReal.coe_lt_coe, ht, ht']; linarith))
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hu ε hε).exists
  set p := cauchyPowerSeries h c t
  refine ⟨fun z ↦ p.partialSum N (z - c), ?_, fun z hz ↦ ?_⟩
  · -- Each term `y ↦ p k (y, …, y)` of a partial sum is the diagonal of a multilinear map.
    have hd (k : ℕ) : Differentiable ℂ fun y : ℂ ↦ p k fun _ : Fin k ↦ y :=
      ((p k).contDiff.differentiable one_ne_zero).comp
        (differentiable_pi.2 fun _ ↦ differentiable_id)
    exact (Differentiable.fun_sum fun k _ ↦ hd k).comp (differentiable_id.sub_const c)
  · have hz' : ‖z - c‖ < t' := by
      rw [ht']
      linarith [show ‖z - c‖ ≤ r by simpa [dist_eq_norm] using hz]
    simpa [dist_eq_norm] using hN (z - c) (by simpa using hz')

/-- Every entire function `f : ℂ → ℂ` can be approximated uniformly on any bounded set `K ⊆ ℂ` by
polynomials in `Polynomial ℂ`. -/
theorem Differentiable.exists_polynomial_norm_sub_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {K : Set ℂ} (hK : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖f z - p.eval z‖ < ε := by
  obtain ⟨R₀, hR₀⟩ := hK.subset_ball 0
  set R : ℝ≥0 := (max R₀ 0).toNNReal
  have hR : (R : ℝ) = max R₀ 0 := Real.coe_toNNReal _ (le_max_right _ _)
  have hKsub : K ⊆ ball (0 : ℂ) R := fun w hw ↦
    ball_subset_ball (hR ▸ le_max_left _ _) (hR₀ hw)
  have hu := (hf.hasFPowerSeriesOnBall 0 zero_lt_one).tendstoUniformlyOn (r' := R)
    ENNReal.coe_lt_top
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hu ε hε).exists
  set q := cauchyPowerSeries f 0 1
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (q.coeff n) * Polynomial.X ^ n, fun z hz ↦ ?_⟩
  have hq_eval : (∑ n ∈ Finset.range N, Polynomial.C (q.coeff n) * Polynomial.X ^ n).eval z =
      q.partialSum N z := by
    rw [← Polynomial.coe_evalRingHom]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  rw [hq_eval]
  simpa [zero_add, dist_eq_norm, norm_sub_rev] using hN z (hKsub hz)

namespace TauCeti

noncomputable section

open scoped BigOperators

/-- Uniform Taylor remainder on a smaller disk, including the empty partial sum. -/
theorem norm_sub_taylor_partialSum_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (H : ℂ → E) (ρ M r : ℝ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖H q - ∑ n ∈ Finset.range N,
      ((n.factorial : ℂ)⁻¹ * q ^ n) • iteratedDeriv n H 0‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
  have hr : 0 ≤ r := (norm_nonneg q).trans hq
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hM0 := Complex.nonneg_of_forall_mem_sphere_norm_le H hρ.le hM
  let a : ℕ → E := fun n ↦
    ((n.factorial : ℂ)⁻¹ * q ^ n) • iteratedDeriv n H 0
  have hqρ : ‖q‖ < ρ := hq.trans_lt hrρ
  have hqball : q ∈ Metric.ball (0 : ℂ) ρ := by
    exact mem_ball_zero_iff.mpr hqρ
  have hseries : HasSum a (H q) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hH.differentiableOn hqball
    refine hs.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_smul]
  have htail : HasSum (fun n ↦ a (n + N))
      (H q - ∑ n ∈ Finset.range N, a n) :=
    (hasSum_nat_add_iff' N).2 hseries
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hgeom : HasSum (fun n : ℕ ↦ M * (r / ρ) ^ N * (r / ρ) ^ n)
      (M * (r / ρ) ^ N / (1 - r / ρ)) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (hasSum_geometric_of_lt_one ht0 ht1).mul_left (M * (r / ρ) ^ N)
  have hterm (k : ℕ) : ‖a k‖ ≤ M * (r / ρ) ^ k :=
    Complex.norm_taylorCoeff_smul_pow_le H ρ M r hρ hH hM k q hq
  have htail_bound : ‖H q - ∑ n ∈ Finset.range N, a n‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
    apply htail.norm_le_of_bounded hgeom
    intro n
    refine (hterm (n + N)).trans_eq ?_
    rw [pow_add]
    ring
  simpa [a] using htail_bound


end

end TauCeti
