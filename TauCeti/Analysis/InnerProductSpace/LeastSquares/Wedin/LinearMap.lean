/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Perturbation
public import TauCeti.Analysis.InnerProductSpace.SingularValues.ConditionNumber

/-!
# Wedin's perturbation theorem for linear maps

For an injective linear map `A`, the fitted metric bounds control the residual change at
any relative tolerance. If `A.condTwo * ε < 1`, the lower stretch bound for the perturbed
map converts the fit estimate into a bound for the solution itself.

* `LinearMap.norm_residual_sub_le` allows a noninjective perturbed map.
* `LinearMap.norm_leastSquares_sub_le` gives an absolute estimate even at the zero solution.
* `LinearMap.leastSquares_perturbation` gives the relative estimate at a nonzero solution.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed.,
  SIAM, 1996, Theorem 19.1 (Wedin), pp. 392–393.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private theorem solution_estimate {M μ ε X Y R : ℝ}
    (hμ : 0 < μ) (hM : M ≠ 0) (hκ : M / μ * ε < 1)
    (h : (1 - M / μ * ε) * μ * Y ≤ M / μ * ε * R + (ε * (M * X + R) + ε * M * X)) :
    Y ≤ M / μ * ε / (1 - M / μ * ε) * (2 * X + (M / μ + 1) * R / M) := by
  have hpos := sub_pos.mpr hκ
  apply le_of_mul_le_mul_left _ (mul_pos hpos hμ)
  refine h.trans_eq ?_
  set d := 1 - M / μ * ε
  field_simp
  ring

private theorem residual_estimate {G : Type*} [NormedAddCommGroup G] {r s e : G} {δ ε b : ℝ}
    (hδ : 0 ≤ δ) (hr : ‖r‖ ≤ b) (he : ‖e‖ ≤ ε * b + δ * b)
    (h : ‖r - s‖ ^ 2 ≤ (δ * ‖r‖) ^ 2 + ‖e‖ ^ 2) :
    ‖r - s‖ ≤ (ε + 2 * δ) * b := by
  calc
    _ ≤ δ * ‖r‖ + ‖e‖ := by
      exact le_of_sq_le_sq (h.trans (pow_add_pow_le (mul_nonneg hδ (norm_nonneg r))
        (norm_nonneg e) two_ne_zero)) (by positivity)
    _ ≤ _ := by linarith only [he, mul_le_mul_of_nonneg_left hr hδ]

section

variable {A D : E →ₗ[𝕜] F} {b f : F} {x y : E}
  {ε : ℝ}

private theorem fit_and_residual_of_condTwo
    (hA : Function.Injective A) (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖)
    (hx : A.IsLeastSquares b x)
    (hy : (A + D).IsLeastSquares (b + f) y) :
    0 ≤ A.condTwo * ε ∧
      ‖(A + D) (y - x)‖ ≤
        A.condTwo * ε * ‖b - A x‖ + ‖f - D x‖ ∧
      ‖(b - A x) - (b + f - (A + D) y)‖ ^ 2 ≤
        (A.condTwo * ε * ‖b - A x‖) ^ 2 + ‖f - D x‖ ^ 2 := by
  have hδ : 0 ≤ A.condTwo * ε := by
    rw [condTwo_def, div_mul_eq_mul_div, mul_comm ‖toContinuousLinearMap A‖]
    exact div_nonneg ((norm_nonneg (toContinuousLinearMap D)).trans hD) A.minimalStretch_nonneg
  have hd := hx.norm_apply_sub_le_and_norm_residual_sub_sq_le hy hδ (by
    rw [LinearMap.add_apply, add_sub_cancel_left]
    exact norm_apply_le_condTwo_mul hA hD _)
  have he : (b + f - b) - ((A + D) x - A x) =
      f - D x := by rw [LinearMap.add_apply]; abel
  obtain ⟨hdx, hdr⟩ := hd
  rw [he] at hdx hdr
  exact ⟨hδ, hdx, hdr⟩

/-- Wedin's residual bound holds even if the original solution is zero or the perturbed
map loses injectivity. -/
theorem norm_residual_sub_le
    (hA : Function.Injective A) (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖)
    (hf : ‖f‖ ≤ ε * ‖b‖)
    (hx : A.IsLeastSquares b x)
    (hy : (A + D).IsLeastSquares (b + f) y) :
    ‖(b - A x) - (b + f - (A + D) y)‖ ≤
      (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  obtain ⟨hδ, -, hdr⟩ := fit_and_residual_of_condTwo hA hD hx hy
  have hr : ‖b - A x‖ ≤ ‖b‖ := by
    simpa using (LinearMap.isLeastSquares_def.mp hx) 0
  have ha : ‖A x‖ ≤ ‖b‖ := by
    rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.mp hx]
    exact A.range.norm_starProjection_apply_le b
  rw [show (1 + 2 * A.condTwo) * ε = ε + 2 * (A.condTwo * ε) by ring]
  exact residual_estimate hδ hr ((norm_sub_le _ _).trans (add_le_add hf
    ((norm_apply_le_condTwo_mul hA hD x).trans
      (mul_le_mul_of_nonneg_left ha hδ)))) hdr

/-- Below the reciprocal condition number, the absolute change in the least squares
solution is bounded even when the original solution vanishes. -/
theorem norm_leastSquares_sub_le
    (hA : Function.Injective A) (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖)
    (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.IsLeastSquares b x)
    (hy : (A + D).IsLeastSquares (b + f) y) :
    ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
      (2 * ‖x‖ + (A.condTwo + 1) * ‖b - A x‖ / ‖toContinuousLinearMap A‖) := by
  rcases subsingleton_or_nontrivial E with hn | hn
  · simp [show x = y from Subsingleton.elim _ _]
  have hμ := A.minimalStretch_pos_iff.mpr hA
  have hM := hμ.trans_le A.minimalStretch_le_norm
  have hε := nonneg_of_mul_nonneg_left ((norm_nonneg (toContinuousLinearMap D)).trans hD) hM
  obtain ⟨-, hdx, -⟩ := fit_and_residual_of_condTwo hA hD hx hy
  have hb : ‖b‖ ≤ ‖toContinuousLinearMap A‖ * ‖x‖ + ‖b - A x‖ := by
    have ht := norm_le_norm_add_norm_sub' b (A x)
    exact ht.trans (add_le_add_left ((toContinuousLinearMap A).le_opNorm x) _)
  have hu := (le_norm_add_apply_of_norm_le hD (y - x)).trans hdx
  rw [norm_sub_rev y x, condTwo_def] at hu
  rw [condTwo_def] at hκ ⊢
  apply solution_estimate hμ hM.ne' hκ
  refine hu.trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add
    (hf.trans (mul_le_mul_of_nonneg_left hb hε)) ?_)))
  exact ((toContinuousLinearMap D).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg x))

end

/-- **Wedin's least squares perturbation theorem.** At a nonzero least squares solution
of a problem with an injective map, relative perturbations below the reciprocal spectral
condition number preserve injectivity and control both the solution and residual changes. -/
theorem leastSquares_perturbation {A D : E →ₗ[𝕜] F}
    {b f : F} {x y : E} {ε : ℝ}
    (hA : Function.Injective A) (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖)
    (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.IsLeastSquares b x)
    (hy : (A + D).IsLeastSquares (b + f) y) (hx₀ : x ≠ 0) :
    Function.Injective (A + D) ∧
      ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
        (2 + (A.condTwo + 1) * ‖b - A x‖ / (‖toContinuousLinearMap A‖ * ‖x‖)) * ‖x‖ ∧
      ‖(b - A x) - (b + f - (A + D) y)‖ ≤
        (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  refine ⟨injective_add_of_condTwo_mul_lt_one hA hD hκ, ?_,
    norm_residual_sub_le hA hD hf hx hy⟩
  rw [mul_assoc _ (2 + _) ‖x‖, add_mul (2 : ℝ) _ ‖x‖, ← div_div _ ‖toContinuousLinearMap A‖ ‖x‖,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀)]
  exact norm_leastSquares_sub_le hA hD hf hκ hx hy

end LinearMap
