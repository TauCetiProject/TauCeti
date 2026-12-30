/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus.Norm
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InverseProblems.RegularizationScheme

/-!
# Convergence rates of Tikhonov regularization under source conditions

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces, `α > 0` and a function `f`
of the Gram operator `K* K`, the exact-data error of Tikhonov regularization at
`x = f(K* K) w` is again a function of `K* K`:
`R_α K x - x = -g(K* K) w` with `g t = α f(t) / (α + t)`.

Under the power source condition `x = (K* K)^ν w` with `0 ≤ ν ≤ 1`, the weighted
arithmetic-geometric mean inequality gives `α t^ν / (α + t) ≤ α^ν` for `t ≥ 0`, and the norm
bound of the continuous functional calculus turns this into the exact-data rate
`‖R_α K x - x‖ ≤ α^ν ‖w‖`. With the noise bound `‖R_α‖ ≤ 1 / (2 √α)` this gives the error
`δ / (2 √α) + α^ν ‖w‖` for data `‖yᵟ - K x‖ ≤ δ`, and the a priori choice
`α = (δ / ‖w‖)^(2/(2ν+1))` gives the rate `(3/2) ‖w‖^(1/(2ν+1)) δ^(2ν/(2ν+1))`. No compactness of
`K` is used. At `ν = 1` the source condition is `x ∈ R(K* K)`, and the exact-data rate `O(α)` is
the best possible by saturation (`TauCeti.eq_zero_of_isLittleO_tikhonov_sub`).

## Main statements

* `TauCeti.tikhonov_apply_cfc_sub`: `R_α K f(K* K) w - f(K* K) w = -g(K* K) w` for
  `g t = α f(t) / (α + t)`.
* `TauCeti.norm_tikhonov_sub_le_rpow`: the exact-data rate `α^ν ‖w‖`, the noisy-data bound
  `δ / (2 √α) + α^ν ‖w‖` and the a priori rate `(3/2) ‖w‖^(1/(2ν+1)) δ^(2ν/(2ν+1))` under the
  source condition `x = (K* K)^ν w`, `0 ≤ ν ≤ 1`.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Theorem 4.3 and Corollary 4.4, p. 74, and (5.17)–(5.18), p. 119.
-/

public section

open ContinuousLinearMap

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  [Algebra ℝ (X →L[𝕜] X)] [IsScalarTower ℝ 𝕜 (X →L[𝕜] X)]

namespace TauCeti

variable (K : X →L[𝕜] Y)

/-- **The exact-data error of Tikhonov regularization in the functional calculus of `K* K`.**
For `α > 0` and `x = f(K* K) w`, `R_α K x - x = -g(K* K) w` with `g t = α f(t) / (α + t)`. -/
theorem tikhonov_apply_cfc_sub {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) (w : X) :
    tikhonov K α (K (cfc f (adjoint K ∘L K) w)) - cfc f (adjoint K ∘L K) w =
      -cfc (fun t ↦ α * f t / (α + t)) (adjoint K ∘L K) w := by
  set T := adjoint K ∘L K
  have hpos (t : ℝ) (ht : t ∈ spectrum ℝ T) : 0 < α + t :=
    add_pos_of_pos_of_nonneg hα
      (spectrum_nonneg_of_nonneg K.isPositive_adjoint_comp_self.nonneg ht)
  have hden : ContinuousOn (fun t : ℝ ↦ α + t) (spectrum ℝ T) :=
    continuousOn_const.add continuousOn_id
  by_cases hf : ContinuousOn f (spectrum ℝ T)
  swap
  · -- Then `g` is not continuous either, since `f t = g t (α + t) / α`, and both sides vanish.
    have hg : ¬ ContinuousOn (fun t ↦ α * f t / (α + t)) (spectrum ℝ T) := fun hg ↦
      hf <| ((hg.mul hden).div_const α).congr fun t ht ↦ by
        have := (hpos t ht).ne'
        simp only [Pi.mul_apply]
        field_simp
    simp [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ hg]
  have hg : ContinuousOn (fun t ↦ α * f t / (α + t)) (spectrum ℝ T) :=
    (continuousOn_const.mul hf).div hden fun t ht ↦ (hpos t ht).ne'
  -- In the functional calculus, `α g(T) + T g(T) = α f(T)`.
  have key : α • cfc (fun t ↦ α * f t / (α + t)) T + T * cfc (fun t ↦ α * f t / (α + t)) T =
      α • cfc f T := by
    have h : cfc (fun t ↦ α * (α * f t / (α + t)) + t * (α * f t / (α + t))) T =
        cfc (fun t ↦ α * f t) T := cfc_congr fun t ht ↦ by
      have := (hpos t ht).ne'
      field_simp
    have hαg : ContinuousOn (fun t ↦ α * (α * f t / (α + t))) (spectrum ℝ T) :=
      continuousOn_const.mul hg
    have htg : ContinuousOn (fun t ↦ t * (α * f t / (α + t))) (spectrum ℝ T) :=
      continuousOn_id.mul hg
    rwa [cfc_add T _ _ hαg htg, cfc_const_mul α _ T hg, cfc_mul (fun t ↦ t) _ T continuousOn_id hg,
      cfc_id' ℝ T, cfc_const_mul α f T hf] at h
  -- Hence `x - g(T) w` solves the regularized normal equation with datum `K x`.
  have hu := congrArg (· w) key
  simp only [add_apply, mul_apply_eq_comp, comp_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    smul_apply, T] at hu
  have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα (𝕜 := 𝕜)
  rw [← eq_tikhonov_of_smul_add_adjoint_apply_eq K hA
    (x := cfc f T w - cfc (fun t ↦ α * f t / (α + t)) T w)]
  · abel
  · rw [smul_sub, map_sub, map_sub, ← hu]
    abel

/-- The exact-data rate `α^ν ‖w‖` under the source condition `x = (K* K)^ν w`, `0 ≤ ν ≤ 1`. -/
private theorem norm_tikhonov_cfc_rpow_sub_le {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (w : X)
    {α : ℝ} (hα : 0 < α) :
    ‖tikhonov K α (K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)) -
      cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤ α ^ ν * ‖w‖ := by
  rw [tikhonov_apply_cfc_sub K hα, norm_neg]
  refine le_of_opNorm_le _ (norm_cfc_le_of_abs_le (by positivity) fun t ht ↦ ?_) w
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.isPositive_adjoint_comp_self.nonneg ht
  have hαt : 0 < α + t := by positivity
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hαt]
  -- Weighted AM-GM: `t^ν α^(1-ν) ≤ ν t + (1 - ν) α ≤ α + t`.
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hν0 (sub_nonneg.2 hν1) ht0 hα.le
    (add_sub_cancel ν 1)
  have hsplit : α = α ^ ν * α ^ (1 - ν) := by
    rw [← Real.rpow_add' hα.le (by simp), add_sub_cancel, Real.rpow_one]
  calc α * t ^ ν = α ^ ν * (t ^ ν * α ^ (1 - ν)) := by
        conv_lhs => rw [hsplit]
        ring
    _ ≤ α ^ ν * (α + t) := by
        gcongr
        nlinarith

/-- The a priori parameter `α = (δ / a)^(2/(2ν+1))` balances the two terms of the error bound:
`δ / (2 √α) + α^ν a = (3/2) a^(1/(2ν+1)) δ^(2ν/(2ν+1))`. -/
private theorem div_two_mul_sqrt_add_rpow_mul_eq {ν a δ : ℝ} (hν : 0 ≤ ν) (ha : 0 < a)
    (hδ : 0 < δ) :
    δ / (2 * √((δ / a) ^ (2 / (2 * ν + 1)))) + ((δ / a) ^ (2 / (2 * ν + 1))) ^ ν * a =
      3 / 2 * a ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  -- With `s = (δ / a)^(1/(2ν+1))`, the parameter is `s²` and `δ = a s^(2ν+1)`, so both terms
  -- are multiples of `a s^(2ν)`.
  have hp : 0 < 2 * ν + 1 := by positivity
  set s := (δ / a) ^ (1 / (2 * ν + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hα : (δ / a) ^ (2 / (2 * ν + 1)) = s ^ (2 : ℝ) := by
    rw [hs, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hδs : δ = a * s ^ (2 * ν + 1) := by
    rw [hs, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    field_simp
  have h1 : (a * s ^ (2 * ν + 1)) ^ (2 * ν / (2 * ν + 1)) =
      a ^ (2 * ν / (2 * ν + 1)) * s ^ (2 * ν) := by
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hs0.le, mul_div_cancel₀ _ hp.ne']
  have h2 : a ^ (1 / (2 * ν + 1)) * a ^ (2 * ν / (2 * ν + 1)) = a := by
    rw [← Real.rpow_add ha, ← add_div, add_comm, div_self hp.ne', Real.rpow_one]
  rw [hα, ← Real.rpow_mul hs0.le, Real.rpow_two, Real.sqrt_sq hs0.le, hδs, h1,
    Real.rpow_add_one hs0.ne']
  field_simp
  linear_combination -3 * h2

/-- **Convergence rates of Tikhonov regularization under a source condition.** Let
`x = (K* K)^ν w` with `0 ≤ ν ≤ 1`. Then for every `α > 0` the exact-data error
`‖R_α K x - x‖` is at most `α^ν ‖w‖`, and for data `‖yᵟ - K x‖ ≤ δ` the error
`‖R_α yᵟ - x‖` is at most `δ / (2 √α) + α^ν ‖w‖`. For `w ≠ 0` and `δ > 0`, the a priori choice
`α = (δ / ‖w‖)^(2/(2ν+1))` gives `‖R_α yᵟ - x‖ ≤ (3/2) ‖w‖^(1/(2ν+1)) δ^(2ν/(2ν+1))`. -/
theorem norm_tikhonov_sub_le_rpow {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {w x : X}
    (hx : cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w = x) :
    (∀ α > 0, ‖tikhonov K α (K x) - x‖ ≤ α ^ ν * ‖w‖) ∧
    (∀ α > 0, ∀ (δ : ℝ) (yδ : Y), ‖yδ - K x‖ ≤ δ →
      ‖tikhonov K α yδ - x‖ ≤ δ / (2 * √α) + α ^ ν * ‖w‖) ∧
    (w ≠ 0 → ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ →
      ‖tikhonov K ((δ / ‖w‖) ^ (2 / (2 * ν + 1))) yδ - x‖ ≤
        3 / 2 * ‖w‖ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1))) := by
  subst hx
  have hexact (α : ℝ) (hα : 0 < α) := norm_tikhonov_cfc_rpow_sub_le K hν0 hν1 w hα
  -- The noisy-data bound splits into propagated noise and the exact-data error.
  have hnoisy (α : ℝ) (hα : 0 < α) (δ : ℝ) (yδ : Y)
      (hδ : ‖yδ - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
      ‖tikhonov K α yδ - cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
        δ / (2 * √α) + α ^ ν * ‖w‖ := by
    refine ((tikhonov K α).norm_sub_le_noise_add_bias _ hδ).trans (add_le_add ?_ (hexact α hα))
    have := mul_le_mul_of_nonneg_left (norm_tikhonov_le K hα).2 ((norm_nonneg _).trans hδ)
    rwa [mul_one_div] at this
  refine ⟨hexact, hnoisy, fun hw δ hδ yδ hyδ ↦ (hnoisy _ (by positivity) δ yδ hyδ).trans_eq ?_⟩
  exact div_two_mul_sqrt_add_rpow_mul_eq hν0 (norm_pos_iff.2 hw) hδ

end TauCeti
