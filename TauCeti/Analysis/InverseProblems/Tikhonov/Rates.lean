/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
public import TauCeti.Analysis.InverseProblems.RegularizationScheme
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Tikhonov convergence rates under a power source condition

Write `T = K* K`. When `α I + T` is invertible, the error on data `K (f(T) w)` is the
negative of `t ↦ α f(t) / (α + t)` evaluated at `T` and applied to `w`.
For `α > 0`, `f(t) = t^ν` and `0 ≤ ν ≤ 1`,
weighted AM–GM gives the bias constant `ν^ν (1-ν)^(1-ν)`. In particular, at
`ν = 1/2` both the bias and propagated noise estimates have prefactor `1/2`.

For a source ball `‖w‖ ≤ ρ` of positive radius and noise level `δ > 0`, a single parameter
`α = (δ / ρ)^(2/(2ν+1))` gives the rate `δ^(2ν/(2ν+1))` throughout the ball.

The proofs work for bounded operators between real or complex Hilbert spaces,
without a compactness or injectivity assumption.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer,
  1996, Theorem 4.3, Corollary 4.4 and (5.17)–(5.18).
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  [Algebra ℝ (X →L[𝕜] X)] [IsScalarTower ℝ 𝕜 (X →L[𝕜] X)]

variable (K : X →L[𝕜] Y) {α ν : ℝ}

open TauCeti

namespace ContinuousLinearMap

/-- **Exact-data Tikhonov error for a source function.** Only spectral values matter.
If the source function is discontinuous on the spectrum, both calculi give zero. -/
theorem tikhonov_apply_cfc_sub
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) (f : ℝ → ℝ) (w : X) :
    tikhonov K α (K (cfc f (adjoint K ∘L K) w)) - cfc f (adjoint K ∘L K) w =
      -(cfc (fun t ↦ α * f t / (α + t)) (adjoint K ∘L K) w) := by
  have h := DFunLike.congr_fun (smul_one_add_mul_cfc_div hA f) w
  simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, comp_apply] at h
  rw [sub_eq_iff_eq_add, neg_add_eq_sub]
  symm
  apply eq_tikhonov_of_smul_add_adjoint_apply_eq K hA
  rw [smul_sub, map_sub, map_sub, ← h]
  abel

end ContinuousLinearMap

namespace TauCeti

/-- Weighted AM–GM gives the sharp bound for the scalar Tikhonov bias filter.
For `0 < ν < 1`, equality holds at `t = α ν / (1 - ν)`. -/
theorem mul_rpow_div_add_le (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1) :
    α * t ^ ν / (α + t) ≤ ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν := by
  obtain rfl | hα := hα.eq_or_lt
  · simp only [zero_mul, zero_div]
    have := sub_nonneg.mpr hν'
    positivity
  rw [div_le_iff₀ (by positivity : 0 < α + t)]
  obtain rfl | h0 := hν.eq_or_lt
  · simpa using ht
  obtain rfl | h1 := hν'.eq_or_lt
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    nlinarith [sq_nonneg α]
  have hv := sub_pos.mpr h1
  have h : t ^ ν * α ^ (1 - ν) ≤ (α + t) * (ν ^ ν * (1 - ν) ^ (1 - ν)) := by
    rw [mul_comm (t ^ ν), mul_comm (ν ^ ν)]
    simpa only [mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ h0.ne'] using
      Real.geom_mean_le_arith_mean2_weighted_div_mul hα.le ht hv h0 h0.le h1.le
  have ha : α ^ (1 - ν) * α ^ ν = α := by rw [← Real.rpow_add hα, sub_add_cancel, Real.rpow_one]
  calc
    α * t ^ ν = t ^ ν * α ^ (1 - ν) * α ^ ν := by rw [mul_assoc, ha, mul_comm]
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ α ^ ν) using 1; ring

/-- For `0 ≤ ν < 1`, the maximum over `t ≥ 0` is attained at `t = α ν / (1 - ν)`. -/
theorem isGreatest_image_Ici_mul_rpow_div_add (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν < 1) :
    IsGreatest ((fun t : ℝ ↦ α * t ^ ν / (α + t)) '' Set.Ici 0)
      (ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν) := by
  have hv := sub_pos.mpr hν'
  refine ⟨⟨α * ν / (1 - ν), Set.mem_Ici.mpr (by positivity), ?_⟩, ?_⟩
  swap
  · rintro _ ⟨t, ht, rfl⟩
    exact mul_rpow_div_add_le hα.le ht hν hν'.le
  dsimp only
  rw [show α + α * ν / (1 - ν) = α / (1 - ν) by field_simp; ring,
    Real.div_rpow (mul_nonneg hα.le hν) hv.le, Real.mul_rpow hα.le hν,
    Real.rpow_sub hv 1 ν, Real.rpow_one]
  field_simp

end TauCeti

namespace ContinuousLinearMap

/-- **Bias under a power source condition**, retaining the optimal scalar constant.
At `ν = 0` the source is arbitrary and the estimate reduces to contractivity. -/
theorem norm_tikhonov_apply_cfc_rpow_sub_le (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (w : X) :
    let x := cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w
    ‖tikhonov K α (K x) - x‖ ≤ ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν * ‖w‖ := by
  dsimp only
  rw [K.tikhonov_apply_cfc_sub (tikhonov_spec K hα 0).1, norm_neg]
  have : 0 ≤ 1 - ν := sub_nonneg.mpr hν'
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  let : NormedAlgebra ℝ (X →L[𝕜] X) :=
    { ‹Algebra ℝ (X →L[𝕜] X)› with
      norm_smul_le := fun r A ↦ by
        rw [← IsScalarTower.algebraMap_smul 𝕜 r A, norm_smul, RCLike.algebraMap_eq_ofReal,
          RCLike.norm_ofReal, Real.norm_eq_abs] }
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht' : 0 ≤ t := spectrum_nonneg_of_nonneg K.isPositive_adjoint_comp_self.nonneg ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_rpow_div_add_le hα.le ht' hν hν'

/-- **Noisy data under a power source condition.** The two terms bound the
propagated noise and the exact-data error respectively. -/
theorem norm_tikhonov_sub_cfc_rpow_le (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (w : X) {δ : ℝ} {y : Y}
    (hy : ‖y - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
    ‖tikhonov K α y - cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
      δ / (2 * Real.sqrt α) + ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν * ‖w‖ := by
  refine ((tikhonov K α).norm_sub_le_noise_add_bias _ hy).trans
    (add_le_add ?_ (K.norm_tikhonov_apply_cfc_rpow_sub_le hα hν hν' w))
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (norm_tikhonov_le K hα).2 ((norm_nonneg _).trans hy)

/-- **Uniform a priori parameter choice.** The parameter depends only on the source radius
`ρ`, exponent `ν` and noise level `δ`. The same bound applies to every `w` in the ball,
including `w = 0`. -/
theorem norm_tikhonov_div_rpow_sub_cfc_rpow_le_of_norm_le (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) {w : X} (hw : ‖w‖ ≤ ρ)
    {δ : ℝ} (hδ : 0 < δ) {y : Y}
    (hy : ‖y - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
    ‖tikhonov K ((δ / ρ) ^ (2 / (2 * ν + 1))) y -
      cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
        (1 / 2 + ν ^ ν * (1 - ν) ^ (1 - ν)) * ρ ^ (1 / (2 * ν + 1)) *
          δ ^ (2 * ν / (2 * ν + 1)) := by
  have : 0 ≤ 1 - ν := sub_nonneg.mpr hν'
  refine (K.norm_tikhonov_sub_cfc_rpow_le (by positivity) hν hν' w hy).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw ?_)).trans_eq ?_
  · positivity
  set c := ν ^ ν * (1 - ν) ^ (1 - ν)
  have : 0 < 2 * ν + 1 := by positivity
  set r := 1 / (2 * ν + 1)
  set s := 2 * ν / (2 * ν + 1)
  have hrs : r + s = 1 := by dsimp [r, s]; field_simp; ring
  have hm : (δ / ρ) ^ s * ρ = ρ ^ r * δ ^ s := by
    rw [mul_comm _ ρ, div_eq_inv_mul δ ρ, Real.mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow s hρ,
      show 1 - s = r from sub_eq_iff_eq_add.mpr hrs.symm]
  have hn : δ / (δ / ρ) ^ r = ρ ^ r * δ ^ s := by
    rw [div_eq_mul_inv, ← Real.inv_rpow (div_nonneg hδ.le hρ.le), inv_div]
    rw [div_eq_inv_mul ρ δ, Real.mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow r hδ,
      show 1 - r = s from sub_eq_iff_eq_add'.mpr hrs.symm, mul_comm]
  have h : 0 ≤ δ / ρ := by positivity
  have hsqrt : Real.sqrt ((δ / ρ) ^ (2 / (2 * ν + 1))) = (δ / ρ) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h]
    congr 1
    unfold r
    ring
  have hbias : ((δ / ρ) ^ (2 / (2 * ν + 1))) ^ ν = (δ / ρ) ^ s := by
    rw [← Real.rpow_mul h]
    congr 1
    unfold s
    ring
  rw [hsqrt, hbias]
  calc
    _ = 1 / 2 * (δ / (δ / ρ) ^ r) + c * ((δ / ρ) ^ s * ρ) := by ring
    _ = _ := by rw [hn, hm]; ring

/-- **A priori parameter choice.** At `α = (δ / ‖w‖)^(2/(2ν+1))`, the propagated
noise contributes `1/2` and the bias contributes `ν^ν (1-ν)^(1-ν)` to the prefactor. -/
theorem norm_tikhonov_div_rpow_sub_cfc_rpow_le (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    {w : X} (hw : w ≠ 0) {δ : ℝ} (hδ : 0 < δ) {y : Y}
    (hy : ‖y - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
    ‖tikhonov K ((δ / ‖w‖) ^ (2 / (2 * ν + 1))) y -
      cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
        (1 / 2 + ν ^ ν * (1 - ν) ^ (1 - ν)) * ‖w‖ ^ (1 / (2 * ν + 1)) *
          δ ^ (2 * ν / (2 * ν + 1)) :=
  K.norm_tikhonov_div_rpow_sub_cfc_rpow_le_of_norm_le hν hν' (norm_pos_iff.mpr hw) le_rfl hδ hy

end ContinuousLinearMap
