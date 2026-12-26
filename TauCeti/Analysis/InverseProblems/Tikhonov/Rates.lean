/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
public import TauCeti.Analysis.InverseProblems.RegularizationScheme
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Tikhonov convergence rates under a power source condition

Write `T = K* K`. On data `K (f(T) w)`, the error is minus the function
`t ↦ α f(t) / (α + t)` of `T` applied to `w`. For `f(t) = t^ν` and `0 ≤ ν ≤ 1`,
weighted AM–GM gives the bias constant `ν^ν (1-ν)^(1-ν)`. In particular, at
`ν = 1/2` both the bias and propagated noise estimates have prefactor `1/2`.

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

/-- The real functional calculus on bounded operators over an arbitrary `RCLike` field
respects uniform bounds on the real spectrum. -/
theorem ContinuousLinearMap.norm_cfc_real_le {T : X →L[𝕜] X} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t ∈ spectrum ℝ T, ‖f t‖ ≤ c) : ‖cfc f T‖ ≤ c := by
  let := InnerProductSpace.rclikeToReal 𝕜 X
  rw [← norm_restrictScalars (𝕜' := ℝ), restrictScalars_cfc]
  exact norm_cfc_le hc (by rwa [spectrum_restrictScalars])

namespace TauCeti

variable (K : X →L[𝕜] Y) {α ν : ℝ}

private theorem smul_add_mul_cfc_bias {T : X →L[𝕜] X}
    (hd : ∀ t ∈ spectrum ℝ T, α + t ≠ 0) (f : ℝ → ℝ) :
    ((α : 𝕜) • (1 : X →L[𝕜] X) + T) * cfc (fun t ↦ α * f t / (α + t)) T =
      (α : 𝕜) • cfc f T := by
  by_cases hT : IsSelfAdjoint T
  swap
  · rw [cfc_apply_of_not_predicate _ hT, cfc_apply_of_not_predicate _ hT, mul_zero, smul_zero]
  by_cases hf : ContinuousOn f (spectrum ℝ T)
  swap
  · by_cases hα : α = 0
    · simp [hα]
    have hb : ¬ContinuousOn (fun t ↦ α * f t / (α + t)) (spectrum ℝ T) := by
      intro h
      apply hf
      have ha : ContinuousOn (fun t ↦ α + t) (spectrum ℝ T) := by fun_prop
      refine ((h.mul ha).div_const α).congr ?_
      intro t ht
      change f t = α * f t / (α + t) * (α + t) / α
      rw [div_mul_cancel₀ _ (hd t ht), mul_div_cancel_left₀ _ hα]
    rw [cfc_apply_of_not_continuousOn _ hb, cfc_apply_of_not_continuousOn _ hf, mul_zero,
      smul_zero]
  have hb : ContinuousOn (fun t ↦ α * f t / (α + t)) (spectrum ℝ T) :=
    (continuousOn_const.mul hf).div (continuousOn_const.add continuousOn_id) hd
  have ha : cfc (fun t : ℝ ↦ α + t) T = (α : 𝕜) • (1 : X →L[𝕜] X) + T := by
    change cfc (fun t : ℝ ↦ α + id t) T = _
    rw [cfc_const_add α id T continuousOn_id hT, cfc_id ℝ T hT,
      IsScalarTower.algebraMap_apply ℝ 𝕜, Algebra.algebraMap_eq_smul_one]
  have hs : cfc (fun t ↦ α * f t) T = (α : 𝕜) • cfc f T := by
    rw [cfc_const_mul α f T hf, ← IsScalarTower.algebraMap_smul 𝕜]
  rw [← ha, ← hs, ← cfc_mul (fun t : ℝ ↦ α + t) _ T (by fun_prop) hb]
  exact cfc_congr fun t ht ↦ mul_div_cancel₀ _ (hd t ht)

/-- **Exact-data Tikhonov error for a source function.** Only spectral values matter.
If the source function is discontinuous on the spectrum, both calculi give zero. -/
theorem tikhonov_apply_cfc_sub (hα : 0 < α) (f : ℝ → ℝ) (w : X) :
    tikhonov K α (K (cfc f (adjoint K ∘L K) w)) - cfc f (adjoint K ∘L K) w =
      -(cfc (fun t ↦ α * f t / (α + t)) (adjoint K ∘L K) w) := by
  have hp := K.isPositive_adjoint_comp_self
  have hd (t) (ht : t ∈ spectrum ℝ (adjoint K ∘L K)) : α + t ≠ 0 :=
    (add_pos_of_pos_of_nonneg hα (spectrum_nonneg_of_nonneg hp.nonneg ht)).ne'
  have h := DFunLike.congr_fun (smul_add_mul_cfc_bias hd f) w
  simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, comp_apply] at h
  rw [sub_eq_iff_eq_add, neg_add_eq_sub]
  symm
  apply eq_tikhonov_of_smul_add_adjoint_apply_eq K (tikhonov_spec K hα 0).1
  rw [smul_sub, map_sub, map_sub, ← h]
  abel

/-- Weighted AM–GM gives the sharp scalar bias estimate, with equality at
`t = α ν / (1 - ν)` for `0 < ν < 1`. -/
theorem tikhonov_bias_rpow_le (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t)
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
  · simp
    nlinarith [sq_nonneg α]
  have hv := sub_pos.mpr h1
  have h := Real.geom_mean_le_arith_mean2_weighted h0.le hv.le
    (div_nonneg ht h0.le) (div_nonneg hα.le hv.le) (by ring)
  rw [Real.div_rpow ht h0.le, Real.div_rpow hα.le hv.le, div_mul_div_comm,
    mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ hv.ne', add_comm t,
    div_le_iff₀ (by positivity)] at h
  have ha : α ^ (1 - ν) * α ^ ν = α := by rw [← Real.rpow_add hα, sub_add_cancel, Real.rpow_one]
  calc
    α * t ^ ν = t ^ ν * α ^ (1 - ν) * α ^ ν := by rw [mul_assoc, ha, mul_comm]
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ α ^ ν) using 1; ring

/-- For exponents below one, the scalar bound is attained at a finite spectral value. -/
theorem isGreatest_tikhonov_bias_rpow (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν < 1) :
    IsGreatest ((fun t : ℝ ↦ α * t ^ ν / (α + t)) '' Set.Ici 0)
      (ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν) := by
  have hv := sub_pos.mpr hν'
  refine ⟨⟨α * ν / (1 - ν), Set.mem_Ici.mpr (by positivity), ?_⟩, ?_⟩
  swap
  · rintro _ ⟨t, ht, rfl⟩
    exact tikhonov_bias_rpow_le hα.le ht hν hν'.le
  dsimp only
  rw [show α + α * ν / (1 - ν) = α / (1 - ν) by field_simp; ring,
    Real.div_rpow (mul_nonneg hα.le hν) hv.le, Real.mul_rpow hα.le hν,
    Real.rpow_sub hv 1 ν, Real.rpow_one]
  field_simp

/-- **Bias under a power source condition**, retaining the optimal scalar constant.
At `ν = 0` the source is arbitrary and the estimate reduces to contractivity. -/
theorem norm_tikhonov_apply_cfc_rpow_sub_le (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (w : X) :
    let x := cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w
    ‖tikhonov K α (K x) - x‖ ≤ ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν * ‖w‖ := by
  dsimp only
  rw [tikhonov_apply_cfc_sub K hα, norm_neg]
  have : 0 ≤ 1 - ν := sub_nonneg.mpr hν'
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  refine ContinuousLinearMap.norm_cfc_real_le (by positivity) fun t ht ↦ ?_
  have ht' : 0 ≤ t := spectrum_nonneg_of_nonneg K.isPositive_adjoint_comp_self.nonneg ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact tikhonov_bias_rpow_le hα.le ht' hν hν'

/-- **Noisy data under a power source condition.** The two terms bound the
propagated noise and the exact-data error respectively. -/
theorem norm_tikhonov_sub_cfc_rpow_le (hα : 0 < α) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (w : X) {δ : ℝ} {y : Y}
    (hy : ‖y - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
    ‖tikhonov K α y - cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
      δ / (2 * Real.sqrt α) + ν ^ ν * (1 - ν) ^ (1 - ν) * α ^ ν * ‖w‖ := by
  refine ((tikhonov K α).norm_sub_le_noise_add_bias _ hy).trans
    (add_le_add ?_ (norm_tikhonov_apply_cfc_rpow_sub_le K hα hν hν' w))
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (norm_tikhonov_le K hα).2 ((norm_nonneg _).trans hy)

/-- **A priori parameter choice.** At `α = (δ / ‖w‖)^(2/(2ν+1))`, the propagated
noise contributes `1/2` and the bias contributes `ν^ν (1-ν)^(1-ν)` to the prefactor. -/
theorem norm_tikhonov_sub_cfc_rpow_le_of_parameter (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    {w : X} (hw : w ≠ 0) {δ : ℝ} (hδ : 0 < δ) {y : Y}
    (hy : ‖y - K (cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w)‖ ≤ δ) :
    ‖tikhonov K ((δ / ‖w‖) ^ (2 / (2 * ν + 1))) y -
      cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w‖ ≤
        (1 / 2 + ν ^ ν * (1 - ν) ^ (1 - ν)) * ‖w‖ ^ (1 / (2 * ν + 1)) *
          δ ^ (2 * ν / (2 * ν + 1)) := by
  have hW := norm_pos_iff.mpr hw
  apply (norm_tikhonov_sub_cfc_rpow_le K (by positivity) hν hν' w hy).trans_eq
  let W := ‖w‖
  let c := ν ^ ν * (1 - ν) ^ (1 - ν)
  change δ / (2 * Real.sqrt ((δ / W) ^ (2 / (2 * ν + 1)))) +
    c * ((δ / W) ^ (2 / (2 * ν + 1))) ^ ν * W = _
  change 0 < W at hW
  have : 0 < 2 * ν + 1 := by positivity
  let r := 1 / (2 * ν + 1)
  let s := 2 * ν / (2 * ν + 1)
  have hrs : r + s = 1 := by dsimp [r, s]; field_simp; ring
  have hm : (δ / W) ^ s * W = W ^ r * δ ^ s := by
    rw [Real.div_rpow hδ.le hW.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    calc
      δ ^ s * W = δ ^ s * W ^ (r + s) := by rw [hrs, Real.rpow_one]
      _ = _ := by rw [Real.rpow_add hW]; ring
  have hn : δ / (δ / W) ^ r = W ^ r * δ ^ s := by
    rw [Real.div_rpow hδ.le hW.le, div_div_eq_mul_div, div_eq_iff (by positivity)]
    calc
      δ * W ^ r = δ ^ (r + s) * W ^ r := by rw [hrs, Real.rpow_one]
      _ = _ := by rw [Real.rpow_add hδ]; ring
  have h : 0 ≤ δ / W := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h, ← Real.rpow_mul h,
    show 2 / (2 * ν + 1) * (1 / 2) = r by unfold r; ring,
    show 2 / (2 * ν + 1) * ν = s by unfold s; ring,
    mul_comm 2, ← div_div, hn, mul_assoc c, hm]
  ring

end TauCeti
