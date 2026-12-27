/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.CollisionOperator.WeakForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments

/-!
# Examples: the Boltzmann collision operator

Checks of the hard-sphere collision operator (`TauCeti.HardSphere.collisionOperator`).

* **Gaussians.** `Q(g, g) = 0` for `g(v) = c exp(−β ‖v − u‖² / 2)`, for all real `c` and `β`.
* **Loss of the standard Gaussian density.** For the density `M` of the standard Gaussian law on
  `ℝ³`, the loss at `0` is `M(0) π √(8 / π)`.
* **The decay is needed.** In `ℝ²` the profile `g = 1_{‖v‖ ≥ 1}` satisfies
  `|g v| ≤ exp(−β ‖v‖² / 2)` with `β = 0`, and the gain at `v = 0` does not converge absolutely.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Real

/-- **Check: Gaussian profiles are equilibria.** `Q(g, g) = 0` for
`g(v) = c exp(−β ‖v − u‖² / 2)`. -/
theorem collisionOperator_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (c β : ℝ) (u : E) :
    collisionOperator (fun v ↦ c * Real.exp (-β * ‖v - u‖ ^ 2 / 2)) = 0 := by
  refine collisionOperator_eq_zero_of_mul_scatter fun ν hν p ↦ ?_
  have h := scatter_norm_sq_add ν hν (p + (-u, -u))
  simp only [scatter_add_diag, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg] at h
  have e (a b : ℝ) : c * Real.exp a * (c * Real.exp b) = c * c * Real.exp (a + b) := by
    rw [Real.exp_add]
    ring
  simp only [e]
  congr 2
  linear_combination (-β / 2) * h

/-- `∫ ‖w‖ exp(−‖w‖² / 2) dw = 8 π` in `ℝ³`. -/
theorem integral_norm_mul_exp_neg_norm_sq_div_two :
    ∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ * Real.exp (-(1 / 2) * ‖w‖ ^ 2) = 8 * π := by
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) = π * 4 / 3 := by
    simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have hr : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
      (r * Real.exp (-(1 / 2) * r ^ 2)) = 2 := by
    have h := integral_Ioi_pow_two_mul_add_one_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) 1
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← pow_succ]
    refine h.trans ?_
    norm_num
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    fun r : ℝ ↦ r * Real.exp (-(1 / 2) * r ^ 2)
  rw [h, hr, hball, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **Check: the loss of the standard Gaussian density.** For
`M(v) = (2π)^(−3/2) exp(−‖v‖² / 2)` on `ℝ³`, the loss at `0` is `M(0) π √(8 / π)`. -/
theorem collisionLoss_standardGaussian :
    collisionLoss (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (2 * π) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 2) * ‖v‖ ^ 2)) 0 =
        (2 * π) ^ (-(3 / 2) : ℝ) * π * √(8 / π) := by
  have hc : (2 * π) ^ (-(3 / 2) : ℝ) * (8 * π) = √(8 / π) := by
    have h2 : (0 : ℝ) < 2 * π := by positivity
    have he : (-(3 / 2) * (2 : ℕ) : ℝ) = -(3 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * π) ^ (-(3 / 2) : ℝ) * (8 * π)), mul_pow,
      ← Real.rpow_mul_natCast h2.le, he, Real.rpow_neg h2.le, Real.rpow_natCast]
    congr 1
    field_simp
    norm_num
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).real (ball 0 1) = π := by
    simp [measureReal_def, Real.pi_nonneg]
  have hint : ∫ w : EuclideanSpace ℝ (Fin 3),
      ‖w‖ * ((2 * π) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 2) * ‖w‖ ^ 2)) = √(8 / π) := by
    simp only [mul_left_comm ‖_‖, integral_const_mul, integral_norm_mul_exp_neg_norm_sq_div_two, hc]
  rw [collisionLoss_eq, hball]
  simp only [sub_zero, hint, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Real.exp_zero, mul_one, mul_assoc]

/-- The profile `1_{‖v‖ ≥ 1}` in the plane. -/
def farProfile : EuclideanSpace ℝ (Fin 2) → ℝ := {v | 1 ≤ ‖v‖}.indicator 1

/-- For a unit vector `ω` of the plane, the set of all `w` with `⟪w, ω⟫ ≥ 1` and
`‖w − ⟪w, ω⟫ ω‖ ≥ 1` has infinite area. -/
private theorem volume_far_eq_top (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1) :
    volume {w | 1 ≤ ⟪w, ω⟫_ℝ ∧ 1 ≤ ‖w - ⟪w, ω⟫_ℝ • ω‖} = ⊤ := by
  set S := {w | 1 ≤ ⟪w, ω⟫_ℝ ∧ 1 ≤ ‖w - ⟪w, ω⟫_ℝ • ω‖}
  by_contra hS
  -- The set contains its double, so a finite area is zero.
  have hsub : (2 : ℝ) • S ⊆ S := by
    rintro _ ⟨w, ⟨h₁, h₂⟩, rfl⟩
    have h : (2 : ℝ) • w - ⟪(2 : ℝ) • w, ω⟫_ℝ • ω = (2 : ℝ) • (w - ⟪w, ω⟫_ℝ • ω) := by
      rw [real_inner_smul_left, smul_sub, smul_smul]
    refine ⟨?_, ?_⟩
    · rw [real_inner_smul_left]
      linarith
    · rw [h, norm_smul, Real.norm_ofNat]
      linarith
  have hle := measureReal_mono hsub hS
  rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul, ← measureReal_def] at hle
  have hzero : volume.real S = 0 := by
    norm_num at hle
    linarith [measureReal_nonneg (μ := volume) (s := S)]
  -- The set contains a nonempty open set.
  have hopen : IsOpen {w | 1 < ⟪w, ω⟫_ℝ ∧ 1 < ‖w - ⟪w, ω⟫_ℝ • ω‖} := by
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hω₂ : ω 0 ^ 2 + ω 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ω
    simpa [hω, Fin.sum_univ_two] using h.symm
  let η : EuclideanSpace ℝ (Fin 2) := !₂[-ω 1, ω 0]
  have hη : ‖η‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [η, Fin.sum_univ_two, add_comm] using hω₂
  have hηω : ⟪η, ω⟫_ℝ = 0 := by
    simp [η, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hin : ⟪(2 : ℝ) • ω + (2 : ℝ) • η, ω⟫_ℝ = 2 := by
    simp [inner_add_left, real_inner_smul_left, hηω, hω]
  have hne : {w | 1 < ⟪w, ω⟫_ℝ ∧ 1 < ‖w - ⟪w, ω⟫_ℝ • ω‖}.Nonempty :=
    ⟨(2 : ℝ) • ω + (2 : ℝ) • η, by rw [hin]; norm_num, by
      rw [hin, add_sub_cancel_left, norm_smul, hη]; norm_num⟩
  have hsub' : {w | 1 < ⟪w, ω⟫_ℝ ∧ 1 < ‖w - ⟪w, ω⟫_ℝ • ω‖} ⊆ S :=
    fun w hw ↦ ⟨hw.1.le, hw.2.le⟩
  exact (hopen.measure_pos volume hne).ne'
    (measure_mono_null hsub' ((measureReal_eq_zero_iff hS).1 hzero))

/-- **Check: the decay of the profile is needed.** The profile `g = 1_{‖v‖ ≥ 1}` in the plane is
bounded by `1`, and the integrand of the gain at `v = 0` is not integrable. -/
theorem not_integrable_gain_farProfile :
    ¬ Integrable (fun p : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      collisionKernel ((0, p.1), p.2) *
        (farProfile (scatter (p.2 : EuclideanSpace ℝ (Fin 2)) (0, p.1)).1 *
          farProfile (scatter (p.2 : EuclideanSpace ℝ (Fin 2)) (0, p.1)).2))
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) := by
  intro h
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ≠ 0 :=
    fun h0 ↦ (Measure.toSphere_real_univ_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).ne' (by simp [h0])
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere).NeBot := ae_neBot.2 hne
  obtain ⟨ω, hω⟩ := h.prod_left_ae.exists
  have hω₁ : ‖(ω : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere ω
  refine (measure_mono ?_).trans_lt (hω.measure_norm_ge_lt_top one_pos) |>.ne
    (volume_far_eq_top ω hω₁)
  rintro w ⟨h₁, h₂⟩
  have hw : scatter (ω : EuclideanSpace ℝ (Fin 2)) (0, w) =
      (⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2)),
        w - ⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2))) := by
    simp [scatter_apply, sub_eq_add_neg]
  have h₃ : 1 ≤ ‖⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [norm_smul, hω₁, mul_one]
    exact h₁.trans (le_abs_self _)
  simp only [hw, farProfile, collisionKernel_def, sub_zero, mem_ofPred_eq,
    indicator_of_mem (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}) h₃,
    indicator_of_mem (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}) h₂, Pi.one_apply, mul_one]
  exact (h₁.trans (le_max_left _ _)).trans (le_abs_self _)

end TauCeti.Examples.HardSphere
