/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# High frequencies and annuli for a power of the Fourier variable

Cutting out a neighborhood of the origin makes a radial power a smooth multiplier
of Schwartz space. Taking a difference of two cutoffs gives a Schwartz function
supported in an annulus. The scaled differences telescope to the low frequency part
at each nonzero frequency. At zero the same formula holds for every nonzero exponent.
-/

public section

open Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace TauCeti.RieszCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem contDiff_cutoff_rpow (α : ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ψ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ ∞ (fun x : E ↦ ψ x * (2 * Real.pi * ‖x‖) ^ α) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with x h
    simp [h]
  · exact hψ.contDiffAt.mul ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).rpow_const_of_ne
      (by positivity))

section
variable [FiniteDimensional ℝ E]

/-- Localizing a radial power to a dyadic annulus gives a complex Schwartz function. -/
theorem exists_schwartz_annulus (α : ℝ) (χ : ContDiffBump (0 : E)) :
    ∃ k : 𝓢(E, ℂ), ∀ ξ, k ξ =
      (((χ ξ - χ ((2 : ℝ) • ξ)) * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) := by
  let ψ : E → ℝ := fun ξ ↦ χ ξ - χ ((2 : ℝ) • ξ)
  have hψ : ContDiff ℝ ∞ ψ :=
    χ.contDiff.sub (χ.contDiff.comp (contDiff_const.smul contDiff_id))
  have h0 : ψ =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun x : E ↦ (2 : ℝ) • x) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun x : E ↦ (2 : ℝ) • x) := by fun_prop
      simpa only [smul_zero] using hc.tendsto 0
    filter_upwards [χ.eventuallyEq_one, χ.eventuallyEq_one.comp_tendsto ht] with x hx hx'
    simp only [Function.comp_apply] at hx'
    simp [ψ, hx, hx']
  let k : E → ℂ := fun ξ ↦ ↑(ψ ξ * (2 * Real.pi * ‖ξ‖) ^ α)
  have hk : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_rpow α hψ h0)
  have hkc : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) χ.rOut) fun x hx ↦ ?_
    have hx' : χ.rOut < ‖x‖ := by simpa using hx
    have h₁ := χ.zero_of_le_dist (x := x) (by simpa using hx'.le)
    have h₂ := χ.zero_of_le_dist (x := (2 : ℝ) • x) (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg x])
    simp [k, ψ, h₁, h₂]
  exact ⟨hkc.toSchwartzMap hk, fun _ ↦ rfl⟩

/-- A smooth map equal to a positively homogeneous function off a ball has
polynomially bounded derivatives of all orders. -/
private theorem temperate_of_homogeneous_outside {g h : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {α R : ℝ} (hhom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α • h x)
    (hR : 1 ≤ R) (hgh : ∀ x, R ≤ ‖x‖ → g =ᶠ[𝓝 x] h) :
    Function.HasTemperateGrowth g := by
  refine ⟨hg, fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (α - n)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hR0.le))
  refine ⟨k, C, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · exact (hC x (by simpa using hx)).trans
      (le_mul_of_one_le_right hC0 (one_le_pow₀ (by simp)))
  let t := ‖x‖ / R
  have ht : 1 < t := (one_lt_div hR0).2 hx
  have ht0 : 0 < t := zero_lt_one.trans ht
  let z := t⁻¹ • x
  have hz : ‖z‖ = R := by
    rw [show z = t⁻¹ • x from rfl, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
    have hx0 := hR0.trans hx
    dsimp [t]
    field_simp
  have hscale := norm_iteratedFDeriv_smul_of_homogeneous hhom ht0 (j := n) (x := z)
  rw [show t • z = x from smul_inv_smul₀ ht0.ne' x,
    ← ((hgh x hx.le).iteratedFDeriv ℝ n).eq_of_nhds,
    ← ((hgh z hz.ge).iteratedFDeriv ℝ n).eq_of_nhds] at hscale
  rw [hscale, mul_comm C]
  refine mul_le_mul ?_ (hC z (by simpa using hz.le)) (norm_nonneg _) (by positivity)
  calc
    t ^ (α - n) ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le hk
    _ = t ^ k := Real.rpow_natCast t k
    _ ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ ht0.le
      ((div_le_self (norm_nonneg _) hR).trans (by simp)) _

/-- Removing low frequencies makes any real power of the Fourier radius a
Schwartz multiplier. -/
theorem exists_schwartz_highFreq (α : ℝ) (χ : ContDiffBump (0 : E)) (f : 𝓢(E, ℂ)) :
    ∃ g : 𝓢(E, ℂ), ∀ ξ, g ξ = ((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) • f ξ := by
  let h : E → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ α
  let m : E → ℝ := fun ξ ↦ (1 - χ ξ) * h ξ
  have hm : ContDiff ℝ ∞ m := by
    refine contDiff_cutoff_rpow α (contDiff_const.sub χ.contDiff) ?_
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]
  have ht : Function.HasTemperateGrowth m := by
    refine temperate_of_homogeneous_outside hm (α := α) (h := h) (R := 1 + χ.rOut)
      ?_ (le_add_of_nonneg_right χ.rOut_pos.le) ?_
    · intro t ht x
      simp only [h, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul]
      rw [mul_left_comm, Real.mul_rpow ht.le (by positivity)]
    · intro x hx
      have hx' : χ.rOut < ‖x‖ := by linarith
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx')] with z hz
      have hz' : χ z = 0 := χ.zero_of_le_dist (by simpa using (show χ.rOut < ‖z‖ from hz).le)
      simp [m, hz']
  exact ⟨SchwartzMap.smulLeftCLM ℂ m f, SchwartzMap.smulLeftCLM_apply_apply ht f⟩

end

/-- The low-frequency power is a pointwise sum of rescaled annular multipliers. -/
theorem hasSum_annulus {α : ℝ} (hα : α ≠ 0) (χ : ContDiffBump (0 : E)) (k : 𝓢(E, ℂ))
    (hk : ∀ ξ, k ξ = (((χ ξ - χ ((2 : ℝ) • ξ)) * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ))
    (ξ : E) :
    HasSum (fun n : ℕ ↦ (((2 : ℝ) ^ n) ^ (-α) : ℝ) • k (((2 : ℝ) ^ n) • ξ))
      (((χ ξ * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ)) := by
  let a (n : ℕ) : ℂ := ↑(χ (((2 : ℝ) ^ n) • ξ) * (2 * Real.pi * ‖ξ‖) ^ α)
  have step (n : ℕ) : (((2 : ℝ) ^ n) ^ (-α) : ℝ) • k (((2 : ℝ) ^ n) • ξ) =
      a n - a (n + 1) := by
    have h2 : 0 < (2 : ℝ) ^ n := by positivity
    have he : (2 * Real.pi * ‖((2 : ℝ) ^ n) • ξ‖) ^ α =
        ((2 : ℝ) ^ n) ^ α * (2 * Real.pi * ‖ξ‖) ^ α := by
      rw [norm_smul, Real.norm_of_nonneg h2.le, mul_left_comm,
        Real.mul_rpow h2.le (by positivity)]
    rw [hk, he, Real.rpow_neg h2.le, Complex.real_smul, ← Complex.ofReal_mul]
    unfold a
    rw [pow_succ', mul_smul, ← Complex.ofReal_sub, ← sub_mul, mul_left_comm,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos h2 α).ne']
  have ha : ∀ᶠ n in atTop, a n = 0 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [a, Real.zero_rpow hα]
    have ht := Tendsto.atTop_mul_const (norm_pos_iff.2 hξ)
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
    filter_upwards [ht.eventually_ge_atTop χ.rOut] with n hn
    have hz := χ.zero_of_le_dist (x := ((2 : ℝ) ^ n) • ξ) (by
      rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)])
    simp [a, hz]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  have hsum : HasSum (fun n ↦ a n - a (n + 1)) (∑ n ∈ Finset.range N, (a n - a (n + 1))) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have h : N ≤ n := by simpa using hn
    rw [hN n h, hN (n + 1) (by omega), sub_zero]
  rw [Finset.sum_range_sub', hN N le_rfl, sub_zero] at hsum
  simp_rw [step]
  simpa only [a, pow_zero, one_smul] using hsum

end TauCeti.RieszCutoff
