/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous

/-!
# High frequencies and annuli for a power of the Fourier variable

Cutting out a neighborhood of the origin makes a radial power a smooth multiplier
of Schwartz space. For the low frequencies we rescale the zeroth Littlewood–Paley piece of the
power. Subtracting the positive scales from the full partition leaves the cutoff.
At the origin each piece vanishes, as does the symbol for every nonzero exponent.
-/

public section

open Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace TauCeti.RieszCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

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
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp [m, hy]
    · exact (contDiffAt_const.sub χ.contDiff.contDiffAt).mul
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).rpow_const_of_ne (by positivity))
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

/-- The low-frequency part of a nonzero power is a sum of dyadic rescalings of
its zeroth Littlewood–Paley piece. -/
theorem hasSum_annulus {α : ℝ} (hα : α ≠ 0) (χ : ContDiffBump (0 : E)) (ξ : E) :
    HasSum (fun n : ℕ ↦ (((2 : ℝ) ^ n) ^ (-α) : ℝ) •
      χ.littlewoodPaleyPiece (contDiffOn_ofReal_two_pi_mul_norm_rpow α) 0 (((2 : ℝ) ^ n) • ξ))
      (((χ ξ * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hα]
  -- The inhomogeneous partition replaces precisely the nonpositive scales by χ.
  have hlow : HasSum (fun n : ℕ ↦ χ.littlewoodPaley (-(n : ℤ)) ξ) (χ ξ) := by
    have hall := (Equiv.neg ℤ).hasSum_iff.mpr (χ.hasSum_littlewoodPaley hξ)
    have hhigh := (hasSum_nat_add_iff' 1).mpr (χ.hasSum_inhomogeneousLittlewoodPaley ξ)
    simpa only [Function.comp_apply, Equiv.neg_apply, neg_neg, χ.inhomogeneousLittlewoodPaley_succ,
      Nat.cast_add, Nat.cast_one, Finset.sum_range_one, χ.inhomogeneousLittlewoodPaley_zero,
      add_sub_cancel_right, sub_sub_cancel] using hall.nat_add_neg_add_one.sub hhigh
  rw [Complex.ofReal_mul, ← Complex.real_smul]
  refine (hlow.smul_const _).congr_fun fun n ↦ ?_
  have h := χ.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero α (-(n : ℤ)) ξ
  rw [zpow_neg, zpow_natCast, inv_inv, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)] at h
  simp only [χ.littlewoodPaleyPiece_apply, Complex.real_smul, ← Complex.ofReal_mul]
  rw [mul_comm (χ.littlewoodPaley 0 _), ← h, mul_comm]

end TauCeti.RieszCutoff
