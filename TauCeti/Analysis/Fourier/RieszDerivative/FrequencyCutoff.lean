/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# High frequencies and annuli for a power of the Fourier variable

Cutting out a neighborhood of the origin makes a radial power a smooth multiplier
of Schwartz space. For the low frequencies we rescale the zeroth Littlewood–Paley piece of the
power. Subtracting the positive scales from the full partition leaves the cutoff.
At the origin each piece vanishes, as does the symbol for every nonzero exponent.
-/

public section

open Filter
open scoped ContDiff SchwartzMap

namespace TauCeti.RieszCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Removing low frequencies makes any real power of the Fourier radius a
Schwartz multiplier. -/
theorem exists_schwartz_highFreq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (χ : ContDiffBump (0 : E)) (f : 𝓢(E, F)) :
    ∃ g : 𝓢(E, F), ∀ ξ, g ξ = ((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ α : ℝ) • f ξ := by
  let h : E → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ α
  let m : E → ℝ := fun ξ ↦ (1 - χ ξ) * h ξ
  have hm : ContDiff ℝ ∞ m := by
    have hh := Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_ofReal_two_pi_mul_norm_rpow (E := E) (n := ∞) α)
    exact hh.contDiff_smul_of_tsupport_subset isOpen_compl_singleton
      (contDiffOn_const.sub χ.contDiff.contDiffOn)
      (Set.subset_compl_singleton_iff.mpr
        (notMem_tsupport_iff_eventuallyEq.mpr χ.eventuallyEq_one.symm.sub_eq))
  have ht : Function.HasTemperateGrowth m := by
    refine Function.HasTemperateGrowth.of_eventuallyEq_homogeneous hm (α := α) (h := h) ?_ ?_
    · intro t ht x
      simp only [h, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul]
      rw [mul_left_comm, Real.mul_rpow ht.le (by positivity)]
    · rw [← coclosedCompact_eq_cocompact]
      filter_upwards [hasCompactSupport_iff_eventuallyEq.mp χ.hasCompactSupport] with x hx
      simp [m, hx]
  exact ⟨SchwartzMap.smulLeftCLM F m f, SchwartzMap.smulLeftCLM_apply_apply ht f⟩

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
  rw [zpow_neg, zpow_natCast, inv_inv, ← Real.rpow_neg_eq_inv_rpow] at h
  simp only [χ.littlewoodPaleyPiece_apply, Complex.real_smul, ← Complex.ofReal_mul]
  rw [mul_comm (χ.littlewoodPaley 0 _), ← h, mul_comm]

end TauCeti.RieszCutoff
