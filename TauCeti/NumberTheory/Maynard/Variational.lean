/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The elementary upper bound for Maynard's variational problem

The variance of a fibre is nonnegative. Integrating this inequality gives
`maynardJ k m F ≤ maynardI k F` for functions with integrable square. This
bounds Maynard's variational quantity by the dimension, so each admissible
test function gives a lower bound. The upper bound is sharp in dimension one.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Section 4, Proposition 4.2.
-/

public section

namespace TauCeti.SieveMaynard

open MeasureTheory ProbabilityTheory Set

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

/-- Averaging in one coordinate contracts the squared norm. -/
theorem maynardJ_le_maynardI (m : Fin k)
    (hF : IntegrableOn (fun t ↦ F t ^ 2) (Icc (0 : Fin k → ℝ) 1)) :
    maynardJ k m F ≤ maynardI k F := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  unfold maynardJ maynardI
  simp only [IntegrableOn, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Pi.zero_apply,
    Pi.one_apply, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc] at hF ⊢
  have hp := integrable_comp_update_prod (fun _ ↦ μ) m hF
  rw [← integral_integral_update_pi (fun _ ↦ μ) m hF]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hp.integral_prod_left ?_
  filter_upwards [hp.prod_right_ae] with t ht
  let f := fun s ↦ F (Function.update t m s)
  change (∫ s, f s ∂μ) ^ 2 ≤ ∫ s, f s ^ 2 ∂μ
  by_cases hf : Integrable f μ
  · have h₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ht
    exact sub_nonneg.mp ((variance_eq_sub h₂) ▸ variance_nonneg f μ)
  rw [integral_undef hf, zero_pow (by decide : 2 ≠ 0)]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The variational ratio is bounded by the dimension even for the totalized integral. -/
theorem maynardRatio_le (F : (Fin k → ℝ) → ℝ) : maynardRatio k F ≤ k := by
  have hn : 0 ≤ maynardI k F := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hn.eq_or_lt with hz | h
  · simp [maynardRatio, ← hz]
  have hi : IntegrableOn (fun t ↦ F t ^ 2) (Icc (0 : Fin k → ℝ) 1) := by
    by_contra hf
    exact h.ne' (integral_undef hf)
  refine (div_le_iff₀ h).2 ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ maynardJ_le_maynardI m hi

/-- The dimension bounds Maynard's supremum from above. -/
theorem maynardM_le (k : ℕ) : maynardM k ≤ k := by
  refine Real.sSup_le ?_ (Nat.cast_nonneg _)
  rintro r ⟨F, _, rfl⟩
  exact maynardRatio_le F

/-- Every admissible test function gives a lower bound on Maynard's supremum. -/
theorem IsMaynardAdmissible.ratio_le_maynardM (hF : IsMaynardAdmissible k F) :
    maynardRatio k F ≤ maynardM k := by
  refine le_csSup ?_ ⟨F, hF, rfl⟩
  refine ⟨k, ?_⟩
  rintro r ⟨G, _, rfl⟩
  exact maynardRatio_le G

/-- The variational supremum is nonnegative in every dimension. -/
theorem maynardM_nonneg (k : ℕ) : 0 ≤ maynardM k := by
  apply Real.sSup_nonneg
  rintro r ⟨F, _, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The sum of the coordinate functionals is empty in dimension zero. -/
@[simp] theorem maynardM_zero : maynardM 0 = 0 :=
  le_antisymm (by simpa using maynardM_le 0) (maynardM_nonneg 0)

end TauCeti.SieveMaynard
