/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Normed.Lp.Dual.Family
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Optimal dual cotype bounds

The optimal cotype constant of the continuous dual is bounded by the primal type
constant at conjugate sequence exponents and conjugate random moments. The coefficients
are independent with a centered law of second absolute moment one, and their conjugates
are used on the dual side. For a conjugation-invariant law this is the same coefficient
law on both sides. The exponents one and infinity are included.

The finite-length and uniform statements use extended constants and remain valid when
the primal type constant is infinite. No completeness or reflexivity is required.
The sequence-duality step is `PiLp.ofReal_norm_toLp_le_of_enorm_sum_apply_le`, shared with
`TauCeti.norm_toLp_dual_le_mul_rademacherMoment` for real signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p q r s C : ℝ≥0∞} [p.HolderConjugate q] [r.HolderConjugate s]

/-- A primal type bound at one finite length yields dual cotype at that length,
with separately conjugate sequence and moment exponents. The multiplier may be infinite. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_dual_le_mul_lawNorm
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hC : ∀ x : ι → E, lawNorm ν r x ≤ C * ENNReal.ofReal ‖WithLp.toLp p x‖)
    (f : ι → StrongDual 𝕜 E) :
    ENNReal.ofReal ‖WithLp.toLp q f‖ ≤ C * lawNorm (ν.map star) s f := by
  refine PiLp.ofReal_norm_toLp_le_of_enorm_sum_apply_le (p := p) f fun x ↦ ?_
  calc
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm (ν.map star) s f * lawNorm ν r x :=
      hr.enorm_sum_apply_le_lawNorm_mul hs hmean hsecond f _
    _ ≤ lawNorm (ν.map star) s f * (C * ENNReal.ofReal ‖WithLp.toLp p x‖) :=
      mul_le_mul_right (hC _) _
    _ = (C * lawNorm (ν.map star) s f) * ENNReal.ofReal ‖WithLp.toLp p x‖ := by ac_rfl

/-- At each finite length, primal type bounds dual cotype for the conjugate coefficient
law, at conjugate sequence exponents and conjugate random moments. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_dual_map_star_le_typeAt
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (n : ℕ) :
    cotypeAt (StrongDual 𝕜 E) (ν.map star) q s n ≤ typeAt E ν p r n := by
  rw [cotypeAt_def]
  refine iSup_le fun f ↦ ENNReal.div_le_of_le_mul ?_
  exact hr.ofReal_norm_toLp_dual_le_mul_lawNorm hs hmean hsecond
    (fun x ↦ lawNorm_le_typeAt_mul x) f

/-- Uniform primal type bounds dual cotype for the conjugate coefficient law. -/
theorem _root_.MeasureTheory.MemLp.cot_dual_map_star_le_tau
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    cot (StrongDual 𝕜 E) (ν.map star) q s ≤ tau E ν p r := by
  rw [cot_def, tau_def]
  exact iSup_mono fun n ↦ hr.cotypeAt_dual_map_star_le_typeAt hs hmean hsecond n

/-- For a conjugation-invariant centered normalized law, primal type bounds dual cotype
at each length, using the same law and conjugate sequence and moment exponents. -/
theorem cotypeAt_dual_le_typeAt (hconj : ν.map star = ν)
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (n : ℕ) :
    cotypeAt (StrongDual 𝕜 E) ν q s n ≤ typeAt E ν p r n := by
  simpa only [hconj] using hr.cotypeAt_dual_map_star_le_typeAt hs hmean hsecond n

/-- For a conjugation-invariant centered normalized law, the optimal dual cotype constant
is at most the primal type constant, with conjugate sequence and moment exponents. -/
theorem cot_dual_le_tau (hconj : ν.map star = ν)
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    cot (StrongDual 𝕜 E) ν q s ≤ tau E ν p r := by
  simpa only [hconj] using hr.cot_dual_map_star_le_tau hs hmean hsecond

/-- For a conjugation-invariant centered unit law, primal type bounds dual cotype for
every pair of conjugate sequence exponents and every pair of conjugate moment exponents,
including type one with cotype infinity. -/
theorem cot_dual_le_tau_of_unit (hconj : ν.map star = ν)
    (hunit : ∀ᵐ z ∂ν, ‖z‖ = 1) (hmean : ∫ z, z ∂ν = 0) :
    cot (StrongDual 𝕜 E) ν q s ≤ tau E ν p r := by
  have htop : MemLp id ∞ ν :=
    memLp_top_of_bound aestronglyMeasurable_id 1 (hunit.mono fun _ hz ↦ hz.le)
  apply cot_dual_le_tau hconj (htop.mono_exponent le_top) (htop.mono_exponent le_top) hmean
  calc
    (∫ z, ‖z‖ ^ 2 ∂ν) = ∫ _ : 𝕜, (1 : ℝ) ∂ν :=
      integral_congr_ae (hunit.mono fun _ hz ↦ by simp [hz])
    _ = 1 := by simp

/-- For a unit probability law, such as uniform signs or phases, the dual of a space with finite
type constant has finite cotype constant at conjugate sequence and moment exponents, for the same
law. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.cot_dual_lt_top (hν : IsUnitLaw ν)
    (ht : tau E ν p r < ∞) : cot (StrongDual 𝕜 E) ν q s < ∞ :=
  (cot_dual_le_tau_of_unit hν.map_star_eq hν.ae_norm_eq_one hν.integral_id).trans_lt ht

end TauCeti.TypeCotype

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p q r s : ℝ≥0∞} [p.HolderConjugate q] [r.HolderConjugate s]

/-- Real-sign type bounds dual cotype at conjugate sequence and moment exponents,
including the endpoint of matching type one and cotype infinity. -/
theorem cot_rademacherMeasure_dual_le_tau :
    cot (StrongDual ℝ E) Probability.rademacherMeasure q s ≤
      tau E Probability.rademacherMeasure p r := by
  apply cot_dual_le_tau_of_unit
  · have he : (starRingEnd ℝ : ℝ → ℝ) = id := funext fun _ ↦ RCLike.conj_to_real
    simpa only [RCLike.star_def, he] using
      (Measure.map_id (μ := Probability.rademacherMeasure))
  · exact ProbabilityTheory.HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  · exact Probability.integral_id_rademacherMeasure

end TauCeti.TypeCotype
