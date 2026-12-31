/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
public import TauCeti.Probability.RandomSums.MomentBound.InnerProduct
public import TauCeti.Probability.RandomSums.MomentBound.Rademacher
public import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Dimension-free cotype of L¹ and finite ℓ¹ spaces

A scalar moment comparison from the first to the second moment gives the same cotype-two
bound for Hilbert-valued L¹, over any measure space. The bound also holds for finite ℓ¹ spaces,
uniformly in their dimension. Increasing the sequence exponent or the random moment preserves
the bound, so it applies at every matched cotype exponent from two to infinity.

The coefficient law is centered with second moment one. Its scalar moment multiplier is the only
loss: orthogonality gives the Hilbert-space estimate at moment two, and the Bochner cotype transfer
applies at moment one. Real signs give the explicit multiplier `TauCeti.kahaneConst 1 2`;
complex phases satisfy the same bound by comparison with real signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 57–62.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section CenteredLaw

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {T : Type*} [MeasurableSpace T] {μ : Measure T}
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {K : ℝ≥0} {q s : ℝ≥0∞}

/-- A scalar first-to-second moment multiplier for a centered probability law with second moment
one bounds the cotype constant of Hilbert-valued L¹, for every sequence exponent at least two
and random moment at least one. The spatial measure is arbitrary, and the Hilbert fibre need not
be complete. -/
theorem cot_Lp_one_le_of_momentBound (h0 : ∫ z, z ∂ν = 0) (h2 : eLpNorm id 2 ν = 1)
    (hK : MomentBound ν 𝕜 2 1 K) (hq : 2 ≤ q) (hs : 1 ≤ s) : cot (Lp H 1 μ) ν q s ≤ K := by
  have hmem2 : MemLp id 2 ν := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by simp [h2])
  have hmem1 := hmem2.mono_exponent one_le_two
  have hH : cot H ν 2 1 ≤ K := by
    refine (hmem1.cot_le_iff ENNReal.coe_ne_top).2 fun n x ↦ ?_
    have h := eLpNorm_sum_smul_le_mul_eLpNorm_of_forall_scalar ν
      (by norm_num : (0 : ℝ≥0∞) < 1) one_le_two ENNReal.ofNat_ne_top
      (momentBound_iff.1 hK n) x
    rw [← lawNorm_def, ← lawNorm_def, lawNorm_two_eq hmem2 h0, h2, one_mul] at h
    exact h
  calc
    cot (Lp H 1 μ) ν q s ≤ cot (Lp H 1 μ) ν q 1 := cot_anti_moment hs
    _ ≤ cot (Lp H 1 μ) ν 2 1 := cot_anti_sequence_exponent two_ne_zero hq
    _ ≤ cot H ν 2 1 := by
      simpa only [max_eq_left one_le_two] using
        hmem1.cot_Lp_le (E := H) (μ := μ) (q := 2) ENNReal.one_ne_top le_rfl
    _ ≤ K := hH

/-- A scalar first-to-second moment multiplier for a centered probability law with second moment
one bounds the cotype constant of finite Hilbert-valued ℓ¹, independently of the dimension.
Empty coordinate spaces and infinite sequence exponents or random moments are allowed. -/
theorem cot_piLp_one_le_of_momentBound {κ : Type*} [Fintype κ]
    (h0 : ∫ z, z ∂ν = 0) (h2 : eLpNorm id 2 ν = 1) (hK : MomentBound ν 𝕜 2 1 K)
    (hq : 2 ≤ q) (hs : 1 ≤ s) :
    cot (PiLp 1 (fun _ : κ ↦ H)) ν q s ≤ K := by
  classical
  let : MeasurableSpace κ := ⊤
  exact (PiLp.toLpCount 1 𝕜 H).cot_le.trans (cot_Lp_one_le_of_momentBound h0 h2 hK hq hs)

end CenteredLaw

section Rademacher

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {q s : ℝ≥0∞}

/-- Hilbert-valued L¹ has real-sign cotype at most `kahaneConst 1 2`, for every sequence
exponent at least two and random moment at least one, on any measure space. -/
theorem cot_Lp_one_rademacherMeasure_le (hq : 2 ≤ q) (hs : 1 ≤ s) :
    cot (Lp H 1 μ) rademacherMeasure q s ≤ kahaneConst 1 2 := by
  exact cot_Lp_one_le_of_momentBound isUnitLaw_rademacherMeasure.integral_id
    (isUnitLaw_rademacherMeasure.eLpNorm_id two_ne_zero)
    (by simpa using (momentBound_rademacherMeasure (E := ℝ) zero_lt_one zero_lt_two)) hq hs

/-- Finite Hilbert-valued ℓ¹ has real-sign cotype at most `kahaneConst 1 2`, uniformly in
the dimension, for every sequence exponent at least two and random moment at least one. -/
theorem cot_piLp_one_rademacherMeasure_le {κ : Type*} [Fintype κ]
    (hq : 2 ≤ q) (hs : 1 ≤ s) :
    cot (PiLp 1 (fun _ : κ ↦ H)) rademacherMeasure q s ≤ kahaneConst 1 2 := by
  exact cot_piLp_one_le_of_momentBound isUnitLaw_rademacherMeasure.integral_id
    (isUnitLaw_rademacherMeasure.eLpNorm_id two_ne_zero)
    (by simpa using (momentBound_rademacherMeasure (E := ℝ) zero_lt_one zero_lt_two)) hq hs

end Rademacher

section Phase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {q s : ℝ≥0∞}

/-- Complex Hilbert-valued L¹ has phase cotype at most the real-sign multiplier
`kahaneConst 1 2`, for every sequence exponent at least two and random moment at least one. -/
theorem cot_Lp_one_phaseLaw_le (hq : 2 ≤ q) (hs : 1 ≤ s) :
    cot (Lp H 1 μ) phaseLaw q s ≤ kahaneConst 1 2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  exact cot_phaseLaw_le_rademacherMeasure.trans (cot_Lp_one_rademacherMeasure_le hq hs)

/-- Finite complex Hilbert-valued ℓ¹ has phase cotype at most `kahaneConst 1 2`, uniformly
in the dimension, for every sequence exponent at least two and random moment at least one. -/
theorem cot_piLp_one_phaseLaw_le {κ : Type*} [Fintype κ] (hq : 2 ≤ q) (hs : 1 ≤ s) :
    cot (PiLp 1 (fun _ : κ ↦ H)) phaseLaw q s ≤ kahaneConst 1 2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  exact cot_phaseLaw_le_rademacherMeasure.trans (cot_piLp_one_rademacherMeasure_le hq hs)

end Phase

end TauCeti.TypeCotype
