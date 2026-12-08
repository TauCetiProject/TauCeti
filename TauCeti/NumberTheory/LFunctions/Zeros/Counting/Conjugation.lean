/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic

/-!
# Conjugation of height-counting functions

Using the rectangular `zeroCount`, we show that
`AnalyticLFunctionData.symmetricZeroCountingFunction` is twice the upper-half-plane count
when positive divisor multiplicities are conjugation invariant and vanish on the real segment.

For the zeta-function counting convention, see Titchmarsh, *The Theory of the Riemann
Zeta-Function*, 2nd ed., §9.2.
-/

public section

open Set Complex
open scoped ComplexConjugate

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-- The `symmetricZeroCountingFunction` is twice the upper-half-plane count if the positive
divisor multiplicity of each point in the upper rectangle agrees with that of its conjugate
and the real segment has no positive divisor multiplicities. -/
theorem symmetricZeroCountingFunction_eq_two_mul_zeroCountingFunction
    (d : AnalyticLFunctionData) (T : ℝ)
    (hconj : ∀ z ∈ Icc 0 1 ×ℂ Ioc 0 T,
      (MeromorphicOn.divisor d.completed univ (conj z)).toNat =
        (MeromorphicOn.divisor d.completed univ z).toNat)
    (hreal : d.symmetricZeroCountingFunction 0 = 0) :
    d.symmetricZeroCountingFunction T = 2 * d.zeroCountingFunction T := by
  rcases le_or_gt 0 T with hT | hT
  · have hsplit : zeroCount d.completed univ (Icc 0 1 ×ℂ Icc (-T) T) =
        zeroCount d.completed univ (Icc 0 1 ×ℂ Ico (-T) 0) +
          zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc 0 T) :=
      zeroCount_reProdIm_Icc_eq_add_of_zero (neg_nonpos.mpr hT) hT
        (zeroCount_support_finite_of_subset_reProdIm_Icc (subset_univ _) subset_rfl) (by
          simpa only [neg_zero, Icc_self] using
            (d.symmetricZeroCountingFunction_eq_zero_iff 0).mp hreal)
    have hcount : zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc 0 T) =
        zeroCount d.completed univ (Icc 0 1 ×ℂ Ico (-T) 0) := by
      simpa only [neg_zero] using zeroCount_reProdIm_Ioc_eq_of_conj hconj
    rw [symmetricZeroCountingFunction_def, hsplit, ← hcount, two_mul, zeroCountingFunction_def]
  · rw [d.symmetricZeroCountingFunction_of_neg hT, d.zeroCountingFunction_of_nonpos hT.le,
      mul_zero]

end TauCeti.LFunctions.AnalyticLFunctionData
