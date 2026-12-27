/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Strip
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.GeneralizedRiemannHypothesis
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane

/-!
# Equivalent forms of the extended Riemann hypothesis

For the Dedekind zeta function of any number field, the divisor formulation in the open strip,
the zero-free right half-plane and the hypothesis for the completed L-function data agree.

The arbitrary-threshold result in `TauCeti.NumberTheory.LFunctions.DedekindZeta.Strip`
specializes at one half to collapse the symmetric strip to the critical line.
-/

public section

open Complex Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- The generalized hypothesis for the completed Dedekind data is the half-plane form of ERH.
All the gamma shifts are zero. -/
@[simp]
theorem dedekindZetaData_generalizedRiemannHypothesis_iff :
    (dedekindZetaData K).GeneralizedRiemannHypothesis ↔
      NumberField.ExtendedRiemannHypothesis K := by
  have hfe := dedekindZetaData_hasFunctionalEquation K
  rw [NumberField.extendedRiemannHypothesis_iff, ← dedekindZetaData_continuedL]
  apply hfe.generalizedRiemannHypothesis_iff_zeroFreeRightOf_continuedL_of_shifts
    (dedekindZetaData_hasMeromorphicContinuation K).meromorphic
  · intro μ hμ
    rw [dedekindZetaData_gammaR] at hμ
    obtain rfl := Multiset.eq_of_mem_replicate hμ
    simp
  · intro ν hν
    rw [dedekindZetaData_gammaC] at hν
    obtain rfl := Multiset.eq_of_mem_replicate hν
    simp

end TauCeti.LFunctions

namespace TauCeti

open LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- The divisor formulation of ERH can be tested on the actual values in the open critical
strip, where the continued function is analytic and has finite order. -/
theorem dedekindERH_iff_mem_Ioo :
    DedekindERH K ↔ ∀ s : ℂ, s.re ∈ Ioo 0 1 → dedekindZetaC K s = 0 → s.re = 1 / 2 := by
  rw [dedekindERH_def]
  simp only [mem_reProdIm, mem_univ, and_true]
  refine forall₂_congr fun s hs ↦ ?_
  rw [(meromorphic_dedekindZetaC K).meromorphicOn.zero_lt_divisor_iff_of_analyticAt
    (analyticAt_dedekindZetaC K fun h ↦ by simp [h] at hs) (mem_univ s)
    (meromorphicOrderAt_dedekindZetaC_ne_top K s)]

/-- The critical-strip and half-plane formulations of the extended Riemann hypothesis agree
for every number field. At threshold one half the two sides of the symmetric strip coincide. -/
theorem dedekindERH_iff_extendedRiemannHypothesis :
    DedekindERH K ↔ NumberField.ExtendedRiemannHypothesis K := by
  rw [dedekindERH_iff_mem_Ioo, NumberField.extendedRiemannHypothesis_iff,
    zeroFreeRightOf_dedekindZetaC_iff K (by norm_num)]
  refine forall₃_congr fun _ _ _ ↦ ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← le_antisymm_iff, eq_comm]

end TauCeti
