/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.GeneralizedRiemannHypothesis
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Equivalent forms of the extended Riemann hypothesis

For the Dedekind zeta function of any number field, the divisor formulation in the open strip,
the zero-free right half-plane and the hypothesis for the completed L-function data agree.

The key comparison works for every nonnegative threshold. Reflection preserves the order of
a zero in the strip, so an upper bound on the real parts gives the matching lower bound.
The converse uses nonvanishing on and to the right of the line of real part one. The pole
has order `-1` and is excluded even though the continuation takes the value zero there.
-/

public section

open Complex Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- Away from the simple pole, positive order is exactly vanishing of the continued function.
The pole must be excluded from the value test. -/
theorem meromorphicOrderAt_dedekindZetaC_pos_iff {s : ℂ} :
    0 < meromorphicOrderAt (dedekindZetaC K) s ↔ dedekindZetaC K s = 0 ∧ s ≠ 1 := by
  by_cases hs : s = 1
  · simp [hs, meromorphicOrderAt_dedekindZetaC_one]
  rw [(analyticAt_dedekindZetaC K hs).meromorphicOrderAt_pos_iff_eq_zero, and_iff_left hs]

/-- The conductor and gamma factors do not change the order in the open right half-plane.
This includes the pole at one. -/
theorem meromorphicOrderAt_dedekindZetaC_eq_completed {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt (dedekindZetaC K) s = meromorphicOrderAt (completedDedekindZeta K) s := by
  have h := analyticAt_invDedekindZetaCompletionFactor K s
  have h0 := left_ne_zero_of_mul_eq_one (invDedekindZetaCompletionFactor_mul_eq_one K hs)
  have ho : meromorphicOrderAt (invDedekindZetaCompletionFactor K) s = 0 := by
    rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.mpr h0]
    simp
  rw [meromorphicOrderAt_congr
    (dedekindZetaC_eventuallyEq_invDedekindZetaCompletionFactor_mul K s)]
  exact (meromorphicOrderAt_mul h.meromorphicAt (meromorphic_completedDedekindZeta K s)).trans
    (by rw [ho, zero_add])

/-- Reflection across the center of the critical strip preserves multiplicities. -/
theorem meromorphicOrderAt_dedekindZetaC_one_sub {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    meromorphicOrderAt (dedekindZetaC K) (1 - s) = meromorphicOrderAt (dedekindZetaC K) s := by
  rw [meromorphicOrderAt_dedekindZetaC_eq_completed K (by simpa using hs1),
    meromorphicOrderAt_dedekindZetaC_eq_completed K hs0]
  have heq : (fun w ↦ completedDedekindZeta K (1 - w)) = completedDedekindZeta K :=
    funext (completedDedekindZeta_one_sub K)
  conv_rhs => rw [← heq]
  exact (meromorphicOrderAt_comp_of_deriv_ne_zero (f := completedDedekindZeta K)
    (g := fun w : ℂ ↦ 1 - w) (by fun_prop) (by simp)).symm

/-- For a nonnegative threshold, a zero-free right half-plane confines every zero in the open
strip to the symmetric closed strip. Conversely, confinement excludes zeros to the right
of the threshold, using nonvanishing for real part at least one. -/
theorem zeroFreeRightOf_dedekindZetaC_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    ZeroFreeRightOf σ (dedekindZetaC K) ↔
      ∀ s : ℂ, s.re ∈ Ioo (0 : ℝ) 1 → dedekindZetaC K s = 0 → 1 - σ ≤ s.re ∧ s.re ≤ σ := by
  rw [zeroFreeRightOf_iff]
  constructor
  · intro h s hs hz
    have hle (w : ℂ) (hw : 0 < meromorphicOrderAt (dedekindZetaC K) w) : w.re ≤ σ :=
      le_of_not_gt fun hσw ↦ (h w hσw).not_gt hw
    have hpos := (meromorphicOrderAt_dedekindZetaC_pos_iff K).mpr
      ⟨hz, fun h ↦ by simp [h] at hs⟩
    have hleft := hle (1 - s) (by
      rwa [meromorphicOrderAt_dedekindZetaC_one_sub K hs.1 hs.2])
    rw [sub_re, one_re] at hleft
    exact ⟨sub_le_comm.mp hleft, hle s hpos⟩
  · intro h s hs
    refine le_of_not_gt fun hpos ↦ ?_
    obtain ⟨hz, h1⟩ := (meromorphicOrderAt_dedekindZetaC_pos_iff K).mp hpos
    have hs1 : s.re < 1 := lt_of_not_ge fun hge ↦ dedekindZetaC_ne_zero_of_one_le_re K hge h1 hz
    exact hs.not_ge (h s ⟨hσ.trans_lt hs, hs1⟩ hz).2

/-- The generalized hypothesis for the completed Dedekind data is the half-plane form of ERH.
All the gamma shifts are zero. -/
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
