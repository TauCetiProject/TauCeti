/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic
public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.Probability.Process.Filtration.Comp

/-!
# Haar martingale differences

Finite sequences of cancellative Haar functions with Banach-valued coefficients are
Lᵖ martingale differences at every extended exponent. More generally, sums over consecutive
blocks are differences for the filtration sampled at the block boundaries. For singleton
blocks, the dyadic filtration is sampled at `n + 1`, so term `i` is measurable at time
`i + 1` and has zero integral on events measurable at time `i`.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {N : ℕ}

/-- Blocks of cancellative Haar functions form Lᵖ martingale differences when the
filtration is sampled at the nondecreasing block boundaries. -/
theorem lpDifferences_sum_Ico_haarFun_smul {τ : ℕ → ℕ} (hτ : Monotone τ)
    (hτ0 : 0 < τ 0) (c : Fin N → ℕ → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp hτ) p
      (fun i x ↦ ∑ k ∈ Finset.Ico (τ i.val) (τ (i.val + 1)), haarFun k x • c i k) := by
  rw [lpDifferences_iff]
  intro i
  have hint (k : ℕ) : Integrable (fun x ↦ haarFun k x • c i k) volume :=
    ((memLp_haarFun 1 k).integrable le_rfl).smul_const _
  refine ⟨?_, memLp_finsetSum _ (fun k _ ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c i k)).comp_memLp'
      (memLp_haarFun p k)), fun A hA _ ↦ ?_⟩
  · apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro k hk
    exact ((measurable_haarFun_dyadicFiltration k).mono
      (dyadicFiltration.mono (Finset.mem_Ico.mp hk).2) le_rfl).stronglyMeasurable
      |>.mono (Filtration.comp_apply dyadicFiltration hτ (i.val + 1)).ge
      |>.smul_const _
  · refine ⟨(integrable_finsetSum _ fun k _ ↦ hint k).integrableOn, ?_⟩
    rw [integral_finsetSum _ fun k _ ↦ (hint k).integrableOn]
    apply Finset.sum_eq_zero
    intro k hk
    rw [integral_smul_const, setIntegral_haarFun_eq_zero
      (lt_of_lt_of_le (hτ0.trans_le (hτ (Nat.zero_le _))) (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).1 ((Filtration.comp_apply dyadicFiltration hτ i.val).le A hA),
      zero_smul]

/-- Finite cancellative Haar sums with Banach-valued coefficients form Lᵖ martingale
differences for the dyadic filtration sampled at `n + 1`, at every extended exponent. -/
theorem lpDifferences_haarFun_smul (c : Fin N → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp (τ := fun n : ℕ ↦ n + 1)
      (monotone_id.add_const 1)) p
      (fun i x ↦ haarFun (i.val + 1) x • c i) := by
  simpa only [id_eq, Nat.Ico_succ_singleton, Finset.sum_singleton] using
    lpDifferences_sum_Ico_haarFun_smul (monotone_id.add_const 1) (by decide)
      (fun i _ ↦ c i) p

end TauCeti.unitInterval
