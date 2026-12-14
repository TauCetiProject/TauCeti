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
Lᵖ martingale differences at every extended exponent. The dyadic filtration is sampled
at `n + 1`, so term `i` is measurable at time `i + 1` and has zero integral on events
measurable at time `i`.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {N : ℕ}

/-- Finite cancellative Haar sums with Banach-valued coefficients form Lᵖ martingale
differences for the dyadic filtration sampled at `n + 1`, at every extended exponent. -/
theorem lpDifferences_haarFun_smul (c : Fin N → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp (τ := fun n : ℕ ↦ n + 1)
      (monotone_id.add_const 1)) p
      (fun i x ↦ haarFun (i.val + 1) x • c i) := by
  rw [lpDifferences_iff]
  intro i
  refine ⟨?_, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c i)).comp_memLp'
    (memLp_haarFun p (i.val + 1)), fun A hA _ ↦ ?_⟩
  · exact (measurable_haarFun_dyadicFiltration (i.val + 1)).stronglyMeasurable
      |>.mono (Filtration.comp_apply dyadicFiltration (monotone_id.add_const 1) (i.val + 1)).ge
      |>.aestronglyMeasurable.smul_const (c i)
  · refine ⟨((memLp_haarFun 1 _).integrable le_rfl).smul_const (c i) |>.integrableOn, ?_⟩
    have hA' := (Filtration.comp_apply dyadicFiltration (monotone_id.add_const 1) i.val).le A hA
    rw [integral_smul_const,
      setIntegral_haarFun_eq_zero (n := i.val + 1) (k := i.val + 1) (by omega) le_rfl hA',
      zero_smul]

end TauCeti.unitInterval
