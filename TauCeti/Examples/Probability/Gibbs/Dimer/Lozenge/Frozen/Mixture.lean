/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Mixture
public import TauCeti.Examples.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic

/-!
# Checks for the extreme points of slope fibres

For `ν₃ = (δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` (`TauCeti.Examples.LozengeFrozen.frozenAverage`, which
lies in `𝒢_inv`, is not ergodic and gives the invariant event `{M₁}` mass `1/3`, Checks in
`TauCeti.Examples.LozengeFrozen`):

* `ν₃` has slope `(1/3, 1/3)` (`lozengeSlope_frozenAverage`);
* `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)`
  (`frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq`), but not an extreme point of `𝒢_inv`
  (`frozenAverage_notMem_extremePoints_lozengeGibbsInvariant`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.LozengeFrozenMixture

open LozengeFrozen

/-- `ν₃` is carried by the frozen tilings. -/
theorem ae_exists_eq_decide_k_eq_frozenAverage :
    ∀ᵐ ω ∂frozenAverage, ∃ k : Fin 3, ω = fun e => decide (e.k = k) := by
  rw [frozenAverage_def, Measure.ae_ennreal_smul_measure_iff (by simp), ae_add_measure_iff,
    ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, ae_dirac_eq]
  exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨2, rfl⟩⟩

/-- `ν₃` has slope `(1/3, 1/3)`. -/
theorem lozengeSlope_frozenAverage : lozengeSlope frozenAverage = (1 / 3, 1 / 3) := by
  rw [frozenAverage_def, lozengeSlope_smul, lozengeSlope_add, lozengeSlope_add]
  ext <;> simp

/-- `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)`. -/
theorem frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq :
    frozenAverage ∈ extremePoints ℝ≥0∞
      {ν | ν ∈ lozengeGibbsInvariant ∧ lozengeSlope ν = (1 / 3, 1 / 3)} := by
  have := (mem_lozengeGibbsInvariant_iff.1
    frozenAverage_mem_lozengeGibbsInvariant).1.isProbabilityMeasure
  exact lozengeSlope_frozenAverage ▸
    mem_extremePoints_setOf_lozengeSlope_eq_of_ae_exists_eq_decide_k_eq
      ae_exists_eq_decide_k_eq_frozenAverage

/-- `ν₃` is not an extreme point of `𝒢_inv`, since it is not ergodic. -/
theorem frozenAverage_notMem_extremePoints_lozengeGibbsInvariant :
    frozenAverage ∉ extremePoints ℝ≥0∞ lozengeGibbsInvariant := fun h =>
  not_ergodicVAdd_frozenAverage ((mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd
    frozenAverage_mem_lozengeGibbsInvariant).1 h)

end TauCeti.Examples.LozengeFrozenMixture
