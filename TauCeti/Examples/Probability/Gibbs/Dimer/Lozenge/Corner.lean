/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling

/-!
# Checks for the corners of the slope triangle

* `δ_{M₁}` has slope `(1, 0)`, while the mixture `(δ_{M₁} + δ_{M₂}) / 2` has slope `(1/2, 1/2)`,
  not a corner (`lozengeSlope_dirac_frozen_zero`, `lozengeSlope_half_dirac_frozen_add`).
* Invariance is used: the point mass at the row tiling `M_ε` with `ε = 1_{[0,∞)}` contains the
  edge `⟨0, 0⟩` almost surely but is not `δ_{M₁}` (`measure_setOf_apply_zero_eq_one_dirac_step`,
  `dirac_rowTiling_step_ne_dirac_frozen_zero`).
* The fibre of `𝒢_inv` over the corner `(1, 0)` is the single point `δ_{M₁}`
  (`setOf_lozengeSlope_eq_one_zero`), which is a face of `𝒢_inv`
  (`isExtreme_singleton_dirac_frozen`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.LozengeCorner

/-- The frozen tiling by lozenges of the single type `k + 1`: all edges of direction `k`. -/
abbrev frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

/-- `δ_{M₁}` has slope `(1, 0)`. -/
theorem lozengeSlope_dirac_frozen_zero : lozengeSlope (Measure.dirac (frozen 0)) = (1, 0) :=
  (lozengeSlope_eq_one_zero_iff (by
    rw [ae_dirac_eq]
    exact (isFrozenTiling_decide_k_eq 0).isTiling)).2 rfl

/-- The mixture `(δ_{M₁} + δ_{M₂}) / 2` has slope `(1/2, 1/2)`, which is not a corner. -/
theorem lozengeSlope_half_dirac_frozen_add :
    lozengeSlope ((2 : ℝ≥0)⁻¹ • Measure.dirac (frozen 0) + (2 : ℝ≥0)⁻¹ • Measure.dirac (frozen 1)) =
      (1 / 2, 1 / 2) ∧ (1 / 2, 1 / 2) ∉ ({(1, 0), (0, 1), (0, 0)} : Set (ℝ × ℝ)) := by
  refine ⟨?_, by norm_num⟩
  rw [lozengeSlope_add_smul, Prod.ext_iff]
  simp [frozen, lozengeSlope_def, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)]

/-- The step sequence `1_{[0,∞)}`. -/
def step (x : ℤ) : Bool :=
  decide (0 ≤ x)

/-- The point mass at `M_{1_{[0,∞)}}` contains the edge `⟨0, 0⟩` almost surely. -/
theorem measure_setOf_apply_zero_eq_one_dirac_step :
    Measure.dirac (rowTiling step) {ω | ω ⟨0, 0⟩ = true} = 1 := by
  rw [Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)]
  simp [step]

/-- The point mass at `M_{1_{[0,∞)}}` is not `δ_{M₁}`: the edge `⟨(-1, 0), 0⟩` is absent from
`M_{1_{[0,∞)}}`. Its density of the edge `⟨0, 0⟩` is one, so the invariance in
`TauCeti.lozengeEdgeDensity_eq_one_iff` cannot be dropped. -/
theorem dirac_rowTiling_step_ne_dirac_frozen_zero :
    Measure.dirac (rowTiling step) ≠ Measure.dirac (frozen 0) := by
  intro h
  have := congrArg (fun μ : Measure (TriEdge → Bool) => μ {ω | ω ⟨(-1, 0), 0⟩ = true}) h
  simp only [Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)] at this
  simp [step, frozen] at this

/-- The fibre of `𝒢_inv` over the corner `(1, 0)` is the single point `δ_{M₁}`. -/
theorem setOf_lozengeSlope_eq_one_zero :
    {μ | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (1, 0)} = {Measure.dirac (frozen 0)} := by
  ext μ
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hs⟩
    obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
    have := hG.isProbabilityMeasure
    exact (lozengeSlope_eq_one_zero_iff hG.ae_isTiling).1 hs
  · rintro rfl
    exact ⟨dirac_decide_k_eq_mem_lozengeGibbsInvariant 0, lozengeSlope_dirac_frozen_zero⟩

/-- The single point `δ_{M₁}` of the fibre over `(1, 0)` is a face of `𝒢_inv`. -/
theorem isExtreme_singleton_dirac_frozen :
    IsExtreme ℝ≥0∞ lozengeGibbsInvariant {Measure.dirac (frozen 0)} :=
  isExtreme_singleton.2 (dirac_decide_k_eq_mem_extremePoints_lozengeGibbsInvariant 0)

end TauCeti.Examples.LozengeCorner
