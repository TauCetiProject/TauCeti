/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# Checks for the slope of lozenge measures

* The point masses at the frozen tilings `M₁`, `M₂`, `M₃` (all edges of direction `0`, `1`, `2`)
  have slopes `(1, 0)`, `(0, 1)` and `(0, 0)` (`lozengeSlope_dirac_frozen_zero`, `_one`, `_two`).
* Their average `(δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` has slope `(1/3, 1/3)`
  (`lozengeSlope_frozenAverage`).
* For `ε` distributed as `Bern(s)^{⊗ℤ}`, the row tiling `M_ε` has law of slope `(s, 0)`, and the
  face `W(0)` lies in a lozenge of type `3` with probability `1 − s`
  (`lozengeSlope_rowTilingLaw`, `measureReal_rowTilingLaw_edge_two`).
-/

public section

noncomputable section

open MeasureTheory Set ProbabilityTheory unitInterval
open scoped NNReal

namespace TauCeti.Examples.LozengeSlope

/-- The frozen tiling by lozenges of the single type `k + 1`: all edges of direction `k`. -/
def frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

theorem lozengeSlope_dirac_frozen (k : Fin 3) :
    lozengeSlope (Measure.dirac (frozen k)) =
      (if k = 0 then 1 else 0, if k = 1 then 1 else 0) := by
  rw [lozengeSlope_def]
  fin_cases k <;>
    simp [frozen, measureReal_def, Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)]

/-- `δ_{M₁}` has slope `(1, 0)`. -/
theorem lozengeSlope_dirac_frozen_zero : lozengeSlope (Measure.dirac (frozen 0)) = (1, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- `δ_{M₂}` has slope `(0, 1)`. -/
theorem lozengeSlope_dirac_frozen_one : lozengeSlope (Measure.dirac (frozen 1)) = (0, 1) := by
  simp [lozengeSlope_dirac_frozen]

/-- `δ_{M₃}` has slope `(0, 0)`. -/
theorem lozengeSlope_dirac_frozen_two : lozengeSlope (Measure.dirac (frozen 2)) = (0, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- The average of the three frozen point masses. -/
def frozenAverage : Measure (TriEdge → Bool) :=
  (3 : ℝ≥0)⁻¹ • (Measure.dirac (frozen 0) + Measure.dirac (frozen 1) + Measure.dirac (frozen 2))

/-- `(δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` has slope `(1/3, 1/3)`. -/
theorem lozengeSlope_frozenAverage : lozengeSlope frozenAverage = (1 / 3, 1 / 3) := by
  rw [frozenAverage, ← Measure.coe_nnreal_smul, lozengeSlope_smul, lozengeSlope_add,
    lozengeSlope_add, lozengeSlope_dirac_frozen_zero, lozengeSlope_dirac_frozen_one,
    lozengeSlope_dirac_frozen_two]
  ext <;> norm_num

/-- The law of the row tiling `M_ε` for `ε` distributed as `Bern(s)^{⊗ℤ}`. -/
def rowTilingLaw (s : I) : Measure (TriEdge → Bool) :=
  (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).map rowTiling

theorem measurable_rowTiling : Measurable rowTiling :=
  Measurable.of_eval fun e => by
    simp only [rowTiling_def]
    split_ifs
    · exact measurable_pi_apply _
    · exact (Measurable.of_discrete (f := not)).comp (measurable_pi_apply _)
    · exact measurable_const

/-- The mass under `rowTilingLaw s` of the configurations containing `e` is the mass of the `ε`
with `rowTiling ε e`, and `rowTiling ε e` only depends on `ε e.v.1`. -/
theorem measureReal_rowTilingLaw_eq (s : I) (e : TriEdge) (A : Set Bool)
    (hA : ∀ ε : ℤ → Bool, rowTiling ε e = true ↔ ε 0 ∈ A) :
    (rowTilingLaw s).real {ω | ω e = true} = (Ber(true, false, s)).real A := by
  have hpre : rowTiling ⁻¹' {ω | ω e = true} = (fun ε : ℤ → Bool => ε 0) ⁻¹' A := by
    ext ε
    exact hA ε
  have h0 := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℤ => Ber(true, false, s))
    (measurable_pi_apply 0) (MeasurableSet.of_discrete (s := A))
  rw [Measure.infinitePi_map_eval] at h0
  rw [rowTilingLaw, map_measureReal_apply measurable_rowTiling
    (measurableSet_setOf_apply_eq_true e), hpre, h0]

/-- **The Bernoulli row tilings.** For `ε` distributed as `Bern(s)^{⊗ℤ}`, the law of the row
tiling `M_ε` has slope `(s, 0)`. -/
theorem lozengeSlope_rowTilingLaw (s : I) : lozengeSlope (rowTilingLaw s) = ((s : ℝ), 0) := by
  rw [lozengeSlope_def, measureReal_rowTilingLaw_eq s _ {true} (by simp),
    measureReal_rowTilingLaw_eq s _ ∅ (by simp)]
  simp

/-- For `ε` distributed as `Bern(s)^{⊗ℤ}`, the face `W(0)` lies in a lozenge of type `3`, the edge
`⟨0, 2⟩` of the row tiling `M_ε`, with probability `1 − s`. -/
theorem measureReal_rowTilingLaw_edge_two (s : I) :
    (rowTilingLaw s).real {ω | ω (TriFace.edge ⟨0, true⟩ 2) = true} = 1 - s := by
  rw [measureReal_rowTilingLaw_eq s _ {false} (by simp)]
  simp

end TauCeti.Examples.LozengeSlope
