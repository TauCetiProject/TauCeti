/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

/-!
# Checks for the slope of lozenge measures

* The point masses at the frozen tilings `M₁`, `M₂`, `M₃` (all edges of direction `0`, `1`, `2`)
  have slopes `(1, 0)`, `(0, 1)` and `(0, 0)` (`lozengeSlope_dirac_frozen_zero`, `_one`, `_two`).
* The rotation `ρ` carries `M₁` to `M₂`, so `ρ_* δ_{M₁} = δ_{M₂}`
  (`map_edgePermConfig_rot_dirac_frozen_zero`), matching the slope `(1 − 1 − 0, 1) = (0, 1)` that
  `TauCeti.lozengeSlope_map_edgePermConfig_rot` gives for the rotation of `δ_{M₁}`
  (`lozengeSlope_map_edgePermConfig_rot_dirac_frozen_zero`).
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

/-- `δ_{M_{k+1}}` has slope `([k = 0], [k = 1])`. -/
theorem lozengeSlope_dirac_frozen (k : Fin 3) :
    lozengeSlope (Measure.dirac (frozen k)) =
      (if k = 0 then 1 else 0, if k = 1 then 1 else 0) := by
  unfold frozen
  fin_cases k <;> simp [Prod.ext_iff]

/-- `δ_{M₁}` has slope `(1, 0)`. -/
theorem lozengeSlope_dirac_frozen_zero : lozengeSlope (Measure.dirac (frozen 0)) = (1, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- `δ_{M₂}` has slope `(0, 1)`. -/
theorem lozengeSlope_dirac_frozen_one : lozengeSlope (Measure.dirac (frozen 1)) = (0, 1) := by
  simp [lozengeSlope_dirac_frozen]

/-- `δ_{M₃}` has slope `(0, 0)`. -/
theorem lozengeSlope_dirac_frozen_two : lozengeSlope (Measure.dirac (frozen 2)) = (0, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- `ρ` carries the frozen tiling by lozenges of type `k + 1` to that of type `k + 2`. -/
theorem edgePermConfig_rot_frozen (k : Fin 3) :
    edgePermConfig TriEdge.rot (frozen k) = frozen (k + 1) := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  simp [frozen]

/-- `ρ_* δ_{M₁} = δ_{M₂}`. -/
theorem map_edgePermConfig_rot_dirac_frozen_zero :
    (Measure.dirac (frozen 0)).map (edgePermConfig TriEdge.rot) = Measure.dirac (frozen 1) := by
  rw [Measure.map_dirac' (edgePermConfig TriEdge.rot).measurable, edgePermConfig_rot_frozen,
    zero_add]

/-- The rotation formula `slope (ρ_* μ) = (1 − s − t, s)` at `μ = δ_{M₁}` gives `(0, 1)`, the slope
of `δ_{M₂}`. -/
theorem lozengeSlope_map_edgePermConfig_rot_dirac_frozen_zero :
    lozengeSlope ((Measure.dirac (frozen 0)).map (edgePermConfig TriEdge.rot)) = (0, 1) ∧
      lozengeSlope (Measure.dirac (frozen 1)) = (0, 1) := by
  refine ⟨?_, lozengeSlope_dirac_frozen_one⟩
  have h := lozengeSlope_dirac_frozen_zero
  -- `frozen 0` is the configuration `fun e => decide (e.k = 0)` of the frozen-tiling API.
  unfold frozen at h ⊢
  rw [lozengeSlope_map_edgePermConfig_rot
    (by rw [ae_dirac_eq]; exact (isFrozenTiling_decide_k_eq 0).isTiling), h]
  norm_num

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

/-- If membership of `e` in `M_ε` is decided by `ε 0 ∈ A`, the `rowTilingLaw s`-mass of the
configurations containing `e` is the Bernoulli mass of `A`. -/
theorem measureReal_rowTilingLaw_eq (s : I) (e : TriEdge) (A : Set Bool)
    (hA : ∀ ε : ℤ → Bool, rowTiling ε e = true ↔ ε 0 ∈ A) :
    (rowTilingLaw s).real {ω | ω e = true} = (Ber(true, false, s)).real A := by
  have hpre : rowTiling ⁻¹' {ω | ω e = true} = (fun ε : ℤ → Bool => ε 0) ⁻¹' A := by
    ext ε
    exact hA ε
  have h0 := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℤ => Ber(true, false, s))
    (measurable_pi_apply 0) (MeasurableSet.of_discrete (s := A))
  rw [Measure.infinitePi_map_eval] at h0
  rw [rowTilingLaw, map_measureReal_apply continuous_rowTiling.measurable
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
