/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.DepthWeight
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The mass of the points near the box under the group measures

For a place datum `F`, if each floor `a` with `l ≤ a < ϱ + 2` gives the points `σ` with `σ g`
near the box at `a + 1` mass at most `V`, then the measure `θ_{≥l} = θ_l ∗ θ_{≥l+1}` gives the
`g` with `g c` near the box at the top mass at most `V^{ϱ+2-l}`
(`TauCeti.PlaceData.quotientMeasureFrom_setOf_isFloorNear_le`). The proof peels off the lowest
floor, using that the points of `G_{l+1}` keep the nearness at `l + 1`.

## References

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean):
`quotientMeasureFrom_isNear_le` in `src/New/Spanning/Frames/Correlations.lean`.
-/

public section

open MeasureTheory Measure Matrix Set
open scoped ENNReal

namespace TauCeti.PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [PolishSpace A] [BorelSpace A]
  {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}
  {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {F : PlaceData P ϱ hT ι m}

/-- If each floor `a` with `l ≤ a < ϱ + 2` gives the points near the box mass at most `V`, then
`θ_{≥l}` gives the `g` with `g c` near the box at the top mass at most `V^{ϱ+2-l}`. -/
theorem quotientMeasureFrom_setOf_isFloorNear_le {V : ℝ≥0∞} (l : ℕ)
    (hV : ∀ a : ℕ, l ≤ a → a < ϱ + 2 → F.FloorMassLe a 1 V) (c : unitaryGroupOf (splitGram ϱ T)) :
    F.quotientMeasureFrom l {g | IsFloorNear F.box (ϱ + 2) (g * c)} ≤ V ^ (ϱ + 2 - l) := by
  -- Peel off the lowest floor `l`, which gives mass at most `V`.
  induction h : ϱ + 2 - l generalizing l c with
  | zero =>
    rw [F.quotientMeasureFrom_of_gt (by omega), pow_zero]
    exact prob_le_one
  | succ i ih =>
    have h_near (j : ℕ) (c : unitaryGroupOf (splitGram ϱ T)) :
        MeasurableSet {g : unitaryGroupOf (splitGram ϱ T) | IsFloorNear F.box j (g * c)} :=
      measurable_mul_const c (isClosed_setOf_isFloorNear F.isCompact_box j).measurableSet
    set N := {σ : unitaryGroupOf (splitGram ϱ T) | IsFloorNear F.box (l + 1) (σ * c)}
    have h_mass (σ : unitaryGroupOf (splitGram ϱ T)) :
        F.quotientMeasureFrom (l + 1) {x | IsFloorNear F.box (ϱ + 2) (x * σ * c)} ≤
          N.indicator (fun _ ↦ V ^ i) σ := by
      by_cases hσ : σ ∈ N
      · rw [indicator_of_mem hσ]
        simpa only [mul_assoc] using
          ih (l + 1) (fun a ha hb ↦ hV a (by omega) hb) (σ * c) (by omega)
      · -- Off `N`, no point `x σ c` with `x ∈ G_{l+1}` is near at the top.
        rw [indicator_of_notMem hσ]
        refine le_of_eq (measure_mono_null (fun x hx ↦ ?_)
          (ae_iff.1 (F.ae_quotientMeasureFrom_mem_floorFixingSubgroup (l + 1))))
        intro hmem
        refine hσ (IsFloorNear.of_floorFixingSubgroup_mul (K := F.box) (i := ϱ + 2) ?_ hmem
          (by omega))
        simpa only [mem_ofPred_eq, mul_assoc] using hx
    calc F.quotientMeasureFrom l {g | IsFloorNear F.box (ϱ + 2) (g * c)}
        = ∫⁻ σ, F.quotientMeasureFrom (l + 1) {x | IsFloorNear F.box (ϱ + 2) (x * σ * c)}
            ∂F.floorMeasure l := by
          rw [F.quotientMeasureFrom_eq_mconv l, mconv_apply_eq_lintegral (h_near _ c)]
          rfl
      _ ≤ ∫⁻ σ, N.indicator (fun _ ↦ V ^ i) σ ∂F.floorMeasure l := lintegral_mono h_mass
      _ = V ^ i * F.floorMeasure l N := lintegral_indicator_const (h_near _ c) _
      _ ≤ V ^ i * V := by
          gcongr
          exact floorMassLe_one_iff.1 (hV l le_rfl (by omega)) c
      _ = V ^ (i + 1) := (pow_succ V i).symm

end TauCeti.PlaceData
