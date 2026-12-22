/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Fiber
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Fiber
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The inverted group measure and Haar measure at `ℂ`

Let `J` be the split form of `diag(1_κ, -1)` over `ℂ`, and let `F` be a place datum
(`TauCeti.PlaceData`) for `J` whose measure `μ_H` is the image of the Haar probability measure of
`U(κ)` under the embedding `ι : U(κ) → U(J)` (`TauCeti.splitInclusion`). This file bounds the image
under inversion of the measure `M` of the group (`TauCeti.PlaceData.groupMeasure`):

`M⁻¹ ≤ (vol U(k))⁻¹ μ^c`, with `k = |κ|`

and `μ^c` the Cayley measure of `U(J)`. For the compact-dual measure `μ^c / vol U(r)`, with `r` the
size of `J`, the constant is `vol U(r) / vol U(k)`.

Inversion reverses convolutions and preserves `μ_H`, so `M⁻¹ = m⁻¹ ∗ θ_ϱ⁻¹ ∗ μ_H`, where `m` is the
part of the floors below `ϱ` and `θ_ϱ` is the measure of the top floor. The measure
`2 ^ (-(2 ϱ + 1)) m⁻¹ ∗ θ_ϱ⁻¹` is below the Gram fiber at the basis vectors `e_a`, `z`, `e*_a`
(`GroupMeasure/Fiber.lean`). These are the basis vectors that `ι(U(κ))` fixes, and convolving such a
measure with `μ_H` gives at most `(2 ^ (2 ϱ + 1) vol U(k))⁻¹ μ^c`
(`TauCeti.mconv_splitInclusion_le`).

## Main results

* `TauCeti.PlaceData.inv_groupMeasure_le`: the bound.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), file `src/New/Spanning/Frames/RealPlaceGauge.lean`,
declaration `New.Floors.RealPlaceSizes.inv_groupMeasure_le`, which is stated there for one explicit
place datum and the compact-dual measure.
-/

public section

open MeasureTheory Matrix Matrix.unitaryGroupOf TauCeti.Matrix
open scoped ENNReal MeasureTheory

namespace TauCeti.PlaceData

variable {ϱ : ℕ} {κ : Type*}

/-! ### The basis vectors that `U(κ)` fixes -/

/-- The indices of the basis vectors `e_0, …, e_{ϱ-1}, z, e*_0, …, e*_{ϱ-1}`, in this order. -/
private def frameDualIndex : Fin (ϱ + 1 + ϱ) → BesselIndex ϱ κ :=
  Sum.elim besselFrame (fun a ↦ .inr (.inr a)) ∘ finSumFinEquiv.symm

private theorem frameDualIndex_injective :
    Function.Injective (frameDualIndex (ϱ := ϱ) (κ := κ)) := by
  refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
  simp [Function.Injective, Fin.forall_fin_succ']

private theorem range_frameDualIndex : Set.range (frameDualIndex (ϱ := ϱ) (κ := κ)) =
    insert (BesselIndex.z ϱ κ) {i | splitFloor i < ϱ} := by
  rw [frameDualIndex, finSumFinEquiv.symm.surjective.range_comp]
  ext (a | (i | ⟨⟩) | a) <;> simp [Fin.exists_fin_succ']

/-- The columns of the identity matrix at these indices are the Bessel frame followed by the dual
vectors. -/
private theorem submatrix_frameDualIndex [DecidableEq κ] :
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix id frameDualIndex =
      (fromCols besselFrameMatrix (besselDualCols 0 0)).submatrix id finSumFinEquiv.symm := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases j with j | j <;> rcases i with a | (i | ⟨⟩) | a <;>
    simp [frameDualIndex, besselDualCols_def, Matrix.one_apply]

/-! ### The bound -/

variable [Fintype κ] [DecidableEq κ] {hT : (middleGram (κ := κ) (1 : ℂ)).IsHermitian}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData HermitianPlace.complex ϱ hT ι m)

/-- The measure of the group under inversion: the floors below `ϱ`, the top floor, and `μ_H`. The
Heisenberg measures of the two upper floors are the unit mass at `1`. -/
private theorem inv_groupMeasure_eq : F.groupMeasure.inv =
    ((F.partialGroupMeasure 0 ϱ).inv ∗ₘ (F.floorMeasure ϱ).inv) ∗ₘ F.measureH.inv := by
  have h_dirac : (Measure.dirac
      (1 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))).inv = .dirac 1 := by
    rw [Measure.inv, Measure.map_dirac' measurable_inv, inv_one]
  rw [groupMeasure_eq_partialGroupMeasure, F.inv_partialGroupMeasure_succ 0 (ϱ + 1),
    F.inv_partialGroupMeasure_succ 0 ϱ]
  simp [h_dirac]

/-- **The inverted measure of the group is at most a multiple of Haar measure.** Let `J` be the
split form of `diag(1_κ, -1)`, and let `F` be a place datum for `J` at `ℂ` whose measure `μ_H` is
the image of the Haar probability measure `μ` of `U(κ)`. Then the image under inversion of the
measure of the group is at most `(vol U(|κ|))⁻¹` times the Cayley measure of `U(J)`, built from the
Lebesgue measure of the skew-Hermitian matrices in any enumeration `e` of the basis. -/
theorem inv_groupMeasure_le [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hF : F.measureH = μ.map (splitInclusion ϱ 1)) {r : ℕ} (e : BesselIndex ϱ κ ≃ Fin r) :
    F.groupMeasure.inv ≤ (ENNReal.ofReal (unitaryGroupVolume (Fintype.card κ)))⁻¹ •
      cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
        ((skewHermitianLebesgue r).map (reindexSkewAdjoint ℝ e.symm)) := by
  have := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  have h_inv : F.measureH.inv = μ.map (splitInclusion ϱ 1) := by
    have := Measure.isInvInvariant_map μ (f := splitInclusion ϱ (1 : ℂ))
      (continuous_splitInclusion ϱ 1).measurable.aemeasurable
    rw [hF, Measure.inv_eq_self]
  have h_fiber := F.isLeFiberMeasure_gram_inv_partialGroupMeasure_mconv_inv_floorMeasure
    frameDualIndex_injective range_frameDualIndex
  rw [submatrix_frameDualIndex] at h_fiber
  have h2 : (2 : ℝ≥0∞) ^ (2 * ϱ + 1) ≠ 0 := by simp
  have h2' : (2 : ℝ≥0∞) ^ (2 * ϱ + 1) ≠ ∞ := by simp
  have h_cancel : (2 : ℝ≥0∞) ^ (2 * ϱ + 1) * 2⁻¹ ^ (2 * ϱ + 1) = 1 := by
    rw [← ENNReal.inv_pow, ENNReal.mul_inv_cancel h2 h2']
  calc
    _ = (2 : ℝ≥0∞) ^ (2 * ϱ + 1) • (((2 : ℝ≥0∞)⁻¹ ^ (2 * ϱ + 1) •
          ((F.partialGroupMeasure 0 ϱ).inv ∗ₘ (F.floorMeasure ϱ).inv)) ∗ₘ
            μ.map (splitInclusion ϱ 1)) := by
      rw [Measure.mconv_smul_left, smul_smul, h_cancel, one_smul, F.inv_groupMeasure_eq, h_inv]
    _ ≤ _ := smul_le_smul_left _ (mconv_splitInclusion_le e h_fiber μ)
    _ = _ := by
      rw [smul_smul, ENNReal.mul_inv (.inl h2) (.inl h2'), ← mul_assoc,
        ENNReal.mul_inv_cancel h2 h2', one_mul]

end TauCeti.PlaceData
