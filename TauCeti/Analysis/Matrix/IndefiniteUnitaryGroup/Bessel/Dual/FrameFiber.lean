/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Dual.Columns
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Fiber

/-!
# Measures below the Gram fiber at the frame and at the frame with its dual vectors

Let `G₁` be the unitary group of the split form `J` of `diag(1_κ, -1)`, with basis `e_a`, `x_i`,
`z`, `e*_a` (`a < ϱ`), let `F = (e₀, …, e_{ϱ-1}, z)` be the frame (`TauCeti.besselFrameMatrix`),
and let `U⁰ = TauCeti.besselU0 ϱ (middleGram 1)` be the subgroup of `G₁` that fixes the frame and is
block unitriangular for the levels, with the measure `μ⁰ = TauCeti.besselU0Volume ϱ κ 1`.

The frame is isotropic except for `z`, so its Gram matrix is degenerate and the bounds by Haar
measure of `G₁` are made for a tuple with a definite orthogonal complement. Adding the dual vectors
`e* = (e*₀, …, e*_{ϱ-1})` to the frame gives such a tuple `E`, whose complement is `X₀`, and
convolving with `2^{-ϱ} μ⁰` moves a measure below the Gram fiber at `F` to one below the Gram fiber
at `E`:

* the `ϱ`-tuples `Y` with the same pairing `Fᴴ J Y` with the frame as `e*` are the tuples
  `e* + e a + x c` (`Matrix.besselDualCols a c`), and Lebesgue measure on `(a, c)` is below the
  fiber measure of `Y ↦ Fᴴ J Y` over that value. Indeed the columns `e*_a`, `-z` of `J F` and the
  vectors `e_a`, `x_i` are complementary orthonormal families, so this is
  `Matrix.isLeFiberMeasure_conjTranspose_mul`;
* by `TauCeti.isLeFiberMeasure_besselDualCols`, on these tuples the image of `2^{-ϱ} μ⁰` under
  `u ↦ u e*` is below the fiber measure of the Gram map over `0`. The two fiber bounds combine
  (`TauCeti.IsLeFiberMeasure.trans`) to a bound by the fiber measure of `Y ↦ (Fᴴ J Y, Yᴴ J Y)`;
* `U⁰` fixes the frame, so `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_mconv` appends the
  columns `e*` to `F`.

## Main results

* `TauCeti.isLeFiberMeasure_besselFrame_besselDualCols`: Lebesgue measure on the tuples
  `e* + e a + x c` is below the fiber measure of the pairing with the frame.
* `TauCeti.isLeFiberMeasure_besselFrame_gram_besselU0Volume`: the law of `u e*` under `2^{-ϱ} μ⁰`
  is below the fiber measure of `Y ↦ (Fᴴ J Y, Yᴴ J Y)`.
* `TauCeti.isLeFiberMeasure_gram_mconv_besselU0Volume`: if an s-finite measure `m` on `G₁` is below
  the Gram fiber at `F`, then `m ∗ 2^{-ϱ} μ⁰` is below the Gram fiber at the frame together with
  its dual vectors.

## Provenance

Adapted from [ShortProof], file `grh/src/Lib/DiscreteSeries/Bessel/FrameFibre.lean`: the first
step of `New.LeGramFibre.mconv_fixerHaar_le`, which turns the frame into the tuple of the frame and
its dual vectors before the bound for a tuple with a definite complement
(`New.LeGramFibre.mconv_embedH_le`) applies; that bound is not proved here for `G₁`. Here the
pairing with the frame is split off by `Matrix.isLeFiberMeasure_conjTranspose_mul`, and the Gram
fiber on the dual tuples is `TauCeti.isLeFiberMeasure_besselDualCols`.

## References

* [ShortProof]: grh-lean (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36 (1935)
  (the measure on the tuples of vectors with a prescribed Gram matrix).
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J₁" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "hJ₁" =>
  isHermitian_hyperbolicGram (κ := Fin ϱ) (isHermitian_middleGram (κ := κ) (star_one ℂ))

/-- **Lebesgue measure on the dual tuples is below the fiber measure of the pairing with the
frame.** For the split form `J` of `diag(1_κ, -1)`, the `ϱ`-tuples `Y` with the same pairing
`Fᴴ J Y` with the frame `F = (e₀, …, e_{ϱ-1}, z)` as `e*` are the tuples `e* + e a + x c`
(`Matrix.besselDualCols a c`). Lebesgue measure on `(a, c)`, carried to these tuples, is below the
fiber measure of `Y ↦ Fᴴ J Y` over this value, for Lebesgue measure on the tuples `Y` and on the
pairings. -/
theorem isLeFiberMeasure_besselFrame_besselDualCols :
    IsLeFiberMeasure volume volume
      (fun Y : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ ↦ besselFrameMatrixᴴ * J₁ * Y)
      (besselFrameMatrixᴴ * J₁ * besselDualCols 0 0)
      (volume.map fun p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ ↦
        besselDualCols p.1 p.2) := by
  -- The columns of `D = J F` are the vectors `e*_a` and `-z`, those of `R` are `e_a` and `x_i`.
  let ι : Fin ϱ ⊕ κ ↪ BesselIndex ϱ κ :=
    ⟨Sum.map id (Sum.inl ∘ Sum.inl), Function.injective_id.sumMap
      (Sum.inl_injective.comp Sum.inl_injective)⟩
  let D : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) ℂ := J₁ * besselFrameMatrix
  let R : Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ κ) ℂ := (1 : Matrix _ _ ℂ).submatrix id ι
  have hDF : Dᴴ = besselFrameMatrixᴴ * J₁ := by rw [conjTranspose_mul, (hJ₁).eq]
  have hJD : J₁ * D = besselFrameMatrix := by
    rw [← Matrix.mul_assoc, splitGram_middleGram_one_mul_self, Matrix.one_mul]
  have hD : Dᴴ * D = 1 := by
    rw [hDF, Matrix.mul_assoc, hJD, besselFrameMatrix_conjTranspose_mul]
    ext i j
    simp [Matrix.one_apply, besselFrame_injective.eq_iff]
  have hR : Rᴴ * R = 1 := by
    simpa [R] using submatrix_one_mul_submatrix_one (α := ℂ) ι
  have hDR : Dᴴ * R = 0 := by
    rw [hDF, Matrix.mul_assoc, besselFrameMatrix_conjTranspose_mul]
    ext k (a | i) <;> induction k using Fin.lastCases <;>
      simp [R, ι, splitGram_mul_apply_middle, splitGram_mul_apply_inl, Matrix.one_apply]
  have h := isLeFiberMeasure_conjTranspose_mul hD hR hDR
    (by simp [Fintype.card_sum]; ring) (besselFrameMatrixᴴ * J₁ * besselDualCols 0 0)
  rw [← (volume_preserving_fromRows (s := Fin ϱ) (A := ℂ) (r₁ := Fin ϱ) (r₂ := κ)).map_eq,
    Measure.map_map (by fun_prop) volume_preserving_fromRows.measurable, hDF] at h
  convert h using 2
  funext p
  rw [Function.comp_apply, Matrix.mul_assoc besselFrameMatrixᴴ,
    besselFrameMatrix_conjTranspose_mul, Matrix.mul_assoc J₁]
  ext (a | (i | u) | a) j <;>
    simp [R, ι, besselDualCols_def, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Fintype.sum_sum_type, Matrix.one_apply]

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]

/-- **The dual vectors moved by `μ⁰` are below the fiber of the pairing with the frame and of the
Gram map.** For the split form `J` of `diag(1_κ, -1)`, the image of `2^{-ϱ} μ⁰` under `u ↦ u e*`
is below the fiber measure of `Y ↦ (Fᴴ J Y, Yᴴ J Y)` over its value at `e*`, for Lebesgue measure
on the `ϱ`-tuples `Y`, on the pairings with the frame `F = (e₀, …, e_{ϱ-1}, z)` and on the
Hermitian matrices. -/
theorem isLeFiberMeasure_besselFrame_gram_besselU0Volume :
    IsLeFiberMeasure volume (volume.prod (hermitianLebesgue ϱ))
      (fun Y : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ ↦
        (besselFrameMatrixᴴ * J₁ * Y, IsHermitian.gram hJ₁ Y))
      (besselFrameMatrixᴴ * J₁ * besselDualCols 0 0, IsHermitian.gram hJ₁ (besselDualCols 0 0))
      ((((2 : ℝ≥0∞) ^ ϱ)⁻¹ • besselU0Volume ϱ κ 1).map
        fun u : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) ↦
        ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          besselDualCols 0 0) := by
  have h0 : IsHermitian.gram hJ₁
      (besselDualCols (0 : Matrix (Fin ϱ) (Fin ϱ) ℂ) (0 : Matrix κ (Fin ϱ) ℂ)) = 0 := by
    apply Subtype.ext
    rw [IsHermitian.coe_gram, conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols]
    simp
  have h := isLeFiberMeasure_besselDualCols (ϱ := ϱ) (κ := κ) one_ne_zero (star_one ℂ) 0
  simp only [ZeroMemClass.coe_zero, smul_zero] at h
  rw [h0]
  exact isLeFiberMeasure_besselFrame_besselDualCols.trans h (IsHermitian.continuous_gram _)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

/-- **From the frame to the frame with its dual vectors.** Let the columns of `E` be those of the
frame `F = (e₀, …, e_{ϱ-1}, z)` and the dual vectors `e*₀, …, e*_{ϱ-1}`, in the order given by
`e`. If an s-finite measure `m` on the unitary group `G₁` of the split form of `diag(1_κ, -1)` is
below the Gram fiber at `F`, then `m ∗ 2^{-ϱ} μ⁰` is below the Gram fiber at `E`, where
`μ⁰ = TauCeti.besselU0Volume ϱ κ 1` is carried to `G₁` by the inclusion of `U⁰`. -/
theorem isLeFiberMeasure_gram_mconv_besselU0Volume {c : ℕ}
    {E : Matrix (BesselIndex ϱ κ) (Fin c) ℂ} (e : Fin (ϱ + 1) ⊕ Fin ϱ ≃ Fin c)
    (hE : E.submatrix id e = fromCols besselFrameMatrix (besselDualCols 0 0))
    {m : Measure (unitaryGroupOf J₁)} [SFinite m]
    (hm : IsLeFiberMeasure volume (hermitianLebesgue (ϱ + 1)) (IsHermitian.gram hJ₁)
      (IsHermitian.gram hJ₁ besselFrameMatrix)
      (m.map fun g ↦ (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * besselFrameMatrix)) :
    IsLeFiberMeasure volume (hermitianLebesgue c) (IsHermitian.gram hJ₁) (IsHermitian.gram hJ₁ E)
      ((m ∗ₘ (((2 : ℝ≥0∞) ^ ϱ)⁻¹ • (besselU0Volume ϱ κ 1).map Subtype.val)).map
        fun g ↦ (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * E) := by
  have hval : Measurable (Subtype.val : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) → _) :=
    continuous_subtypeVal.measurable
  have hmul {p : Type} (X : Matrix (BesselIndex ϱ κ) p ℂ) :
      Continuous fun g : unitaryGroupOf J₁ ↦
        (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * X :=
    unitaryGroupOf.continuous_val.matrix_mul continuous_const
  refine unitaryGroupOf.isLeFiberMeasure_gram_mconv hJ₁
    (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)) e hE hm ?_ ?_
  · have hf := (hmul (besselDualCols (0 : Matrix (Fin ϱ) (Fin ϱ) ℂ)
      (0 : Matrix κ (Fin ϱ) ℂ))).measurable
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_map hf hval,
      ← Measure.map_smul _ (hf.comp hval).aemeasurable]
    exact isLeFiberMeasure_besselFrame_gram_besselU0Volume
  · refine Measure.ae_smul_measure ((ae_map_iff hval.aemeasurable
      (isClosed_eq (hmul besselFrameMatrix) continuous_const).measurableSet).2
        (.of_forall fun u ↦ ?_)) _
    rw [besselFrameMatrix_eq_submatrix]
    exact mem_frameFixingSubgroup_iff_mul_frameColumns.1 ((mem_besselU0 _ _).1 u.property).2

end TauCeti
