/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Reindex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Dual.Columns
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Fiber
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar

/-!
# Convolution with Haar measure on the fixer of the Bessel frame

Let `J` be the split form of `diag(1_κ, -1)`, with the basis `e_a`, `x_i`, `z`, `e*_a` (`a < ϱ`,
`i ∈ κ`), and let `𝔼 = (e_0, …, e_{ϱ-1}, z)` be the Bessel frame (`TauCeti.besselFrameMatrix`). The
isometries of `J` that fix the frame are the products `u ι(h)` with `u ∈ U⁰` (`TauCeti.besselU0`)
and `h ∈ U(κ)`, for the embedding `ι` of `U(κ)` (`TauCeti.splitInclusion`). They carry the measure
`du dh`, for `du = μ⁰` (`TauCeti.besselU0Volume`) and `dh` the Haar probability measure of `U(κ)`.

Let `m` be an s-finite measure on `U(J)` whose image under `g ↦ g 𝔼` is below the fiber measure of
the Gram map `Y ↦ Yᴴ J Y` over the Gram matrix of `𝔼` (`TauCeti.IsLeFiberMeasure`). The main result
bounds the convolution of `m` with `du dh` by a multiple of Haar measure:

`m ∗ (du dh) ≤ (2 ^ (ϱ + 1) vol U(k))⁻¹ μ^c`, with `k = |κ|`

and `μ^c` the Cayley measure of `U(J)`. For the compact-dual measure `μ^c / vol U(r)`, with
`r = 2 ϱ + 1 + k` the size of `J`, the constant is `vol U(r) / (2 ^ (ϱ + 1) vol U(k))`.

## Proof

Append to the frame first the dual vectors `e*_a`, which `U⁰` moves, and then the `x_i`, which
`ι(U(κ))` moves; the result is a basis, where a measure below the Gram fiber is at most
`2 ^ (-r) μ^c`.

* The orbit of `(e*_a)` under `2 ^ (-ϱ) du` is below the fiber measure of
  `Y ↦ (𝔼ᴴ J Y, Yᴴ J Y)`: fixing the products with the frame leaves the tuples `e* + e a + x c`, and
  on these `TauCeti.isLeFiberMeasure_besselDualCols` applies.
* The span of the `x_i` is definite, and there the statement for `U(k)` is
  `Matrix.unitaryGroupOf.isLeFiberMeasure_prod_gram_mul_cayleyMeasure`. The Cayley measure of `U(k)`
  is `vol U(k)` times the Haar probability measure.

## Main results

* `TauCeti.mconv_besselU0Volume_mconv_splitInclusion_le`: the bound.

## References

* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36 (1935),
  for the measure on the tuples of vectors with a prescribed Gram matrix.
* The main result and its proof are ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  file `src/Lib/DiscreteSeries/Bessel/FrameFibre.lean`, declarations
  `New.RealPlace.leFiberMeasure_dualCols`, `New.LeGramFiber.mconv_embedH_le` and
  `New.LeGramFiber.mconv_fixerHaar_le`; that project descends from grh-lean
  (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `U⁰` is parametrised
  by a complex and a real matrix and the Haar measures are normalised in their definitions; here
  `U⁰` carries the measure of its free entries and the bound is by the Cayley measure.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory TauCeti.Matrix
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
local notation "𝔼" => (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) ℂ)
local notation "𝔼*" => (besselDualCols 0 0 : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ)
local notation "X₀" => (besselInclusionMatrix : Matrix (BesselIndex ϱ κ) κ ℂ)
local notation "E₁" => Matrix.submatrix (fromCols 𝔼 𝔼*) id finSumFinEquiv.symm
local notation "X₀[" τ "]" => Matrix.submatrix X₀ id (Equiv.symm τ)
local notation "F" => (Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) id
  (Sum.elim Sum.inl fun i : κ ↦ Sum.inr (Sum.inl (Sum.inl i))) :
    Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ κ) ℂ)

/-- The Gram matrix of the Bessel basis is an involution. -/
private theorem splitGram_mul_self : J * J = 1 := by
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

section Dual

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]

/-- The dual vectors `e*_a`, moved by `U⁰`, lie below the joint fiber of their products with the
frame and of their Gram matrix. -/
private theorem isLeFiberMeasure_dual (hJ : (J).IsHermitian) :
    IsLeFiberMeasure volume (volume.prod (hermitianLebesgue ϱ))
      (fun Y : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ ↦ (𝔼ᴴ * J * Y, hJ.gram Y))
      (𝔼ᴴ * J * 𝔼*, hJ.gram 𝔼*)
      ((((2 : ℝ≥0∞) ^ ϱ)⁻¹ • besselU0Volume ϱ κ 1).map
        fun u : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) ↦ mat(u.val) * 𝔼*) := by
  have hE : (J * 𝔼)ᴴ * (J * 𝔼) = 1 := by
    rw [conjTranspose_mul, hJ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc J, splitGram_mul_self,
      Matrix.one_mul]
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last,
        (Fin.castSucc_ne_last _).symm, eq_comm]
  have hF : Fᴴ * F = 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hEF : (J * 𝔼)ᴴ * F = 0 := by
    rw [conjTranspose_mul, hJ.eq]
    ext i (j | j) <;> induction i using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcols (p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ) :
      besselDualCols p.1 p.2 = J * 𝔼 * ((J * 𝔼)ᴴ * 𝔼*) + F * fromRows p.1 p.2 := by
    rw [conjTranspose_mul, hJ.eq]
    ext (a | (i | ⟨⟩) | a) j <;>
      simp [besselDualCols_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Fin.sum_univ_castSucc]
  have hlin := isLeFiberMeasure_conjTranspose_mul hE hF hEF (by simp; lia) ((J * 𝔼)ᴴ * 𝔼*)
  have hmap : (volume : Measure (Matrix (Fin ϱ ⊕ κ) (Fin ϱ) ℂ)).map
      (fun X ↦ J * 𝔼 * ((J * 𝔼)ᴴ * 𝔼*) + F * X) =
        volume.map fun p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ ↦
          besselDualCols p.1 p.2 := by
    rw [← volume_preserving_fromRows.map_eq,
      Measure.map_map (Continuous.measurable (by fun_prop)) volume_preserving_fromRows.measurable]
    simp only [Function.comp_def, hcols, Measure.volume_eq_prod]
  have hgram := isLeFiberMeasure_besselDualCols (ϱ := ϱ) (κ := κ) one_ne_zero (star_one ℂ) 0
  have hzero : hJ.gram 𝔼* = 0 := Subtype.ext <| by
    simp [conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols]
  rw [hmap] at hlin
  have h := hlin.trans (by simpa using hgram) hJ.continuous_gram
  simpa only [conjTranspose_mul, hJ.eq, hzero] using h

end Dual

/-- An enumeration of the Bessel index set in the order `e, z, e*, x`, the `x_i` in the order of an
enumeration `τ` of `κ`. -/
private noncomputable def frameDualEquiv {k : ℕ} (τ : κ ≃ Fin k) :
    Fin (ϱ + 1 + ϱ) ⊕ Fin k ≃ BesselIndex ϱ κ :=
  (finSumFinEquiv.symm.sumCongr τ.symm).trans <|
    .ofBijective (Sum.elim (Sum.elim besselFrame fun a ↦ .inr (.inr a))
      fun i ↦ .inr (.inl (.inl i))) <| (Fintype.bijective_iff_injective_and_card _).2
        ⟨by simp [Function.Injective, Fin.forall_fin_succ'], by simp; lia⟩

/-- The columns `e, z, e*` in the order of `frameDualEquiv`. -/
private theorem submatrix_frameDualEquiv_inl {k : ℕ} (τ : κ ≃ Fin k) :
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix id (frameDualEquiv τ ∘ Sum.inl) =
      E₁ := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases j with j | j <;> rcases i with a | (i | ⟨⟩) | a <;>
    simp [frameDualEquiv, besselDualCols_def, Matrix.one_apply]

/-- The columns `x_i` in the order of `frameDualEquiv`. -/
private theorem submatrix_frameDualEquiv_inr {k : ℕ} (τ : κ ≃ Fin k) :
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix id (frameDualEquiv τ ∘ Sum.inr) =
      X₀[τ] := by
  ext i j
  simp [frameDualEquiv, Matrix.one_apply]

/-- The columns `e, z, e*` and the `x_i` are the columns of a permutation matrix. -/
private theorem submatrix_frameDualEquiv {k : ℕ} (τ : κ ≃ Fin k) :
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix id (frameDualEquiv τ) =
      fromCols E₁ X₀[τ] := by
  rw [← submatrix_frameDualEquiv_inl τ, ← submatrix_frameDualEquiv_inr τ]
  -- Both entries agree by the definition of function composition.
  ext i (j | j) <;> rfl

/-- The columns `e, z, e*` and the `x_i` are orthonormal for the standard form. -/
private theorem conjTranspose_mul_frameDual {k : ℕ} (τ : κ ≃ Fin k) :
    (E₁)ᴴ * E₁ = 1 ∧ (E₁)ᴴ * X₀[τ] = 0 ∧ (X₀[τ])ᴴ * X₀[τ] = 1 := by
  have h : (fromCols E₁ X₀[τ])ᴴ * fromCols E₁ X₀[τ] = 1 := by
    rw [← submatrix_frameDualEquiv τ, conjTranspose_submatrix, conjTranspose_one]
    exact submatrix_one_mul_submatrix_one (frameDualEquiv τ).toEmbedding
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← fromBlocks_one, fromBlocks_inj] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- `ι(h)` fixes the columns `e, z, e*`. -/
private theorem splitInclusion_mul_frameDual (h : unitaryGroup κ ℂ) :
    mat(splitInclusion ϱ 1 h) * E₁ = E₁ := by
  have hd : mat(splitInclusion ϱ 1 h) * 𝔼* = 𝔼* := by
    ext (a | (i | ⟨⟩) | a) j <;>
      simp [besselDualCols_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hc : mat(splitInclusion ϱ 1 h) * fromCols 𝔼 𝔼* = fromCols 𝔼 𝔼* := by
    rw [mul_fromCols, splitInclusion_mul_besselFrameMatrix, hd]
  calc
    -- Selecting columns commutes with left multiplication, by definition.
    _ = (mat(splitInclusion ϱ 1 h) * fromCols 𝔼 𝔼*).submatrix id finSumFinEquiv.symm := rfl
    _ = _ := by rw [hc]

/-- The constant of the bound: the powers of `2` of the dual vectors, of `U(k)` and of a basis. -/
private theorem inv_mul_inv_two_pow_eq (ϱ k : ℕ) :
    (2 ^ (ϱ + 1) * ENNReal.ofReal (unitaryGroupVolume k))⁻¹ *
      (((2 : ℝ≥0∞) ^ ϱ)⁻¹ * ((2 ^ k)⁻¹ * ENNReal.ofReal (unitaryGroupVolume k))) =
        (2 ^ (ϱ + 1 + ϱ + k))⁻¹ := by
  have hV := (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos k)).ne'
  rw [ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr hV)]
  calc
    _ = (2 ^ (ϱ + 1))⁻¹ * (2 ^ ϱ)⁻¹ * (2 ^ k)⁻¹ * ((ENNReal.ofReal (unitaryGroupVolume k))⁻¹ *
        ENNReal.ofReal (unitaryGroupVolume k)) := by ring
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hV ENNReal.ofReal_ne_top, mul_one]
      simp only [ENNReal.inv_pow, ← pow_add]

section Fixer

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The Haar probability measure of `U(κ)`, moving the `x_i`, is the normalised Cayley measure of
`U(k)` in an enumeration `τ` of `κ`. -/
private theorem map_splitInclusion_mul {k : ℕ} (τ : κ ≃ Fin k)
    [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
    [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin k) (Fin k) ℂ))]
    [BorelSpace (unitaryGroupOf (1 : Matrix (Fin k) (Fin k) ℂ))]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    (μ.map (splitInclusion ϱ 1)).map (fun g ↦ mat(g) * X₀[τ]) =
      ((ENNReal.ofReal (unitaryGroupVolume k))⁻¹ •
        cayleyMeasure (1 : Matrix (Fin k) (Fin k) ℂ) (skewHermitianLebesgue k)).map
          fun u ↦ X₀[τ] * (u.val : Matrix (Fin k) (Fin k) ℂ) := by
  let f : unitaryGroup κ ℂ ≃* unitaryGroupOf (1 : Matrix (Fin k) (Fin k) ℂ) :=
    (unitaryReindexContinuousMulEquiv ℂ τ).toMulEquiv.trans
      (unitaryEquivOfEq unitaryGroupOf_one).symm
  have hf : Continuous f := (continuous_unitaryEquivOfEq_symm unitaryGroupOf_one).comp
    (unitaryReindexContinuousMulEquiv ℂ τ).continuous_toFun
  have hf' : Continuous f.symm := (unitaryReindexContinuousMulEquiv ℂ τ).continuous_invFun.comp
    (continuous_unitaryEquivOfEq unitaryGroupOf_one)
  have := f.isHaarMeasure_map μ hf hf'
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hmul (h : unitaryGroup κ ℂ) : mat(splitInclusion ϱ 1 h) * X₀[τ] =
      X₀[τ] * ((f h).val : Matrix (Fin k) (Fin k) ℂ) := by
    have hfh : ((f h).val : Matrix (Fin k) (Fin k) ℂ) =
        (h : Matrix κ κ ℂ).submatrix τ.symm τ.symm := by simp [f]
    rw [hfh, submatrix_mul_equiv, ← splitInclusion_mul_besselInclusionMatrix]
    -- Selecting columns commutes with left multiplication, by definition.
    rfl
  rw [← unitaryGroupOf.eq_inv_smul_cayleyMeasure_one (μ.map f),
    Measure.map_map (unitaryGroupOf.continuous_val.matrix_mul continuous_const).measurable
      (continuous_splitInclusion ϱ 1).measurable,
    Measure.map_map (continuous_const.matrix_mul unitaryGroupOf.continuous_val).measurable
      hf.measurable]
  exact congrArg μ.map (funext hmul)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The `x_i`, moved by `U(κ)`, lie below the joint fiber of their products with `e, z, e*` and of
their Gram matrix. -/
private theorem isLeFiberMeasure_splitInclusion (hJ : (J).IsHermitian) {k : ℕ} (τ : κ ≃ Fin k)
    [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    IsLeFiberMeasure volume (volume.prod (hermitianLebesgue k))
      (fun Y ↦ ((E₁)ᴴ * J * Y, hJ.gram Y)) ((E₁)ᴴ * J * X₀[τ], hJ.gram X₀[τ])
      ((((2 ^ k)⁻¹ * ENNReal.ofReal (unitaryGroupVolume k)) • μ.map (splitInclusion ϱ 1)).map
        fun g ↦ mat(g) * X₀[τ]) := by
  let : MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin k) (Fin k) ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix (Fin k) (Fin k) ℂ)) := ⟨rfl⟩
  obtain ⟨hE, hER, hR⟩ := conjTranspose_mul_frameDual (ϱ := ϱ) τ
  have hJR : J * X₀[τ] = X₀[τ] := by
    ext (a | (i | ⟨⟩) | a) j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [Measure.map_smul _ (continuous_val.matrix_mul continuous_const).measurable.aemeasurable,
    map_splitInclusion_mul τ μ,
    ← Measure.map_smul _ (continuous_const.matrix_mul continuous_val).measurable.aemeasurable,
    smul_smul, mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos k)).ne' ENNReal.ofReal_ne_top, mul_one]
  exact isLeFiberMeasure_prod_gram_mul_cayleyMeasure hJ splitGram_mul_self hE hR hER hJR
    (by simpa using Fintype.card_congr (frameDualEquiv (ϱ := ϱ) τ))

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]

/-- Appending the dual vectors `e*` to the frame. -/
private theorem isLeFiberMeasure_mconv_besselU0Volume (hJ : (J).IsHermitian)
    {m : Measure (unitaryGroupOf J)} [SFinite m]
    (hm : IsLeFiberMeasure volume (hermitianLebesgue (ϱ + 1)) hJ.gram (hJ.gram 𝔼)
      (m.map fun g ↦ mat(g) * 𝔼)) :
    IsLeFiberMeasure volume (hermitianLebesgue (ϱ + 1 + ϱ)) hJ.gram
      (hJ.gram (E₁))
      ((m ∗ₘ (((2 : ℝ≥0∞) ^ ϱ)⁻¹ • (besselU0Volume ϱ κ 1).map Subtype.val)).map
        fun g ↦ mat(g) * E₁) := by
  have hval : Measurable (Subtype.val : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) → _) :=
    continuous_subtypeVal.measurable
  have hmul (A : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ) :
      Measurable fun g : unitaryGroupOf J ↦ mat(g) * A :=
    (continuous_val.matrix_mul continuous_const).measurable
  refine isLeFiberMeasure_gram_mconv hJ (IsUnit.of_mul_eq_one _ splitGram_mul_self)
    (E₂ := 𝔼*) finSumFinEquiv (by ext i (j | j) <;> simp) hm ?_ (Measure.ae_smul_measure ?_ _)
  · rw [← Measure.map_smul _ hval.aemeasurable, Measure.map_map (hmul _) hval]
    exact isLeFiberMeasure_dual hJ
  · refine (ae_map_iff hval.aemeasurable (measurableSet_eq_fun
      (continuous_val.matrix_mul continuous_const).measurable measurable_const)).2
        (.of_forall fun u ↦ ?_)
    rw [besselFrameMatrix_eq_submatrix]
    exact mem_frameFixingSubgroup_iff_mul_frameColumns.1
      (besselU0_le_frameFixingSubgroup _ _ u.property)

/-- **Convolution with Haar measure on the fixer of the Bessel frame.** Let `J` be the split form
of `diag(1_κ, -1)` and `𝔼 = (e_0, …, e_{ϱ-1}, z)` the Bessel frame. Give the fixer `U⁰ ι(U(κ))` of
`𝔼` in `U(J)` the measure `du dh`, for `du = μ⁰` and `dh` the Haar probability measure of `U(κ)`.
If the image of an s-finite measure `m` on `U(J)` under `g ↦ g 𝔼` is below the fiber measure of the
Gram map at `𝔼`, then `m ∗ (du dh)` is at most `(2 ^ (ϱ + 1) vol U(|κ|))⁻¹` times the Cayley measure
of `U(J)`, built from the Lebesgue measure of the skew-Hermitian matrices in any enumeration `e` of
the basis. -/
theorem mconv_besselU0Volume_mconv_splitInclusion_le {r : ℕ} (e : BesselIndex ϱ κ ≃ Fin r)
    (hJ : (J).IsHermitian) {m : Measure (unitaryGroupOf J)} [SFinite m]
    (hm : IsLeFiberMeasure volume (hermitianLebesgue (ϱ + 1)) hJ.gram (hJ.gram 𝔼)
      (m.map fun g ↦ mat(g) * 𝔼))
    [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    m ∗ₘ ((besselU0Volume ϱ κ 1).map Subtype.val ∗ₘ μ.map (splitInclusion ϱ 1)) ≤
      (2 ^ (ϱ + 1) * ENNReal.ofReal (unitaryGroupVolume (Fintype.card κ)))⁻¹ •
        cayleyMeasure J ((skewHermitianLebesgue r).map (reindexSkewAdjoint ℝ e.symm)) := by
  let k := Fintype.card κ
  let τ : κ ≃ Fin k := Fintype.equivFin κ
  let V := ENNReal.ofReal (unitaryGroupVolume k)
  have hV : V ≠ 0 := (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos k)).ne'
  have hfix : ∀ᵐ g ∂μ.map (splitInclusion ϱ 1), mat(g) * E₁ = E₁ :=
    (ae_map_iff (continuous_splitInclusion ϱ 1).measurable.aemeasurable (measurableSet_eq_fun
      (continuous_val.matrix_mul continuous_const).measurable measurable_const)).2
        (.of_forall splitInclusion_mul_frameDual)
  let ε : Fin (ϱ + 1 + ϱ) ⊕ Fin k ≃ Fin r := (frameDualEquiv τ).trans e
  -- Appending the dual vectors and the `x_i` to the frame gives a basis.
  have hle := le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure_submatrix hJ
    splitGram_mul_self e <| isLeFiberMeasure_gram_mconv hJ
      (IsUnit.of_mul_eq_one _ splitGram_mul_self) ε
      (by
        rw [← submatrix_frameDualEquiv τ, submatrix_submatrix]
        exact congrArg _ (funext fun j ↦ e.symm_apply_apply _))
      (isLeFiberMeasure_mconv_besselU0Volume hJ hm) (isLeFiberMeasure_splitInclusion hJ τ μ)
      (Measure.ae_smul_measure hfix _)
  -- Collect the constants.
  let s : ℝ≥0∞ := (2 ^ ϱ)⁻¹ * ((2 ^ k)⁻¹ * V)
  have hs : s ≠ 0 := by simp [s, hV]
  have hs' : s ≠ ∞ := by finiteness
  have hconst : ((2 : ℝ≥0∞) ^ r)⁻¹ = (2 ^ (ϱ + 1) * V)⁻¹ * s := by
    rw [show r = ϱ + 1 + ϱ + k by simpa using (Fintype.card_congr ε).symm,
      ← inv_mul_inv_two_pow_eq]
  rw [hconst, Measure.mconv_smul_right, Measure.mconv_smul_right,
    Measure.mconv_smul_left, Measure.mconv_assoc, smul_smul, mul_comm ((2 ^ k)⁻¹ * V),
    mul_comm _ s, ← smul_smul] at hle
  have h := smul_le_smul_left s⁻¹ hle
  rwa [smul_smul, smul_smul, mul_assoc s⁻¹, ENNReal.inv_mul_cancel hs hs', one_smul, smul_smul,
    ← mul_assoc, ENNReal.inv_mul_cancel hs hs', one_mul] at h

end Fixer

end TauCeti
