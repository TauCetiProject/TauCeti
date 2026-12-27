/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Basic
import TauCeti.MeasureTheory.Measure.Matrix.Basic
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Congruence

/-!
# Gram matrices and congruence-invariant measures

Let `𝕜` be `ℝ` or `ℂ` and let `d = finrank ℝ 𝕜`. The invertible `m × m` matrices act on the cone of
positive definite `m × m` matrices by the congruences `A ↦ C * A * Cᴴ`, and
`TauCeti.SelfAdjointMatrix.invMeasure 𝕜 m`, written `d_* A` below, is a measure on the cone that is
invariant under this action. This file proves that it is the only one, up to a constant factor.

As an application we compute the image of Lebesgue measure on the `m × n` matrices, `m ≤ n`, under
the Gram map `X ↦ X * Xᴴ` (`Matrix.rowGram`): the image of `(det (X * Xᴴ)) ^ (-(d n) / 2) dX` is
invariant under congruences, so the image of `dX` is a multiple of `(det A) ^ (d n / 2) d_* A`, and
the image of `exp (-θ tr (X * Xᴴ)) dX` is a multiple of the unnormalized matrix Gamma law
`(det A) ^ (d n / 2) * exp (-θ tr A) d_* A`. The constants are proved to be finite and are not
computed.

## Main definition

* `TauCeti.SelfAdjointMatrix.detExpMeasure`: the measure `(det A) ^ a * exp (-θ tr A) d_* A` on the
  cone.

## Main results

* `TauCeti.SelfAdjointMatrix.exists_eq_smul_invMeasure`: a congruence-invariant s-finite measure on
  the cone is a multiple of `invMeasure 𝕜 m`.
* `TauCeti.SelfAdjointMatrix.ae_posDef_rowGram`: for `m ≤ n` almost every `m × n` matrix has a
  positive definite Gram matrix.
* `TauCeti.SelfAdjointMatrix.exists_lintegral_comp_rowGram_eq`: the image of Lebesgue measure under
  the Gram map.
* `TauCeti.SelfAdjointMatrix.exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure`: the image of
  `exp (-θ tr (X * Xᴴ)) dX` under the Gram map.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Sections 2.1 and 3.2.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer (2022), Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal ComplexOrder Matrix MatrixOrder TauCeti.SelfAdjointMatrix

/-! ### The Gram map -/

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Left multiplication by `C` acts on the Gram matrix by the congruence `A ↦ C * A * Cᴴ`. -/
theorem rowGram_mul (C : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜) :
    rowGram (C * X) = selfAdjointConjugate ℝ C (rowGram X) :=
  Subtype.ext <| by
    simp only [coe_rowGram, Matrix.coe_selfAdjointConjugate_apply, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]

/-- The Gram matrix of a matrix whose rank is its number of rows is positive definite. -/
theorem posDef_rowGram {X : Matrix (Fin m) (Fin n) 𝕜} (hX : X.rank = m) :
    (rowGram X : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
  rw [coe_rowGram]
  exact Matrix.PosDef.mul_conjTranspose_self X
    ((Matrix.rank_eq_card_iff_vecMul_injective X).1 (by rw [hX, Fintype.card_fin]))

/-- The determinant of the Gram matrix of a square matrix `X` is `‖det X‖ ^ 2`. -/
theorem re_det_coe_rowGram (X : Matrix (Fin m) (Fin m) 𝕜) :
    RCLike.re (rowGram X : Matrix (Fin m) (Fin m) 𝕜).det = ‖X.det‖ ^ 2 := by
  rw [coe_rowGram, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- A positive definite matrix is the Gram matrix of its square root. -/
theorem rowGram_sqrt {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef) :
    rowGram (CFC.sqrt (A : Matrix (Fin m) (Fin m) 𝕜)) = A :=
  Subtype.ext <| by
    rw [coe_rowGram, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]

end Matrix

namespace TauCeti.SelfAdjointMatrix

open _root_.Matrix (coe_rowGram measurable_rowGram posDef_rowGram re_det_coe_rowGram rowGram
  rowGram_mul rowGram_sqrt)

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-! ### Uniqueness of the congruence-invariant measure -/

section Uniqueness

section Volume

variable [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]

/-- Averaging `f` over the orbit of a positive definite matrix `A` under the general linear group
does not depend on `A`. -/
private theorem lintegral_inv_det_pow_mul_comp_selfAdjointConjugate
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ *
        f (Matrix.selfAdjointConjugate ℝ g A) =
      ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * f (rowGram g) := by
  have h := lintegral_inv_enorm_det_pow_mul_comp_matrix_mul_mul (P := 1) (by simp)
    hA.isUnit_det_sqrt.ne_zero fun g ↦ f (rowGram g)
  simpa only [Matrix.one_mul, rowGram_mul, rowGram_sqrt hA, Fintype.card_fin] using h

/-- Averaging `φ` over the orbit of a positive definite matrix `A` under the inverses of the general
linear group does not depend on `A`. -/
private theorem lintegral_inv_det_pow_mul_comp_selfAdjointConjugate_inv
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (φ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ *
        φ (Matrix.selfAdjointConjugate ℝ g⁻¹ A) =
      ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * φ (rowGram g⁻¹) := by
  have ha := hA.isUnit_det_sqrt
  -- For `a = A ^ (1/2)` substitute `g = a * k`, so that `g⁻¹ * a = k⁻¹`.
  have h := lintegral_inv_enorm_det_pow_mul_comp_matrix_mul_mul
    (Matrix.isUnit_nonsing_inv_det _ ha).ne_zero (Q := 1) (by simp) fun g ↦ φ (rowGram g⁻¹)
  simpa only [Matrix.mul_one, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ha, rowGram_mul,
    rowGram_sqrt hA, Fintype.card_fin] using h

/-- Two integrals against a congruence-invariant measure `μ` on the cone: averaging `f` over the
orbits and integrating `φ`, or the other way round, gives the same result. -/
private theorem lintegral_rowGram_mul_lintegral_eq
    {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} [SFinite μ]
    (hμ : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ∂μ,
      (A : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (hinv : ∀ C : Matrix (Fin m) (Fin m) 𝕜, C.det ≠ 0 →
      μ.map (Matrix.selfAdjointConjugate ℝ C) = μ)
    {f φ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f)
    (hφ : Measurable φ) :
    (∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * f (rowGram g)) *
        ∫⁻ A, φ A ∂μ =
      (∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * φ (rowGram g⁻¹)) *
        ∫⁻ A, f A ∂μ := by
  set w : Matrix (Fin m) (Fin m) 𝕜 → ℝ≥0∞ := fun g ↦ (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹
  have hw : Measurable w :=
    ((Continuous.matrix_det continuous_id).measurable.eNorm.pow_const _).inv
  have hconj : Measurable fun p : Matrix (Fin m) (Fin m) 𝕜 ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      Matrix.selfAdjointConjugate ℝ p.1 p.2 :=
    Matrix.continuous_selfAdjointConjugate_apply.measurable
  have hconj' : Measurable fun p : Matrix (Fin m) (Fin m) 𝕜 ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      Matrix.selfAdjointConjugate ℝ p.1⁻¹ p.2 :=
    hconj.comp ((measurable_matrix_inv.comp measurable_fst).prodMk measurable_snd)
  have hdet : ∀ᵐ g : Matrix (Fin m) (Fin m) 𝕜, g.det ≠ 0 := by
    filter_upwards [Measure.ae_rank_eq_min_matrix (volume : Measure (Matrix (Fin m) (Fin m) 𝕜))
      Measure.AbsolutelyContinuous.rfl] with g hg
    rw [min_self] at hg
    exact (Matrix.rank_eq_card_iff_det_ne_zero g).1 hg
  calc
    _ = ∫⁻ A, (∫⁻ g, w g * f (Matrix.selfAdjointConjugate ℝ g A) * φ A) ∂μ := by
        rw [← lintegral_const_mul _ hφ]
        refine lintegral_congr_ae ?_
        filter_upwards [hμ] with A hA
        rw [← lintegral_inv_det_pow_mul_comp_selfAdjointConjugate hA f]
        exact (lintegral_mul_const _ (hw.mul (hf.comp (hconj.comp measurable_prodMk_right)))).symm
    _ = ∫⁻ g, ∫⁻ A, w g * f (Matrix.selfAdjointConjugate ℝ g A) * φ A ∂μ :=
        lintegral_lintegral_swap (((hw.comp measurable_snd).mul
          (hf.comp (hconj.comp measurable_swap))).mul (hφ.comp measurable_fst)).aemeasurable
    _ = ∫⁻ g, ∫⁻ A, w g * φ (Matrix.selfAdjointConjugate ℝ g⁻¹ A) * f A ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hdet] with g hg
        have hg' : Measurable (Matrix.selfAdjointConjugate ℝ g) := hconj.comp measurable_prodMk_left
        have hF : Measurable fun A ↦ w g * φ (Matrix.selfAdjointConjugate ℝ g⁻¹ A) * f A :=
          (measurable_const.mul (hφ.comp (hconj.comp measurable_prodMk_left))).mul hf
        conv_rhs => rw [← hinv g hg, lintegral_map hF hg']
        have hcancel (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
            Matrix.selfAdjointConjugate ℝ g⁻¹ (Matrix.selfAdjointConjugate ℝ g A) = A := by
          refine Subtype.ext ?_
          simp only [Matrix.coe_selfAdjointConjugate_apply, Matrix.mul_assoc]
          rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hg.isUnit,
            Matrix.nonsing_inv_mul _ hg.isUnit, Matrix.conjTranspose_one, Matrix.mul_one]
        exact lintegral_congr fun A ↦ by rw [hcancel, mul_right_comm]
    _ = ∫⁻ A, (∫⁻ g, w g * φ (Matrix.selfAdjointConjugate ℝ g⁻¹ A) * f A) ∂μ :=
        lintegral_lintegral_swap (((hw.comp measurable_fst).mul (hφ.comp hconj')).mul
          (hf.comp measurable_snd)).aemeasurable
    _ = _ := by
        rw [← lintegral_const_mul _ hf]
        refine lintegral_congr_ae ?_
        filter_upwards [hμ] with A hA
        rw [← lintegral_inv_det_pow_mul_comp_selfAdjointConjugate_inv hA φ]
        exact lintegral_mul_const _ (hw.mul (hφ.comp (hconj'.comp measurable_prodMk_right)))

end Volume

/-- The set of rectangular matrices with `re (tr (X * Xᴴ)) < 1` is a nonempty open set and is
bounded, so its volume is positive and finite. -/
private theorem volume_setOf_re_trace_rowGram_lt_one_mem_Ioo
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure] :
    volume {X : Matrix (Fin m) (Fin n) 𝕜 |
      RCLike.re (rowGram X : Matrix (Fin m) (Fin m) 𝕜).trace < 1} ∈ Ioo (0 : ℝ≥0∞) ∞ := by
  refine ⟨IsOpen.measure_pos _ (isOpen_lt (by fun_prop) continuous_const) ⟨0, by simp⟩, ?_⟩
  refine (measure_mono (t := (Metric.ball (0 : 𝕜) 1).matrix) fun X hX i j ↦ ?_).trans_lt ?_
  · rw [mem_ofPred_eq, coe_rowGram, Matrix.re_trace_mul_conjTranspose_self] at hX
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)]
    refine lt_of_le_of_lt ?_ hX
    exact (Finset.single_le_sum (f := fun j ↦ ‖X i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖X i j‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  · rw [Set.volume_matrix]
    exact ENNReal.pow_lt_top measure_ball_lt_top

/-- Almost every matrix with at least as many columns as rows has a positive definite Gram matrix
of its rows. -/
theorem ae_posDef_rowGram [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
    (hmn : m ≤ n) :
    ∀ᵐ X : Matrix (Fin m) (Fin n) 𝕜, (rowGram X : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
  filter_upwards [Measure.ae_rank_eq_min_matrix (volume : Measure (Matrix (Fin m) (Fin n) 𝕜))
    Measure.AbsolutelyContinuous.rfl] with X hX
  exact posDef_rowGram (by rw [hX, Fintype.card_fin, Fintype.card_fin, min_eq_left hmn])

/-- The real power `(‖z‖ ^ 2) ^ (k / 2)` is `‖z‖ ^ k`. -/
private theorem ofReal_norm_sq_rpow_div_two (z : 𝕜) (k : ℕ) :
    ENNReal.ofReal ((‖z‖ ^ 2) ^ ((k : ℝ) / 2)) = ‖z‖ₑ ^ k := by
  rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.rpow_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- There is a test function on the self-adjoint matrices whose integral over the general linear
group, along the orbit of the identity matrix, is positive and finite. -/
private theorem exists_measurable_lintegral_rowGram_mem_Ioo
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure] :
    ∃ f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞, Measurable f ∧
      ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * f (rowGram g) ∈
        Ioo 0 ∞ := by
  have hU : IsOpen {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  -- The test function is chosen so that its integral is the volume of a bounded open set.
  refine ⟨{A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace < 1}.indicator fun A ↦
      ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^
        (((finrank ℝ 𝕜 * m : ℕ) : ℝ) / 2)),
    ((RCLike.continuous_re.comp continuous_subtypeVal.matrix_det).measurable.pow_const
      _).ennreal_ofReal.indicator hU.measurableSet, ?_⟩
  refine (congrArg (· ∈ Ioo 0 ∞) ?_).mpr
    (volume_setOf_re_trace_rowGram_lt_one_mem_Ioo (𝕜 := 𝕜) (m := m) (n := m))
  rw [← lintegral_indicator_one (isOpen_lt (by fun_prop) continuous_const).measurableSet]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_posDef_rowGram le_rfl] with g hg
  have hdet : g.det ≠ 0 := fun h ↦ by
    simpa [h, re_det_coe_rowGram] using (RCLike.pos_iff.1 hg.det_pos).1
  by_cases hgU : RCLike.re (rowGram g : Matrix (Fin m) (Fin m) 𝕜).trace < 1
  · rw [indicator_of_mem (by exact hgU), indicator_of_mem (by exact hgU), re_det_coe_rowGram,
      ofReal_norm_sq_rpow_div_two, Pi.one_apply]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ (eNorm_ne_zero.2 hdet))
      (ENNReal.pow_ne_top eNorm_ne_top)
  · rw [indicator_of_notMem (by exact hgU), indicator_of_notMem (by exact hgU), mul_zero]

/-- Left multiplication by `C` multiplies the power `(det (X * Xᴴ)) ^ (k / 2)` by `‖det C‖ ^ k`. -/
private theorem ofReal_re_det_rowGram_mul_rpow (C : Matrix (Fin m) (Fin m) 𝕜)
    (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ENNReal.ofReal (RCLike.re (rowGram (C * X) : Matrix (Fin m) (Fin m) 𝕜).det ^ ((k : ℝ) / 2)) =
      ‖C.det‖ₑ ^ k *
        ENNReal.ofReal (RCLike.re (rowGram X : Matrix (Fin m) (Fin m) 𝕜).det ^ ((k : ℝ) / 2)) := by
  have hX : 0 ≤ RCLike.re (rowGram X : Matrix (Fin m) (Fin m) 𝕜).det := by
    rw [coe_rowGram]
    exact (Matrix.posSemidef_self_mul_conjTranspose X).re_det_nonneg
  rw [rowGram_mul, Matrix.re_det_coe_selfAdjointConjugate_apply, Real.mul_rpow (sq_nonneg _) hX,
    ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_rpow_div_two]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **Uniqueness of the congruence-invariant measure.** Every s-finite measure on the self-adjoint
`m × m` matrices which is carried by the cone of positive definite matrices and is invariant under
the congruences `A ↦ C * A * Cᴴ` by invertible `C` is a multiple of `invMeasure 𝕜 m`. -/
theorem exists_eq_smul_invMeasure
    {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} [SFinite μ]
    (hμ : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ∂μ,
      (A : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (hinv : ∀ C : Matrix (Fin m) (Fin m) 𝕜, C.det ≠ 0 →
      μ.map (Matrix.selfAdjointConjugate ℝ C) = μ) :
    ∃ c : ℝ≥0∞, μ = c • invMeasure 𝕜 m := by
  let : MeasureSpace 𝕜 := ⟨Measure.addHaar⟩
  have : (volume : Measure 𝕜).IsAddHaarMeasure := inferInstanceAs Measure.addHaar.IsAddHaarMeasure
  obtain ⟨f₀, hf₀, ha⟩ := exists_measurable_lintegral_rowGram_mem_Ioo (𝕜 := 𝕜) (m := m)
  set a := ∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ * f₀ (rowGram g)
  obtain ⟨S, hS, -, hS0, hStop⟩ := Measure.exists_subset_measure_lt_top (μ := invMeasure 𝕜 m)
    MeasurableSet.univ (pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne _)))
  have key {ρ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} [SFinite ρ]
      (hρ : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ∂ρ,
        (A : Matrix (Fin m) (Fin m) 𝕜).PosDef)
      (hρinv : ∀ C : Matrix (Fin m) (Fin m) 𝕜, C.det ≠ 0 →
        ρ.map (Matrix.selfAdjointConjugate ℝ C) = ρ)
      {T : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} (hT : MeasurableSet T) :
      a * ρ T = (∫⁻ g : Matrix (Fin m) (Fin m) 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * m))⁻¹ *
        T.indicator 1 (rowGram g⁻¹)) * ∫⁻ A, f₀ A ∂ρ := by
    simpa only [lintegral_indicator_one hT] using
      lintegral_rowGram_mul_lintegral_eq hρ hρinv hf₀ (measurable_one.indicator hT)
  have hν {T : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} (hT : MeasurableSet T) :=
    key ae_posDef_invMeasure (fun _ hC ↦ map_selfAdjointConjugate_invMeasure hC) hT
  set b := ∫⁻ A, f₀ A ∂invMeasure 𝕜 m
  have hS' := hν hS
  have hpos : a * invMeasure 𝕜 m S ≠ 0 := mul_ne_zero ha.1.ne' hS0.ne'
  have htop : a * invMeasure 𝕜 m S ≠ ∞ := ENNReal.mul_ne_top ha.2.ne hStop.ne
  have hb0 : b ≠ 0 := fun h ↦ hpos (by rw [hS', h, mul_zero])
  have hbtop : b ≠ ∞ := fun h ↦ htop <| by
    rw [hS', h, ENNReal.mul_top fun h' ↦ hpos (by rw [hS', h', zero_mul])]
  refine ⟨(∫⁻ A, f₀ A ∂μ) / b, Measure.ext fun T hT ↦ ?_⟩
  rw [← ENNReal.mul_right_inj ha.1.ne' ha.2.ne, key hμ hinv hT, smul_apply, smul_eq_mul,
    mul_left_comm, hν hT, mul_left_comm, ENNReal.div_mul_cancel hb0 hbtop]

end Uniqueness

/-! ### The image of Lebesgue measure under the Gram map -/

section DetExpMeasure

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

variable (𝕜 m) in
/-- The measure `(det A) ^ a * exp (-θ tr A) d_* A` on the cone of positive definite matrices, where
`d_* A` is the invariant measure `invMeasure 𝕜 m`. For `θ > 0` and `a` large enough it is an
unnormalized matrix Gamma law; the Gram matrix `X * Xᴴ` of a Gaussian matrix with `n` columns has
such a law, with `a = d n / 2`. -/
def detExpMeasure (a θ : ℝ) : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  (invMeasure 𝕜 m).withDensity fun A ↦
    ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ a *
      Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))

/-- The defining formula of `detExpMeasure`. -/
theorem detExpMeasure_def (a θ : ℝ) :
    detExpMeasure 𝕜 m a θ = (invMeasure 𝕜 m).withDensity fun A ↦
      ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ a *
        Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace))) :=
  (rfl)

/-- The measure `detExpMeasure 𝕜 m a θ` is σ-finite. -/
instance sigmaFinite_detExpMeasure (a θ : ℝ) : SigmaFinite (detExpMeasure 𝕜 m a θ) := by
  rw [detExpMeasure_def]
  infer_instance

private theorem measurable_det_rpow_mul_exp_trace (a θ : ℝ) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ a *
        Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)) := by
  have h : Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)) := by fun_prop
  exact ((RCLike.continuous_re.comp continuous_subtypeVal.matrix_det).measurable.pow_const _).mul
    h.measurable

/-- The measure `detExpMeasure 𝕜 m a θ` has the density `(det A) ^ (a - h) * exp (-θ tr A)` with
respect to the coordinate measure on the cone, where `h = dimDivRank 𝕜 m`. -/
theorem detExpMeasure_eq_withDensity_coordVolume (a θ : ℝ) :
    detExpMeasure 𝕜 m a θ =
      ((coordVolume 𝕜 m).restrict {A | (A : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity
        fun A ↦ ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^
          (a - dimDivRank 𝕜 m) *
            Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace))) := by
  have hinv : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m)) :=
    ((RCLike.continuous_re.comp continuous_subtypeVal.matrix_det).measurable.pow_const
      _).ennreal_ofReal
  rw [detExpMeasure_def, invMeasure_def, ← withDensity_mul _ hinv
    (measurable_det_rpow_mul_exp_trace a θ).ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_setOf_posDef] with A hA
  have hA0 : 0 < RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det :=
    (RCLike.pos_iff.1 (Matrix.PosDef.det_pos hA)).1
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0.le _), ← mul_assoc,
    ← Real.rpow_add hA0, neg_add_eq_sub]

end DetExpMeasure

section Pushforward

variable [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]

/-- If the image of Lebesgue measure under the Gram map is `c` times a measure, then `c` is positive
and finite, because a bounded nonempty open set has positive and finite volume. -/
private theorem mem_Ioo_of_forall_lintegral_comp_rowGram_eq {c : ℝ≥0∞}
    {D : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞}
    {ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))}
    (h : ∀ f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞, Measurable f →
      ∫⁻ X : Matrix (Fin m) (Fin n) 𝕜, f (rowGram X) = c * ∫⁻ A, D A * f A ∂ν) :
    c ∈ Ioo (0 : ℝ≥0∞) ∞ := by
  have hU : MeasurableSet {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h' : c * ∫⁻ A, D A * indicator {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace < 1} 1 A ∂ν ∈ Ioo 0 ∞ := by
    rw [← h _ (measurable_one.indicator hU)]
    exact (lintegral_indicator_one (hU.preimage (measurable_rowGram (l := Fin n)))).symm ▸
      volume_setOf_re_trace_rowGram_lt_one_mem_Ioo (𝕜 := 𝕜) (m := m) (n := n)
  refine ⟨pos_iff_ne_zero.2 fun hc0 ↦ h'.1.ne' (by rw [hc0, zero_mul]),
    lt_top_iff_ne_top.2 fun hctop ↦ h'.2.ne ?_⟩
  rw [hctop, ENNReal.top_mul fun h0 ↦ h'.1.ne' (by rw [h0, mul_zero])]

/-- **The image of Lebesgue measure under the Gram map.** For `m ≤ n` the image of Lebesgue measure
on the `m × n` matrices under `X ↦ X * Xᴴ` is a positive multiple of `(det A) ^ (d n / 2) d_* A` on
the cone of positive definite matrices, where `d = finrank ℝ 𝕜` and `d_* A` is the invariant
measure `invMeasure 𝕜 m`. -/
theorem exists_lintegral_comp_rowGram_eq (hmn : m ≤ n) :
    ∃ c ∈ Ioo (0 : ℝ≥0∞) ∞,
      ∀ f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞, Measurable f →
        ∫⁻ X : Matrix (Fin m) (Fin n) 𝕜, f (rowGram X) =
          c * ∫⁻ A, ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^
            (finrank ℝ 𝕜 * (n : ℝ) / 2)) * f A ∂invMeasure 𝕜 m := by
  set k : ℕ := finrank ℝ 𝕜 * n
  have hk : finrank ℝ 𝕜 * (n : ℝ) / 2 = (k : ℝ) / 2 := by rw [Nat.cast_mul]
  set D : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞ := fun A ↦
    ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ ((k : ℝ) / 2))
  have hD : Measurable D :=
    ((RCLike.continuous_re.comp continuous_subtypeVal.matrix_det).measurable.pow_const
      _).ennreal_ofReal
  have hDpos {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
      (hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef) : D A ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (RCLike.pos_iff.1 hA.det_pos).1 _)).ne'
  have hDconj (C : Matrix (Fin m) (Fin m) 𝕜) (X : Matrix (Fin m) (Fin n) 𝕜) :
      D (rowGram (C * X)) = ‖C.det‖ₑ ^ k * D (rowGram X) := ofReal_re_det_rowGram_mul_rpow C X k
  -- The image of `(det (X * Xᴴ)) ^ (-(d n) / 2) dX` is invariant under congruences.
  set κ := ((volume : Measure (Matrix (Fin m) (Fin n) 𝕜)).withDensity
    fun X ↦ (D (rowGram X))⁻¹).map rowGram
  have hκ {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ A, f A ∂κ = ∫⁻ X : Matrix (Fin m) (Fin n) 𝕜, (D (rowGram X))⁻¹ * f (rowGram X) := by
    rw [lintegral_map hf measurable_rowGram, lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop) (by fun_prop)]
    rfl
  have hcone : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ∂κ,
      (A : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
    (ae_map_iff measurable_rowGram.aemeasurable measurableSet_setOf_posDef).2
      ((withDensity_absolutelyContinuous _ _).ae_le (ae_posDef_rowGram hmn))
  have hinv (C : Matrix (Fin m) (Fin m) 𝕜) (hC : C.det ≠ 0) :
      κ.map (Matrix.selfAdjointConjugate ℝ C) = κ := by
    have hCm : Measurable (Matrix.selfAdjointConjugate ℝ C) :=
      (Matrix.selfAdjointConjugate ℝ C).continuous_of_finiteDimensional.measurable
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf hCm, hκ (f := fun A ↦ f (Matrix.selfAdjointConjugate ℝ C A)) (hf.comp hCm),
      hκ hf,
      lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul (Q := 1) hC
      (by simp) fun X ↦ (D (rowGram X))⁻¹ * f (rowGram X), Fintype.card_fin, Matrix.det_one,
      eNorm_one, one_pow, mul_one, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine lintegral_congr fun X ↦ ?_
    have h0 : ‖C.det‖ₑ ^ k ≠ 0 := pow_ne_zero _ (eNorm_ne_zero.2 hC)
    have ht : ‖C.det‖ₑ ^ k ≠ ∞ := ENNReal.pow_ne_top eNorm_ne_top
    rw [Matrix.mul_one, hDconj, ENNReal.mul_inv (.inl h0) (.inl ht), ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 ht, one_mul, rowGram_mul]
  obtain ⟨c, hc⟩ := exists_eq_smul_invMeasure hcone hinv
  have key (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ X : Matrix (Fin m) (Fin n) 𝕜, f (rowGram X) =
        c * ∫⁻ A, D A * f A ∂invMeasure 𝕜 m := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hc,
      hκ (f := fun A ↦ D A * f A) (hD.mul hf)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_posDef_rowGram hmn] with X hX
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hDpos hX) ENNReal.ofReal_ne_top, one_mul]
  exact ⟨c, mem_Ioo_of_forall_lintegral_comp_rowGram_eq key, fun f hf ↦ by
    simpa only [hk] using key f hf⟩

/-- **The Gram matrix of a Gaussian matrix, up to normalization.** For `m ≤ n` the image of the
measure `exp (-θ tr (X * Xᴴ)) dX` on the `m × n` matrices under `X ↦ X * Xᴴ` is a finite multiple of
`(det A) ^ (d n / 2) * exp (-θ tr A) d_* A`, where `d = finrank ℝ 𝕜`. -/
theorem exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure (hmn : m ≤ n) (θ : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ((volume : Measure (Matrix (Fin m) (Fin n) 𝕜)).withDensity fun X ↦
      ENNReal.ofReal (Real.exp (-(θ * RCLike.re (X * Xᴴ).trace)))).map rowGram =
        c • detExpMeasure 𝕜 m (finrank ℝ 𝕜 * (n : ℝ) / 2) θ := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_comp_rowGram_eq (𝕜 := 𝕜) hmn
  have hexp : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      ENNReal.ofReal (Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace))) := by
    simpa only [Real.rpow_zero, one_mul] using
      (measurable_det_rpow_mul_exp_trace (𝕜 := 𝕜) (m := m) 0 θ).ennreal_ofReal
  have hexpX : Measurable fun X : Matrix (Fin m) (Fin n) 𝕜 ↦
      ENNReal.ofReal (Real.exp (-(θ * RCLike.re (X * Xᴴ).trace))) := by
    simpa only [Function.comp_def, coe_rowGram] using hexp.comp measurable_rowGram
  refine ⟨c, hc.2.ne, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hfX : Measurable fun X : Matrix (Fin m) (Fin n) 𝕜 ↦ f (rowGram X) :=
    hf.comp measurable_rowGram
  have key := h _ (hexp.mul hf)
  simp only [Pi.mul_apply, coe_rowGram] at key
  rw [lintegral_map hf measurable_rowGram, lintegral_withDensity_eq_lintegral_mul _ hexpX hfX,
    lintegral_smul_measure, smul_eq_mul]
  simp only [Pi.mul_apply]
  rw [key, detExpMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (measurable_det_rpow_mul_exp_trace _ θ).ennreal_ofReal hf]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_posDef_invMeasure] with A hA
  rw [Pi.mul_apply, ← mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg hA.posSemidef.re_det_nonneg _)]

end Pushforward

end TauCeti.SelfAdjointMatrix
