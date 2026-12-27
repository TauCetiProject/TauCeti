/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Change of variables for complex matrix actions on Lebesgue measure

Derives lower Lebesgue integral change-of-variables formulas for invertible complex matrices acting
on `κ → ℂ` by `mulVec` and on `ι → κ → ℂ` by two-sided and by affine left matrix multiplication from
`MeasureTheory.lintegral_comp_linearMap`. No measurability assumption on the integrand is needed.

## Main results

* `MeasureTheory.lintegral_comp_mulVec`: for an invertible complex matrix `u`,
  `∫⁻ y : κ → ℂ, g (u *ᵥ y) = ENNReal.ofReal (‖u.det‖⁻¹ ^ 2) * ∫⁻ y : κ → ℂ, g y`.
* `MeasureTheory.lintegral_eq_enorm_pow_mul_lintegral_comp_smul`: for nonzero `a : ℂ`,
  `∫⁻ u : κ → ℂ, g u = ‖a‖ₑ ^ (2 |κ|) * ∫⁻ u, g (a • u)`.
* `MeasureTheory.lintegral_comp_matrix_mul_add`: for an invertible complex matrix `S` and offset
  `c : Matrix ι κ ℂ`,
  `∫⁻ A : ι → κ → ℂ, g (of.symm (S * of A + c)) =`
  `ENNReal.ofReal (‖S.det‖⁻¹ ^ (2 * Fintype.card κ)) * ∫⁻ A : ι → κ → ℂ, g A`.
* `MeasureTheory.lintegral_comp_matrix_mul_mul`: for invertible complex matrices `P` and `Q`,
  the substitution `A ↦ P * A * Q` has the real Jacobian
  `‖P.det‖ ^ (2 * Fintype.card κ) * ‖Q.det‖ ^ (2 * Fintype.card ι)`.
* `MeasureTheory.lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul`:
  the same substitution `Y ↦ P * Y * Q` on `Matrix ι κ ℂ` with its product Lebesgue measure, in
  the form `∫⁻ Y, g Y = ‖P.det‖ₑ ^ (2 |κ|) * ‖Q.det‖ₑ ^ (2 |ι|) * ∫⁻ Y, g (P * Y * Q)`.
* `MeasureTheory.isAddHaarMeasure_volume_matrix_complex`: the product Lebesgue measure on
  `Matrix ι κ ℂ` is an additive Haar measure.
* `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul_matrix`: the change of variables
  formula on `Matrix ι κ ℂ` for its product Lebesgue measure, with derivatives taken for the
  Frobenius norm.
* `MeasureTheory.measurePreserving_mul_left_of_norm_det_eq_one`: left multiplication by a complex
  matrix whose determinant has norm `1`, for instance a unitary matrix or an element of the
  unitary group `Matrix.unitaryGroupOf A` of an invertible form, preserves Lebesgue measure on
  `Matrix ι κ ℂ`.

* `MeasureTheory.measurePreserving_mul_add_mul`: assembling two blocks of coordinates in
  complementary orthonormal frames preserves volume.

## Provenance

The orthonormal block formula follows `New.measurePreserving_mul_add_mul` in [ShortProof],
grh-lean (https://github.com/lsernau/grh-lean, commit 72fead1),
`grh/src/Lib/DiscreteSeries/Haar/GramFibre.lean`. Here we use the determinant of a unitary matrix.

The two-sided multiplication formula is adapted from `New.lintegral_eq_det_mul_comp_mul_mul` in
`src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
integrand is assumed measurable; here it is arbitrary, and the determinant comes from the
Kronecker product on arrays of entries.
-/

public section

open Fintype Matrix
open scoped ENNReal

namespace MeasureTheory

/-- The product Lebesgue measure on `ι → κ → ℂ` is an additive Haar measure. Typeclass search
does not chain `Measure.pi.isAddHaarMeasure` across the nested `Pi` type on its own. -/
instance isAddHaarMeasure_volume_pi_pi_complex {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (volume : Measure (ι → κ → ℂ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _

/-- The product Lebesgue measure on complex matrices is an additive Haar measure. -/
instance isAddHaarMeasure_volume_matrix_complex {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (volume : Measure (Matrix ι κ ℂ)).IsAddHaarMeasure := by
  let e : (ι → κ → ℂ) ≃L[ℝ] Matrix ι κ ℂ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  rw [← (Matrix.volume_preserving_ofMeasurableEquiv ι κ ℂ).map_eq]
  exact e.isAddHaarMeasure_map _

open scoped Matrix.Norms.Frobenius in
/-- **The change of variables formula on complex matrices**, for the product Lebesgue measure and
derivatives for the Frobenius norm, whose topology is the topology of entries. -/
theorem lintegral_image_eq_lintegral_abs_det_fderiv_mul_matrix {ι κ : Type*} [Fintype ι]
    [Fintype κ] {s : Set (Matrix ι κ ℂ)} {f : Matrix ι κ ℂ → Matrix ι κ ℂ}
    {f' : Matrix ι κ ℂ → Matrix ι κ ℂ →L[ℝ] Matrix ι κ ℂ} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : Set.InjOn f s)
    (g : Matrix ι κ ℂ → ENNReal) :
    ∫⁻ x in f '' s, g x = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) := by
  -- Restate the Borel and Haar instances, which hold for the topology of entries, for the
  -- Frobenius topology, which agrees with it but not syntactically.
  have : @BorelSpace (Matrix ι κ ℂ)
      NormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace _ := by
    exact (inferInstance : BorelSpace (Matrix ι κ ℂ))
  have : @Measure.IsAddHaarMeasure (Matrix ι κ ℂ) _
      NormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace _ volume := by
    exact isAddHaarMeasure_volume_matrix_complex
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hf g

/-- Change of variables on `κ → ℂ` for an invertible complex matrix `u`. -/
theorem lintegral_comp_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : Matrix κ κ ℂ} (hu : u.det ≠ 0) (g : (κ → ℂ) → ENNReal) :
    ∫⁻ y : κ → ℂ, g (u *ᵥ y) = ENNReal.ofReal (‖u.det‖⁻¹ ^ 2) * ∫⁻ y : κ → ℂ, g y := by
  let f : (κ → ℂ) →ₗ[ℝ] (κ → ℂ) := u.toLin'.restrictScalars ℝ
  have hf (y : κ → ℂ) : f y = u *ᵥ y := Matrix.mulVecLin_apply u y
  have h_det : LinearMap.det f = ‖u.det‖ ^ 2 := by
    simp [f, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, ← Complex.sq_norm]
  have h_pos : 0 < ‖u.det‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  rw [lintegral_congr fun y ↦ by rw [← hf],
    lintegral_comp_linearMap (volume : Measure (κ → ℂ)) (h_det.trans_ne h_pos.ne') g,
    h_det, abs_of_pos (inv_pos.2 h_pos), inv_pow]

/-- Scaling every coordinate of `κ → ℂ` by a nonzero complex number contributes its real Jacobian
`‖a‖ₑ ^ (2 |κ|)` to the lower Lebesgue integral. -/
theorem lintegral_eq_enorm_pow_mul_lintegral_comp_smul {κ : Type*} [Fintype κ] {a : ℂ}
    (ha : a ≠ 0) (g : (κ → ℂ) → ℝ≥0∞) :
    ∫⁻ u, g u = ‖a‖ₑ ^ (2 * Fintype.card κ) * ∫⁻ u : κ → ℂ, g (a • u) := by
  classical
  -- Apply the matrix change of variables to the inverse dilation.
  let D : Matrix κ κ ℂ := diagonal fun _ ↦ a⁻¹
  have hD : D.det ≠ 0 := by simp [D, ha]
  have hdet : D.det⁻¹ = a ^ Fintype.card κ := by simp [D]
  have hvec (u : κ → ℂ) : D *ᵥ u = a⁻¹ • u := by
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  have hJac : ENNReal.ofReal (‖D.det‖⁻¹ ^ 2) = ‖a‖ₑ ^ (2 * Fintype.card κ) := by
    rw [← norm_inv, ← norm_pow, ofReal_norm, hdet]
    simp [pow_mul, pow_right_comm]
  simpa only [hvec, smul_inv_smul₀ ha, hJac] using
    lintegral_comp_mulVec hD (fun u ↦ g (a • u))

/-- **Change of variables for two-sided multiplication** on `ι → κ → ℂ`: for invertible complex
matrices `P` and `Q`, the substitution `A ↦ P * A * Q` has the real Jacobian
`|det P| ^ (2 |κ|) * |det Q| ^ (2 |ι|)`. -/
theorem lintegral_comp_matrix_mul_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (hP : P.det ≠ 0)
    (hQ : Q.det ≠ 0) (g : (ι → κ → ℂ) → ENNReal) :
    ∫⁻ A : ι → κ → ℂ, g (of.symm (P * of A * Q)) =
      ENNReal.ofReal ((‖P.det‖ ^ (2 * card κ) * ‖Q.det‖ ^ (2 * card ι))⁻¹) *
        ∫⁻ A : ι → κ → ℂ, g A := by
  let e : (ι × κ → ℂ) ≃ₗ[ℂ] (ι → κ → ℂ) := LinearEquiv.curry ℂ ℂ ι κ
  let f : (ι → κ → ℂ) →ₗ[ℂ] (ι → κ → ℂ) :=
    e.toLinearMap ∘ₗ (Matrix.kroneckerMap (· * ·) P Qᵀ).toLin' ∘ₗ e.symm.toLinearMap
  have hf (A : ι → κ → ℂ) : f A = of.symm (P * of A * Q) := by
    ext a b
    simp only [f, e, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.coe_curry_symm, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      LinearEquiv.coe_curry,
      Function.curry_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Function.uncurry_apply_pair, Matrix.symm_of,
      Matrix.coe_rowEquiv, Matrix.row_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_det : LinearMap.det (f.restrictScalars ℝ) =
      ‖P.det‖ ^ (2 * card κ) * ‖Q.det‖ ^ (2 * card ι) := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_conj, Matrix.toLin'_apply',
        Matrix.det_mulVecLin, det_kronecker,
      det_transpose, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
      norm_pow]
    ring
  have h_pos : 0 < ‖P.det‖ ^ (2 * card κ) * ‖Q.det‖ ^ (2 * card ι) := by
    have := norm_pos_iff.2 hP
    have := norm_pos_iff.2 hQ
    positivity
  rw [lintegral_congr fun A ↦ by rw [← hf]]
  refine (lintegral_comp_linearMap (volume : Measure (ι → κ → ℂ))
    (h_det.trans_ne h_pos.ne') g).trans ?_
  rw [h_det, abs_of_pos (inv_pos.2 h_pos)]

/-- Change of variables on `ι → κ → ℂ` for the affine matrix substitution `A ↦ S * A + c` with
invertible `S : Matrix ι ι ℂ`. -/
theorem lintegral_comp_matrix_mul_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {S : Matrix ι ι ℂ} (hS : S.det ≠ 0) (c : Matrix ι κ ℂ) (g : (ι → κ → ℂ) → ENNReal) :
    ∫⁻ A : ι → κ → ℂ, g (of.symm (S * of A + c)) =
      ENNReal.ofReal (‖S.det‖⁻¹ ^ (2 * card κ)) * ∫⁻ A : ι → κ → ℂ, g A := by
  classical
  -- The case `Q = 1` of `lintegral_comp_matrix_mul_mul`, followed by a translation.
  have h := lintegral_comp_matrix_mul_mul hS (by simp : (1 : Matrix κ κ ℂ).det ≠ 0)
    fun A ↦ g (A + of.symm c)
  simp only [Matrix.mul_one, det_one, norm_one, one_pow, mul_one,
    lintegral_add_right_eq_self] at h
  have h_arg (A : ι → κ → ℂ) : of.symm (S * of A + c) = of.symm (S * of A) + of.symm c := by
    ext i j
    simp only [of_symm_apply, Matrix.add_apply, Pi.add_apply]
  simp only [h_arg, h, inv_pow]

/-- **Change of variables for two-sided multiplication** on `Matrix ι κ ℂ` with its product
Lebesgue measure: for invertible `P` and `Q`,
`∫⁻ Y, g Y = |det P| ^ (2 |κ|) * |det Q| ^ (2 |ι|) * ∫⁻ Y, g (P * Y * Q)`. -/
theorem lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (g : Matrix ι κ ℂ → ENNReal) :
    ∫⁻ Y : Matrix ι κ ℂ, g Y =
      ‖P.det‖ₑ ^ (2 * card κ) * ‖Q.det‖ₑ ^ (2 * card ι) *
        ∫⁻ Y : Matrix ι κ ℂ, g (P * Y * Q) := by
  have hmp := Matrix.volume_preserving_ofMeasurableEquiv ι κ ℂ
  rw [← hmp.lintegral_comp_emb (Matrix.ofMeasurableEquiv ι κ ℂ).measurableEmbedding,
    ← hmp.lintegral_comp_emb (Matrix.ofMeasurableEquiv ι κ ℂ).measurableEmbedding]
  have h := lintegral_comp_matrix_mul_mul hP hQ (fun A ↦ g (Matrix.of A))
  simp only [Matrix.ofMeasurableEquiv_apply, Equiv.apply_symm_apply] at h ⊢
  -- The Jacobian factor cancels against the inverse factor of `lintegral_comp_matrix_mul_mul`.
  have hP' := norm_pos_iff.2 hP
  have hQ' := norm_pos_iff.2 hQ
  rw [h, ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hP'.le, ENNReal.ofReal_pow hQ'.le, ofReal_norm, ofReal_norm,
    ENNReal.mul_inv_cancel (by simp [hP, hQ]) (ENNReal.mul_ne_top (by simp) (by simp)), one_mul]

/-- **Left multiplication by a matrix with determinant of norm one preserves Lebesgue measure** on
`Matrix ι κ ℂ`. This applies to unitary matrices (`det_of_mem_unitary`) and to the unitary group
of an invertible form (`Matrix.det_mem_unitary_of_mem_unitaryGroupOf`), through
`CStarRing.norm_of_mem_unitary`. -/
theorem measurePreserving_mul_left_of_norm_det_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {P : Matrix ι ι ℂ} (hP : ‖P.det‖ = 1) :
    MeasurePreserving (fun Y : Matrix ι κ ℂ ↦ P * Y) := by
  classical
  have hmeas : Measurable fun Y : Matrix ι κ ℂ ↦ P * Y :=
    (continuous_const.matrix_mul continuous_id).measurable
  refine ⟨hmeas, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg hmeas,
    lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul
      (norm_ne_zero_iff.1 (hP ▸ one_ne_zero)) (Q := (1 : Matrix κ κ ℂ)) (by simp) g]
  simp [← ofReal_norm, hP]

/-- If the columns of `D` and `R` form an orthonormal basis together, assembling the two blocks
of coordinates in this basis preserves Lebesgue measure. -/
theorem measurePreserving_mul_add_mul {ι a b n : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [Fintype n] [DecidableEq a] [DecidableEq b] {D : Matrix ι a ℂ} {R : Matrix ι b ℂ}
    (hD : Dᴴ * D = 1) (hR : Rᴴ * R = 1) (hDR : Dᴴ * R = 0)
    (hc : card a + card b = card ι) :
    MeasurePreserving (fun p : Matrix a n ℂ × Matrix b n ℂ ↦ D * p.1 + R * p.2) := by
  let e : a ⊕ b ≃ ι := Fintype.equivOfCardEq (by rw [card_sum, hc])
  let U := (fromCols D R).submatrix e id
  have hU : U ∈ Matrix.unitaryGroup (a ⊕ b) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    unfold U
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    classical
    -- The identity form gives the ordinary Gram matrix of the concatenated columns.
    simpa only [Matrix.mul_one, hD, hR, hDR, conjTranspose_zero, fromBlocks_one] using
      Matrix.isHermitian_one.conjTranspose_fromCols_mul_mul_fromCols D R
  have hmul := measurePreserving_mul_left_of_norm_det_eq_one (κ := n)
    (CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU))
  convert (volume_preserving_submatrix e.symm (Equiv.refl n)).comp
    (hmul.comp volume_preserving_fromRows) using 1
  funext p
  simp only [Function.comp_apply, Equiv.coe_refl]
  rw [submatrix_mul U _ e.symm id id Function.bijective_id]
  simp only [U, submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp, submatrix_id_id,
    fromCols_mul_fromRows]

end MeasureTheory
