/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume

/-!
# Archimedean rescaling of adelic Fourier integrals

In complex coordinates the inverse of the standard infinite adelic character has phase
`exp (u - conj u)`, where `u = 2π i z` at each infinite place. When the test function is
rescaled by `a` at infinity, the Fourier variable is divided by `a` and the Lebesgue
Jacobian is the reciprocal product of the squared absolute values of its coordinates.
A measured second factor can carry the finite-place variables and their twist unchanged.

The normalization is that of the archimedean substitution in
`New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` in
`grh/src/New/Spanning/MainTerm/GlobalSieve.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K]

namespace NumberField.mixedEmbedding.mixedSpace

open Classical in
/-- On the mixed space of a totally complex field, the inverse standard infinite character is
a product of the complex phases `exp (u - conj u)` with `u = 2π i z` in each coordinate. -/
theorem coe_infiniteAdeleAddChar_neg_ringEquiv_mixedSpace_symm [IsTotallyComplex K]
    (z : mixedSpace K) :
    (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) : ℂ) =
      ∏ w, let u := (2 * (Real.pi : ℂ) * Complex.I) * z.2 w
           Complex.exp (u - conj u) := by
  classical
  have hx := (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply z
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply] at hx
  have hz (w : {w : InfinitePlace K // w.IsComplex}) :
      z.2 w = Completion.extensionEmbedding w.val
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z w) :=
    (congrArg (fun b : mixedSpace K ↦ b.2 w) hx).symm
  have htrace : infiniteAdeleTrace K ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) =
      ∑ w, 2 * (z.2 w).re := by
    rw [infiniteAdeleTrace_apply]
    symm
    let e : {w : InfinitePlace K // w.IsComplex} ≃ InfinitePlace K :=
      Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex
    refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    have hw : e w = w.val := Equiv.subtypeUnivEquiv_apply _ _
    rw [hw]
    simp [IsTotallyComplex.mult_eq, hz]
  simp only [← Complex.exp_sum, infiniteAdeleAddChar_apply, map_neg, neg_neg,
    Real.fourierChar_apply, htrace, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Complex.sub_conj]
  simp [Complex.mul_im, Complex.mul_re, mul_assoc, mul_left_comm, mul_comm]

end NumberField.mixedEmbedding.mixedSpace

namespace MeasureTheory.Measure

open Classical in
/-- Dilating the test function in the infinite variables divides the trace-pairing Fourier
variable by the same multiplier. The Jacobian is the reciprocal product of squared complex
norms. This change of variables leaves the second factor and its measure unchanged. If `ν` is
not s-finite, the product measure is zero by convention. -/
theorem integral_infiniteAdeleAddChar_mul_comp_mul_left [IsTotallyComplex K]
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (a : (mixedSpace K)ˣ) (ξ : mixedSpace K) (f : mixedSpace K × T → ℂ) :
    (∫ z : mixedSpace K × T,
      (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (ξ * z.1)) : ℂ) *
        f ((a : mixedSpace K) * z.1, z.2) ∂volume.prod ν) =
      ((∏ w, ‖(a : mixedSpace K).2 w‖ ^ 2 : ℝ)⁻¹ : ℝ) •
        ∫ z : mixedSpace K × T,
          (∏ w, let u := (2 * (Real.pi : ℂ) * Complex.I * ξ.2 w / (a : mixedSpace K).2 w) * z.1.2 w
                Complex.exp (u - conj u)) * f z ∂volume.prod ν := by
  classical
  by_cases hν : ¬ SFinite ν
  · simp [Measure.prod_eq_zero_of_not_sfinite hν]
  have : SFinite ν := not_not.mp hν
  have hmul : MeasurableEmbedding ((a : mixedSpace K) * ·) := by
    simpa [Units.smul_def, smul_eq_mul] using
      (measurableEmbedding_const_smul (α := mixedSpace K) a)
  have he : MeasurableEmbedding (Prod.map ((a : mixedSpace K) * ·) (id : T → T)) :=
    MeasurableEmbedding.prodMap hmul MeasurableEmbedding.id
  let g (z : mixedSpace K × T) : ℂ :=
    (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (ξ * ↑a⁻¹ * z.1)) : ℂ) * f z
  -- Absorb the inverse multiplier into the Fourier variable before substituting.
  have hcomp (z : mixedSpace K × T) : g (Prod.map ((a : mixedSpace K) * ·) id z) =
      (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (ξ * z.1)) : ℂ) *
        f ((a : mixedSpace K) * z.1, z.2) := by
    simp only [g, Prod.map_apply', id_eq, mul_assoc, Units.inv_mul_cancel_left]
  have ha : Algebra.norm ℝ (a : mixedSpace K) ≠ 0 :=
    (Units.map (Algebra.norm ℝ : mixedSpace K →* ℝ) a).ne_zero
  simp_rw [← hcomp]
  rw [← he.integral_map, ← Measure.map_prod_map _ _ hmul.measurable measurable_id,
    mixedSpace.map_volume_mul_left _ ha]
  -- The second measure is unchanged and the first contributes the Jacobian.
  simp only [Measure.map_id, Measure.prod_smul_left, integral_smul_measure,
    mixedSpace.norm_eq_prod_norm_sq]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hinv (w : {w : InfinitePlace K // w.IsComplex}) :
      (↑a⁻¹ : mixedSpace K).2 w = ((a : mixedSpace K).2 w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply] using
      congrArg (fun x : mixedSpace K ↦ x.2 w) (Units.inv_mul a)
  simp only [g, mixedSpace.coe_infiniteAdeleAddChar_neg_ringEquiv_mixedSpace_symm,
    Prod.snd_mul, Pi.mul_apply, hinv, div_eq_mul_inv, mul_assoc]

end MeasureTheory.Measure
