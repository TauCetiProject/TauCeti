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
theorem coe_infiniteAdeleAddChar_neg_mixedSpace [IsTotallyComplex K] (z : mixedSpace K) :
    (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) : ℂ) =
      ∏ w, let u := (2 * (Real.pi : ℂ) * Complex.I) * z.2 w
           Complex.exp (u - conj u) := by
  classical
  let x := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z
  have hx := (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply z
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply] at hx
  have hz (w : {w : InfinitePlace K // w.IsComplex}) :
      z.2 w = Completion.extensionEmbedding w.val (x w) :=
    (congrArg (fun b : mixedSpace K ↦ b.2 w) hx).symm
  rw [infiniteAdeleAddChar_apply, (infiniteAdeleTrace K).map_neg, neg_neg, Real.fourierChar_apply,
    infiniteAdeleTrace_apply, ← Complex.exp_sum]
  congr 1
  have hsum : (∑ w : InfinitePlace K, 2 * (Completion.extensionEmbedding w (x w)).re) =
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * (z.2 w).re := by
    simp only [hz]
    exact Finset.sum_subtype Finset.univ (p := fun w : InfinitePlace K ↦ w.IsComplex)
      (fun w ↦ iff_of_true (Finset.mem_univ w) (IsTotallyComplex.isComplex w))
      (fun w ↦ 2 * (Completion.extensionEmbedding w (x w)).re)
  simp only [IsTotallyComplex.mult_eq, Nat.cast_ofNat]
  rw [hsum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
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
theorem integral_infiniteAdeleAddChar_mul_rescale [IsTotallyComplex K]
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
  let e : mixedSpace K × T ≃ᵐ mixedSpace K × T :=
    (Homeomorph.smul a).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl T)
  have he (z : mixedSpace K × T) : e z = ((a : mixedSpace K) * z.1, z.2) := by
    rw [← MeasurableEquiv.coe_toEquiv]
    simp only [e, MeasurableEquiv.prodCongr, Equiv.prodCongr_apply, Prod.map_apply',
      MeasurableEquiv.coe_toEquiv, Homeomorph.toMeasurableEquiv_coe, Homeomorph.smul_apply,
      Units.smul_def, smul_eq_mul, MeasurableEquiv.refl_apply]
  let g (z : mixedSpace K × T) : ℂ :=
    (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (ξ * ↑a⁻¹ * z.1)) : ℂ) * f z
  have hcomp (z : mixedSpace K × T) : g (e z) =
      (infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (ξ * z.1)) : ℂ) *
        f ((a : mixedSpace K) * z.1, z.2) := by
    simp [g, he, mul_assoc]
  have hmap : (volume : Measure (mixedSpace K)).map ((a : mixedSpace K) * ·) =
      ENNReal.ofReal (mixedEmbedding.norm (a : mixedSpace K))⁻¹ • volume := by
    let L := Algebra.lmul ℝ (mixedSpace K) (a : mixedSpace K)
    have hL : ⇑L = ((a : mixedSpace K) * ·) := funext fun _ ↦ by simp [L]
    have hdet : LinearMap.det L ≠ 0 := by
      rw [← Algebra.norm_apply]
      exact (Units.map (Algebra.norm ℝ : mixedSpace K →* ℝ) a).ne_zero
    rw [← hL, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
      ← Algebra.norm_apply, abs_inv, abs_algebraNorm]
  have hprod : (volume.prod ν).map e =
      ENNReal.ofReal (mixedEmbedding.norm (a : mixedSpace K))⁻¹ • volume.prod ν := by
    have he' : ⇑e = Prod.map ((a : mixedSpace K) * ·) id := funext he
    rw [he', ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hmap,
      Measure.map_id, Measure.prod_smul_left]
  have hnorm : mixedEmbedding.norm (a : mixedSpace K) = ∏ w, ‖(a : mixedSpace K).2 w‖ ^ 2 := by
    have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
      ⟨fun w ↦ (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.prop⟩
    simp [mixedEmbedding.norm_eq_prod_mul_prod]
  simp_rw [← hcomp]
  rw [← e.measurableEmbedding.integral_map, hprod, integral_smul_measure, hnorm,
    ENNReal.toReal_ofReal (by positivity)]
  have hinv (w : {w : InfinitePlace K // w.IsComplex}) :
      (↑a⁻¹ : mixedSpace K).2 w = ((a : mixedSpace K).2 w)⁻¹ := by
    let ew : mixedSpace K →+* ℂ := (Pi.evalRingHom (fun _ ↦ ℂ) w).comp (RingHom.snd _ _)
    exact Units.val_inv_eq_inv_val (Units.map ew.toMonoidHom a)
  simp only [g, mixedSpace.coe_infiniteAdeleAddChar_neg_mixedSpace, Prod.snd_mul, Pi.mul_apply,
    hinv, div_eq_mul_inv, mul_assoc]

end MeasureTheory.Measure
