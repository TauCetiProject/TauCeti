/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Jacobian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.Matrix.SkewAdjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.Logic.Equiv.StrictUpper
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Lebesgue measure on skew-Hermitian matrices

`TauCeti.skewHermitianLebesgue p` is the image of the coordinate Lebesgue measure
`TauCeti.hermitianLebesgue p` on the Hermitian matrices of size `p` under `S ↦ i S`. In
coordinates it is the Lebesgue measure of the entries `Im S_aa` and `Re S_ab`, `Im S_ab` (`a < b`)
of a skew-Hermitian matrix `S`; divided by the volume of `U(p)` it is the measure that gives the
compact-dual normalisation of the Cayley measure (`Matrix.unitaryGroupOf.cayleyMeasure`).

## Main results

* `TauCeti.skewHermitianLebesgue`, with `TauCeti.lintegral_skewHermitianLebesgue`:
  `∫⁻ S, g S ∂skewHermitianLebesgue p = ∫⁻ H, g (i H) ∂hermitianLebesgue p`.
* `TauCeti.lintegral_eq_inv_two_pow_mul_lintegral_lintegral_add`: writing a square complex matrix
  as `Z = S + T / 2` with `S` skew-Hermitian and `T` Hermitian, `dZ = 2 ^ (-p) dS dT`. This is
  `TauCeti.lintegral_eq_inv_two_pow_mul_lintegral_lintegral_I_smul_add` with `S = i H`.
* `TauCeti.lintegral_skewHermitianLebesgue_eq_lintegral_upper`: integrals for
  `TauCeti.skewHermitianLebesgue p` are Lebesgue integrals over the entries `S_ab` (`a < b`) in
  `ℂ` and the numbers `Im S_aa` in `ℝ`, with
  `S = TauCeti.skewAdjointOfStrictUpper (S_ab) + diag(i Im S_aa)`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal

namespace TauCeti

variable (p : ℕ)

/-- **Lebesgue measure on the skew-Hermitian matrices** of size `p`: the image of
`TauCeti.hermitianLebesgue p` under `H ↦ i H`, that is, the Lebesgue measure of the coordinates
`Im S_aa` and `Re S_ab`, `Im S_ab` (`a < b`). The map `H ↦ i H` is the inverse of
`TauCeti.skewAdjointEquivSelfAdjoint` for the skew-adjoint unit `-i`. -/
def skewHermitianLebesgue : Measure (skewAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℂ)) :=
  (hermitianLebesgue p).map (skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
    (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm

/-- Defining formula for `TauCeti.skewHermitianLebesgue`: the image of
`TauCeti.hermitianLebesgue p` under `H ↦ i H`. -/
theorem skewHermitianLebesgue_def :
    skewHermitianLebesgue p =
      (hermitianLebesgue p).map (skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
        (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm := (rfl)

instance isAddHaarMeasure_skewHermitianLebesgue : (skewHermitianLebesgue p).IsAddHaarMeasure :=
  (skewAdjointEquivSelfAdjoint _ _).symm.toContinuousLinearEquiv.isAddHaarMeasure_map _

/-- `TauCeti.skewHermitianLebesgue p` is σ-finite, as the image of the σ-finite measure
`TauCeti.hermitianLebesgue p` under a measurable equivalence. It is not found by instance search
from `TauCeti.isAddHaarMeasure_skewHermitianLebesgue`: that route needs `SigmaCompactSpace` or
`SecondCountableTopology` on the submodule of skew-Hermitian matrices, which instance search does
not find either. -/
instance sigmaFinite_skewHermitianLebesgue : SigmaFinite (skewHermitianLebesgue p) := by
  rw [skewHermitianLebesgue_def]
  exact (skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero) (neg_mem
    Complex.val_mk0_I_mem_skewAdjoint)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      |>.sigmaFinite_map

/-- Integrals for `TauCeti.skewHermitianLebesgue` are integrals of `H ↦ g (i H)` for
`TauCeti.hermitianLebesgue`. -/
theorem lintegral_skewHermitianLebesgue (g : Matrix (Fin p) (Fin p) ℂ → ℝ≥0∞) :
    ∫⁻ S, g S ∂skewHermitianLebesgue p =
      ∫⁻ H, g (I • (H : Matrix (Fin p) (Fin p) ℂ)) ∂hermitianLebesgue p := by
  refine ((skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
    (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm.toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding.lintegral_map (μ := hermitianLebesgue p) fun S ↦ g S).trans ?_
  simp

variable {p} in
/-- **Lebesgue measure on square matrices in skew-Hermitian and Hermitian coordinates.** Writing a
complex matrix of size `p` as `Z = S + T / 2`, with `S` skew-Hermitian and `T` Hermitian,
`dZ = 2 ^ (-p) dS dT` for `TauCeti.skewHermitianLebesgue p` and `TauCeti.hermitianLebesgue p`. -/
theorem lintegral_eq_inv_two_pow_mul_lintegral_lintegral_add
    {g : Matrix (Fin p) (Fin p) ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z, g Z = (2 ^ p)⁻¹ * ∫⁻ T, ∫⁻ S, g ((S : Matrix (Fin p) (Fin p) ℂ) +
      (2⁻¹ : ℝ) • (T : Matrix (Fin p) (Fin p) ℂ))
        ∂skewHermitianLebesgue p ∂hermitianLebesgue p := by
  rw [lintegral_eq_inv_two_pow_mul_lintegral_lintegral_I_smul_add hg]
  congr 1
  exact lintegral_congr fun T ↦ (lintegral_skewHermitianLebesgue p
    fun M ↦ g (M + (2⁻¹ : ℝ) • (T : Matrix (Fin p) (Fin p) ℂ))).symm

variable {p} in
/-- Real coordinates for the pairs `(q₁, q₂)` of complex entries above the diagonal and real
numbers on it, preserving Lebesgue measure: `Im q₁` above the diagonal, `-Re q₁` below it and `q₂`
on it. These are the Hermitian coordinates of `-i S` for the skew-Hermitian `S` with entries `q₁`
above the diagonal and `i q₂` on it. -/
private theorem exists_measurePreserving_upperCoords :
    ∃ E : (FinStrictUpper p → ℂ) × (Fin p → ℝ) ≃ᵐ (Fin p × Fin p → ℝ),
      MeasurePreserving E volume volume ∧ ∀ q a b, E q (a, b) =
        if h : a < b then (q.1 ⟨(a, b), h⟩).im
        else if h' : b < a then -(q.1 ⟨(b, a), h'⟩).re else q.2 a := by
  let L := FinStrictUpper p
  -- the real coordinates `(Im z, -Re z)` of `-i z`
  let e : ℂ ≃ᵐ ℝ × ℝ := measurableEquivRealProd.trans
    (MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodCongr (.refl ℝ) (.neg ℝ)))
  have he : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).comp
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp
        volume_preserving_equiv_real_prod)
  refine ⟨(MeasurableEquiv.prodCongr ((MeasurableEquiv.piCongrRight fun _ ↦ e).trans
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ L).trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm)) (.refl _)).trans
      ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodEquivStrictUpperSum (Fin p)).symm)),
      ?_, fun q a b ↦ ?_⟩
  · have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ L (fun _ ↦ volume)
      (fun _ ↦ volume)).comp (measurePreserving_pi _ _ fun _ ↦ he)
    have h2 := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : L ⊕ L ↦ ℝ)
      (fun _ ↦ volume)).comp h1
    have h3 := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : (L ⊕ L) ⊕ Fin p ↦ ℝ)
      (fun _ ↦ volume)).comp (h2.prod (MeasurePreserving.id (volume : Measure (Fin p → ℝ))))
    exact (measurePreserving_piCongrLeft (fun _ : Fin p × Fin p ↦ (volume : Measure ℝ))
      (Equiv.prodEquivStrictUpperSum (Fin p)).symm).comp h3
  -- Mathlib has no evaluation lemma for `MeasurableEquiv.piCongrRight`; this holds by definition
  have hpi : ∀ (f : L → ℂ) l, (MeasurableEquiv.piCongrRight fun _ : L ↦ e) f l = e (f l) :=
    fun _ _ ↦ rfl
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
  -- the coordinate `(a, b)` is read off the summand of `Equiv.prodEquivStrictUpperSum` it lies in
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, MeasurableEquiv.coe_sumPiEquivProdPi_symm, hpi, e, measurableEquivRealProd_apply]
  · simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  · simp [h, h.not_gt, MeasurableEquiv.coe_sumPiEquivProdPi_symm, hpi, e,
      measurableEquivRealProd_apply]

variable {p} in
/-- **`TauCeti.skewHermitianLebesgue p` in the entries above the diagonal and on it.** Integrals for
it are Lebesgue integrals of the skew-Hermitian matrix `skewAdjointOfStrictUpper q₁ + diag(i q₂)`,
with the entries `q₁(a, b)` in `ℂ` above the diagonal (`a < b`), `-conj q₁(a, b)` below it and
`i q₂(a)` with `q₂(a)` in `ℝ` on it. -/
theorem lintegral_skewHermitianLebesgue_eq_lintegral_upper
    (g : Matrix (Fin p) (Fin p) ℂ → ℝ≥0∞) :
    ∫⁻ S, g S ∂skewHermitianLebesgue p =
      ∫⁻ q : (FinStrictUpper p → ℂ) × (Fin p → ℝ),
        g (skewAdjointOfStrictUpper q.1 + Matrix.diagonal fun a ↦ I * q.2 a) := by
  obtain ⟨E, hE, hEq⟩ := exists_measurePreserving_upperCoords (p := p)
  rw [lintegral_skewHermitianLebesgue,
    ← (measurePreserving_hermitianCoordinates_symm p).lintegral_comp_emb
      (hermitianCoordinates p).symm.toHomeomorph.measurableEmbedding
      (fun H ↦ g (I • (H : Matrix (Fin p) (Fin p) ℂ))),
    ← hE.lintegral_comp_emb E.measurableEmbedding]
  refine lintegral_congr fun q ↦ congrArg g ?_
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [hEq, h, h.not_gt, h.ne, Complex.ext_iff]
  · simp [hEq]
  · simp [hEq, h, h.not_gt, h.ne', Complex.ext_iff]

end TauCeti
