/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.Orientation.Torus
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Integral
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integration of top forms over a torus

For positive periods `p 0, …, p (n - 1)`, the product of the quotient maps `ℝ → AddCircle (p i)`
maps the box `∏ i, [a i, a i + p i)` bijectively onto the torus
`Tⁿ = ∀ i : Fin n, AddCircle (p i)`, with derivative the identity in the local real lifts that
are the charts of the torus. So it is a positively oriented parametrization of the whole torus for
its orientation `TauCeti.torusOrientation p`, and the integral of a top form `φ` over the torus is
the Lebesgue integral over the box of `φ` on the coordinate frame
(`TauCeti.integralTopForm_torusOrientation_eq_setIntegral`). In particular the volume form
`dt_0 ∧ ⋯ ∧ dt_(n-1)` (`TauCeti.torusVolumeForm p`) integrates to the product of the periods
(`TauCeti.integralTopForm_torusVolumeForm`). This is the `n`-dimensional counterpart of the
integrals over circles and binary two-tori `AddCircle p × AddCircle q` in
`TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle`. The volume form is
nonnegative for the orientation of the torus, so its integral is also the total mass of its
measure `|dt_0 ∧ ⋯ ∧ dt_(n-1)|` (`TauCeti.measureReal_univ_torusVolumeForm`).

## Main results

* `TauCeti.integralTopForm_torusOrientation_eq_setIntegral`: the integral of a top form over the
  torus is its integral over a fundamental box.
* `TauCeti.integralTopForm_torusVolumeForm`: `∫_{Tⁿ} dt_0 ∧ ⋯ ∧ dt_(n-1) = ∏ i, p i`.
* `TauCeti.integralTopForm_wedge_torusVolumeForm_timeForm`: the same for the product of the torus
  `Tⁿ` with a circle, oriented as a product, and the form `vol ∧ dt`.
* `TauCeti.measureReal_univ_torusVolumeForm`: the measure `|dt_0 ∧ ⋯ ∧ dt_(n-1)|` gives the torus
  mass `∏ i, p i`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 16.8 (integration by parametrizations).
-/

public section

noncomputable section

open Module Set MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} (p : Fin n → ℝ) [∀ i, Fact (0 < p i)]

/-- **Integration over a torus.** The integral of an integrable top form `φ` over the torus
`∀ i : Fin n, AddCircle (p i)`, with its orientation `TauCeti.torusOrientation p`, is the
integral over a fundamental box `∏ i, [a i, a i + p i)` of the value of `φ` at `([z i])ᵢ` on the
coordinate frame. -/
theorem integralTopForm_torusOrientation_eq_setIntegral
    {φ : RoughForm (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) ℝ n}
    (hφ : IntegrableTopForm φ) (a : Fin n → ℝ) :
    integralTopForm (torusOrientation p) φ =
      ∫ z in Set.pi univ fun i ↦ Ico (a i) (a i + p i),
        φ (fun i ↦ (z i : AddCircle (p i))) fun j ↦ Pi.basisFun ℝ (Fin n) j := by
  obtain ⟨l, hl⟩ := (torusOrientation p).exists_lift
  let Q : (Fin n → ℝ) → ∀ i, AddCircle (p i) := fun z i ↦ (z i : AddCircle (p i))
  have hd (z : Fin n → ℝ) : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (ModelWithCorners.pi fun _ ↦ 𝓘(ℝ)) Q z
      ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) :=
    -- Each coordinate of `Q` is the quotient map composed with a coordinate projection.
    (hasMFDerivAt_pi (M := fun i ↦ AddCircle (p i)) fun i ↦
      (AddCircle.hasMFDerivAt_coe (p i) (z i)).comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have h := integralTopForm_eq_oriented_parametrization l (Pi.basisFun ℝ (Fin n)) φ hφ
    (Q := Q) (D := Set.pi univ fun i ↦ Ico (a i) (a i + p i)) (Z := ∅)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    ((isNullSet_iff _ _).2 fun _ _ _ ↦ by simp)
    (by
      rw [compl_empty, show Q = Pi.map fun i (t : ℝ) ↦ (t : AddCircle (p i)) from rfl,
        Set.piMap_image_univ_pi]
      simp only [AddCircle.coe_image_Ico_eq, Set.pi_univ])
    (fun z hz w hw hzw ↦ funext fun i ↦
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (hz i (mem_univ i)) (hw i (mem_univ i))).mp
        (congr_fun hzw i))
    (fun _ ↦ ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) (fun z _ ↦ hd z)
    (fun z _ ↦ by
      rw [← Manifold.Orientation.orientationAt_mk, hl, orientationAt_torusOrientation]
      exact Equiv.congr_fun (Orientation.map_refl _) _)
  rw [← hl, h.2, Module.Basis.addHaar_basisFun]
  -- The tangent spaces of the torus are `Fin n → ℝ`, so the frame is the standard basis.
  rfl

/-- The volume form `dt_0 ∧ ⋯ ∧ dt_(n-1)` of the torus `∀ i : Fin n, AddCircle (p i)`
integrates to the product of the periods over the torus, oriented by `TauCeti.torusOrientation p`.
-/
theorem integralTopForm_torusVolumeForm :
    integralTopForm (torusOrientation p) (torusVolumeForm p).val = ∏ i, p i := by
  have hc : IsCompact
      (_root_.tsupport (α := (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (torusVolumeForm p).val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  rw [integralTopForm_torusOrientation_eq_setIntegral p
    ((torusVolumeForm p).isSmoothForm.integrableTopForm hc (Pi.basisFun ℝ (Fin n))) 0]
  calc _ = ∫ _ in Set.pi univ fun i ↦ Ico ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + p i),
        (1 : ℝ) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun z _ ↦
          torusVolumeForm_apply_basisFun p _
    _ = ∏ i, p i := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_pi_Ico,
        ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [(Fact.out : 0 < p i).le]

/-- **Integration over a torus times a circle.** The form `vol ∧ dt` on the product of the torus
`∏ ℝ / pᵢℤ`, `i < n`, with the circle `ℝ / pₙℤ` has integral `∏ pᵢ` for the product of the
orientations of the torus and the circle. -/
theorem integralTopForm_wedge_torusVolumeForm_timeForm (p : Fin (n + 1) → ℝ)
    [∀ i, Fact (0 < p i)] :
    integralTopForm ((torusOrientation fun i : Fin n ↦ p i.castSucc).prod
        (AddCircle.orientation (p (Fin.last n))))
      (SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (torusVolumeForm fun i : Fin n ↦ p i.castSucc))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (p (Fin.last n))))).val =
      ∏ i, p i := by
  rw [← mpullback_piSnoc_torusVolumeForm, ← integralTopForm_torusVolumeForm p,
    SmoothForm.coe_mpullback]
  exact (Diffeomorph.piSnoc (fun _ ↦ 𝓘(ℝ))
    (fun i ↦ AddCircle (p i)) ∞).toHomeomorph.isOpenEmbedding
      |>.integralTopForm_mpullback_of_isOrientationPreservingAt
        (isOrientationPreservingAt_piSnoc_torusOrientation p ∞) (by simp)

/-- The model space `Fin n → ℝ` of the torus has dimension `n`, so a top form on the torus has a
measure `TauCeti.RoughForm.measure`. -/
local instance : Fact (finrank ℝ (Fin n → ℝ) = n) := ⟨finrank_fin_fun ℝ⟩

/-- The measure `|dt_0 ∧ ⋯ ∧ dt_(n-1)|` of the volume form of the torus
`∀ i : Fin n, AddCircle (p i)` gives the whole torus mass the product of the periods. -/
theorem measureReal_univ_torusVolumeForm :
    (RoughForm.measure (torusVolumeForm p).val).real univ = ∏ i, p i := by
  -- The form is `1` on the positive coordinate frame, so its density for the orientation of the
  -- torus is nonnegative, and its total mass is its integral.
  rw [← RoughForm.integralTopForm_eq_measureReal_univ (torusOrientation p)
    ((torusVolumeForm p).isSmoothForm.of_le zero_le) fun x v ↦ ?_, integralTopForm_torusVolumeForm]
  rw [RoughForm.toDensity_apply_eq_abs_det_mul _ (orientationAt_torusOrientation p x).symm v]
  exact mul_nonneg (abs_nonneg _) (zero_le_one.trans (torusVolumeForm_apply_basisFun p x).ge)

end TauCeti
