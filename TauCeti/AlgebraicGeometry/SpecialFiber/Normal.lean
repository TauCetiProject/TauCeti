/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.SpecialFiber.Flat
import TauCeti.RingTheory.IntegralClosure.ReducedDivisor

/-!
# Normality from the generic and special fibres

A locally Noetherian scheme flat over a discrete valuation ring is normal if its generic
fibre is normal and its special fibre is reduced. No integrality or connectedness hypothesis
on either fibre is required.

On an affine chart, flatness makes the image of a uniformizer a nonzerodivisor, the special
fibre is its reduced divisor, and the generic fibre is the localization away from it.
Normality then extends across the divisor by
`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_normal_localization_away`.

This criterion applies in particular after a finite extension of the base DVR whenever the
generic fibre remains normal and the special fibre remains reduced. It does not assert
regularity of the total space or normality of its possibly reducible special fibre.
-/

public section

open CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The affine case of the normality criterion over a discrete valuation ring. -/
private theorem isNormalScheme_of_isAffine {A : CommRingCat.{u}} [IsNoetherianRing A]
    (φ : CommRingCat.of R ⟶ A) [Flat (Spec.map φ)]
    [IsReduced (specialFiber R (Spec.map φ)).left]
    [IsNormalScheme (genericFiber R K (Spec.map φ)).left] : IsNormalScheme (Spec A) := by
  algebraize [φ.hom]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : _root_.IsReduced (A ⧸ Ideal.span {algebraMap R A ϖ}) :=
    φ.isReduced_quotient_of_isReduced_specialFiber hϖ
  have : Module.Flat R A := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra, ← Flat.SpecMap_iff]
    infer_instance
  have hreg : algebraMap R A ϖ ∈ A⁰ := by
    have hsm : IsSMulRegular A (algebraMap R A ϖ) :=
      (isSMulRegular_algebraMap_iff A).mpr <|
        Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
    exact mem_nonZeroDivisors_iff_left.mpr fun a ha ↦
      hsm.right_eq_zero_of_smul (by rwa [smul_eq_mul])
  have : IsLocalization.Away ϖ K := hϖ.isLocalizationAway_fractionRing
  -- The generic fibre is this affine pullback; `genericFiber` abbreviates that pullback.
  have : IsNormalScheme (pullback (Spec.map φ)
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    ‹IsNormalScheme (genericFiber R K (Spec.map φ)).left›
  have : IsNormalScheme (Spec (.of (A ⊗[R] K))) :=
    IsNormalScheme.of_isOpenImmersion (pullbackSpecIso R A K).inv
  exact (isNormalScheme_Spec_iff_forall_localization A).mpr <|
    forall_isDomain_and_isIntegrallyClosed_of_normal_localization_away
      (S := A ⊗[R] K) hreg
      ((isNormalScheme_Spec_iff_forall_localization (.of (A ⊗[R] K))).mp inferInstance)

/-- **Normality over a discrete valuation ring.** A locally Noetherian scheme flat over a
discrete valuation ring, with normal generic fibre and reduced special fibre, is normal.
The generic fibre is formed with any specified fraction ring of the base. -/
theorem isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber
    {X : Scheme.{u}} [IsLocallyNoetherian X] (toBase : X ⟶ Spec (.of R)) [Flat toBase]
    [IsNormalScheme (genericFiber R K toBase).left]
    [IsReduced (specialFiber R toBase).left] : IsNormalScheme X := by
  let 𝒰 := X.affineOpenCover
  refine (isNormalScheme_iff_openCover 𝒰.openCover).mpr fun i ↦ ?_
  let j := 𝒰.f i
  have : IsOpenImmersion j := 𝒰.map_prop i
  have : IsNoetherianRing (𝒰.X i) :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  let φ := Spec.preimage (j ≫ toBase)
  have hφ : Spec.map φ = j ≫ toBase := Spec.map_preimage _
  have : Flat (Spec.map φ) := hφ.symm ▸ inferInstance
  let g := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let s := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
  -- The fibre abbreviations carry their scheme as the source of an object of `Over`.
  -- Make the pullback instances explicit before restricting them to the affine chart.
  have : IsNormalScheme (pullback toBase g) :=
    ‹IsNormalScheme (genericFiber R K toBase).left›
  have : IsReduced (pullback toBase s) := ‹IsReduced (specialFiber R toBase).left›
  have hgeneric : IsNormalScheme (genericFiber R K (j ≫ toBase)).left :=
    IsNormalScheme.of_isOpenImmersion
      (pullback.map (j ≫ toBase) g toBase g j (𝟙 _) (𝟙 _) (by simp) (by simp))
  have hspecial : IsReduced (specialFiber R (j ≫ toBase)).left :=
    isReduced_of_isOpenImmersion
      (pullback.map (j ≫ toBase) s toBase s j (𝟙 _) (𝟙 _) (by simp) (by simp))
  have : IsNormalScheme (genericFiber R K (Spec.map φ)).left := hφ.symm ▸ hgeneric
  have : IsReduced (specialFiber R (Spec.map φ)).left := hφ.symm ▸ hspecial
  exact isNormalScheme_of_isAffine (K := K) φ

end AlgebraicGeometry.Scheme.Hom
