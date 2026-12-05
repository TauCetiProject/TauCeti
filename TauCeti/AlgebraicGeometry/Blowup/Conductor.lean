/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.BaseChange

/-!
# Conductors of finite blowups with a single chart

Let `I` be an ideal of a ring `R` and `a ∈ I` such that the affine chart `Spec R[I/a]` is the
whole blowup of `Spec R` along `I`, for instance `I = (a, b)` with `b² ∈ aI`
(`TauCeti.AlgebraicGeometry.isIso_affineBlowupι_of_sq_mem`). Then when the blowup is finite its
conductor is the ideal sheaf of the ring-level conductor of `R → R[I/a]`
(`Ideal.conductor_toSpecCoeff_eq_of_isIso_affineBlowupι`).

Since conductors commute with flat base change, the same computation applies to the blowup of a
scheme `X` along an ideal sheaf `J`, pulled back to a flat algebra `A` over the sections on an
affine open `U`: if the chart of `a ∈ J(U) A` is the whole blowup of `Spec A` along `J(U) A`, the
conductor of the blowup pulled back to `Spec A` is the conductor of the chart `A[J(U)A/a]`, by
`AlgebraicGeometry.Scheme.IdealSheafData.blowupToBase_conductor_comap_Spec_algebraMap_fromSpec_eq`.
With `A` a local ring of `X`, this computes the conductor of a finite blowup stalk by stalk.

The results are adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Conductor.lean
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace Ideal

/-- If the chart `Spec R[I/a]` of `a ∈ I` is the whole blowup of `Spec R` along `I` and the
blowup is finite, its conductor is the ideal sheaf of the conductor of the chart algebra `R[I/a]`
over `R`. -/
theorem conductor_toSpecCoeff_eq_of_isIso_affineBlowupι {R : Type u} [CommRing R]
    (I : Ideal R) {a : R} (ha : a ∈ I) [IsIso (affineBlowupι (Localization.Away a) ha)]
    [IsFinite (Proj.toSpecCoeff (grade I))] :
    (Proj.toSpecCoeff (grade I)).conductor = Scheme.IdealSheafData.ofIdealTop
      ((TauCeti.Algebra.conductor R (I.affineBlowup a (Localization.Away a))).map
        (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  -- the chart is an isomorphism onto the blowup, so the blowup is `Spec R[I/a]` over `Spec R`
  have hpb : IsPullback (affineBlowupι (Localization.Away a) ha)
      (Spec.algebraMap R (I.affineBlowup a (Localization.Away a))) (Proj.toSpecCoeff (grade I))
      (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(affineBlowupι_toSpecCoeff _ ha).trans (Category.comp_id _).symm⟩
  have : IsFinite (Spec.algebraMap R (I.affineBlowup a (Localization.Away a))) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have h := Scheme.Hom.conductor_eq_comap_of_isPullback hpb
  rw [Scheme.IdealSheafData.comap_id] at h
  rw [← h]
  unfold Spec.algebraMap
  rw [Scheme.Hom.conductor_SpecMap, CommRingCat.hom_ofHom, toAlgebra_algebraMap]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Let `J` be an ideal sheaf with finite blowup, `U` an affine open and `A` a flat
`Γ(X, U)`-algebra. If the chart `Spec A[J(U)A/a]` of some `a ∈ J(U) A` is the whole blowup of
`Spec A` along `J(U) A`, then the conductor of the blowup along `J`, pulled back to `Spec A`, is
the ideal sheaf of the conductor of the chart `A[J(U)A/a]` over `A`. -/
theorem blowupToBase_conductor_comap_Spec_algebraMap_fromSpec_eq
    {X : Scheme.{u}} (J : X.IdealSheafData) [IsFinite J.blowupToBase] (U : X.affineOpens)
    {A : Type u} [CommRing A] [Algebra Γ(X, U) A] [Module.Flat Γ(X, U) A] {a : A}
    (ha : a ∈ (J.ideal U).map (algebraMap Γ(X, U) A))
    [IsIso (affineBlowupι (Localization.Away a) ha)] :
    J.blowupToBase.conductor.comap (Spec.algebraMap Γ(X, U) A ≫ U.property.fromSpec) =
      ofIdealTop ((TauCeti.Algebra.conductor A
        (((J.ideal U).map (algebraMap Γ(X, U) A)).affineBlowup a (Localization.Away a))).map
          (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  have : Flat (Spec.algebraMap Γ(X, U) A) := by
    unfold Spec.algebraMap
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat (Spec.algebraMap Γ(X, U) A ≫ U.property.fromSpec) := Flat.comp _ _
  -- the blowup of `Spec A` along `J(U) A` is the flat base change of the blowup along `J`
  have hpb := (isPullback_affineBlowup_of_flat (J.ideal U) A).paste_horiz
    (J.isPullback_blowupChart_fromSpec U.property).flip
  have : IsFinite (Proj.toSpecCoeff (grade ((J.ideal U).map (algebraMap Γ(X, U) A)))) :=
    MorphismProperty.of_isPullback hpb inferInstance
  exact (Hom.conductor_eq_comap_of_isPullback hpb).symm.trans
    (Ideal.conductor_toSpecCoeff_eq_of_isIso_affineBlowupι _ ha)

end AlgebraicGeometry.Scheme.IdealSheafData
