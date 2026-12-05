/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Spec
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ReesAlgebra

/-!
# Conductors of finite blowups with a single chart

Let `I = (a, b)` be an ideal of a ring `R` with `b² ∈ aI`. Then the affine chart `R[I/a]` is the
whole blowup of `Spec R` along `I` (`TauCeti.AlgebraicGeometry.isIso_affineBlowupι_of_sq_mem`), so
when the blowup is finite its conductor is the ideal sheaf of the ring-level conductor of
`R → R[I/a]` (`Ideal.conductor_toSpecCoeff_eq_of_span_pair`).

Since conductors commute with flat base change, the same computation applies to the blowup of a
scheme `X` along an ideal sheaf `J`, pulled back to a flat algebra `A` over the sections on an
affine open `U`: if `J(U) A = (a, b)` with `b² ∈ a J(U) A`, the conductor of the blowup pulled
back to `Spec A` is the conductor of the chart `A[J(U)A/a]`, by
`AlgebraicGeometry.Scheme.IdealSheafData.conductor_comap_Spec_algebraMap_fromSpec_eq_of_span_pair`.
With `A` a local ring of `X`, this computes the conductor of a finite blowup stalk by stalk.

The results are adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Conductor.lean
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace Ideal

/-- If `I = (a, b)` with `b² ∈ aI` and the blowup of `Spec R` along `I` is finite, its conductor is
the ideal sheaf of the conductor of the chart algebra `R[I/a]` over `R`. -/
theorem conductor_toSpecCoeff_eq_of_span_pair {R : Type u} [CommRing R]
    {I : Ideal R} {a b : R} [IsFinite (Proj.toSpecCoeff (grade I))]
    (hI : Ideal.span {a, b} = I) (hb : b ^ 2 ∈ Ideal.span {a} * I) :
    (Proj.toSpecCoeff (grade I)).conductor = Scheme.IdealSheafData.ofIdealTop
      ((TauCeti.Algebra.conductor R (I.affineBlowup a (Localization.Away a))).map
        (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let B := I.affineBlowup a (Localization.Away a)
  have ha : a ∈ I := hI ▸ Ideal.subset_span (Set.mem_insert a _)
  let c := affineBlowupι (Localization.Away a) ha
  have : IsIso c := isIso_affineBlowupι_of_sq_mem _ ha hI hb
  have hchart : c ≫ Proj.toSpecCoeff (grade I) = Spec.algebraMap R B := by
    dsimp only [c, Spec.algebraMap]
    rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  -- the chart is an isomorphism onto the blowup, so the blowup is `Spec B` over `Spec R`
  have hpb : IsPullback c (Spec.algebraMap R B) (Proj.toSpecCoeff (grade I)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hchart.trans (Category.comp_id _).symm⟩
  have : IsFinite (Spec.algebraMap R B) := MorphismProperty.of_isPullback hpb inferInstance
  have h := Scheme.Hom.conductor_eq_comap_of_isPullback hpb
  rw [Scheme.IdealSheafData.comap_id] at h
  rw [← h]
  unfold Spec.algebraMap
  rw [Scheme.Hom.conductor_Spec_map, CommRingCat.hom_ofHom, toAlgebra_algebraMap]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Let `J` be an ideal sheaf with finite blowup, `U` an affine open and `A` a flat
`Γ(X, U)`-algebra. If the extension of `J(U)` to `A` is `(a, b)` with `b² ∈ a J(U) A`, then the
conductor of the blowup along `J`, pulled back to `Spec A`, is the ideal sheaf of the conductor of
the chart `A[J(U)A/a]` over `A`. -/
theorem conductor_comap_Spec_algebraMap_fromSpec_eq_of_span_pair
    {X : Scheme.{u}} (J : X.IdealSheafData) [IsFinite J.blowupToBase] (U : X.affineOpens)
    {A : Type u} [CommRing A] [Algebra Γ(X, U) A] [Module.Flat Γ(X, U) A] {a b : A}
    (hI : Ideal.span {a, b} = (J.ideal U).map (algebraMap Γ(X, U) A))
    (hb : b ^ 2 ∈ Ideal.span {a} * (J.ideal U).map (algebraMap Γ(X, U) A)) :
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
    (Ideal.conductor_toSpecCoeff_eq_of_span_pair hI hb)

end AlgebraicGeometry.Scheme.IdealSheafData
