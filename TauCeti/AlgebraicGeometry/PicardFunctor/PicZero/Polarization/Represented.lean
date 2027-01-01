/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Polarization
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Group
import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Finite
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# A polarization is an isogeny onto the representing scheme of `Pic⁰`

Let `G` be a proper group scheme over `S` with geometrically integral fibres, for instance an
abelian scheme, and suppose that a separated scheme `P` represents the translation-invariant
rigidified Picard functor `Pic⁰` of `G`. For an abelian scheme `P` is the dual. A polarization `φ`
is then given by a morphism `G ⟶ P`, and this file shows that it is a finite surjective
homomorphism. If moreover `G` is flat and of finite presentation and `P` is locally of finite type
with geometrically reduced fibres, then it is also flat, hence an isogeny. These additional
hypotheses hold for an abelian scheme and its dual.

## The proof

Finiteness can be checked on geometric fibres, since the morphism is proper. The base change of `P`
to a geometric point `s` represents `Pic⁰` of the fibre `G_s`, and under this identification the
base change of the morphism is the one given by the base change of `φ`
(`CategoryTheory.Functor.RepresentableBy.homOfNatTrans_baseChangePointMap`). This is the Mumford
morphism of an ample line bundle, which is finite because its kernel `K(L)` is. Surjectivity
follows from surjectivity on geometric points
(`TauCeti.GroupScheme.IsPolarization.app_mk_surjective`). Finally, a finite surjective homomorphism
of finite presentation is flat if its source is flat over `S` and its target is locally of finite
type over `S` with geometrically reduced fibres.

## Main definitions and results

* `TauCeti.GroupScheme.IsPolarization.groupHom`: the homomorphism of group schemes `G ⟶ P` of a
  polarization.
* `TauCeti.GroupScheme.IsPolarization.isFinite_homOfNatTrans_left`,
  `TauCeti.GroupScheme.IsPolarization.surjective_homOfNatTrans_left`: it is finite and surjective.
* `TauCeti.GroupScheme.IsPolarization.isIsogeny_groupHom`: it is an isogeny of group schemes, if
  `G` is flat and of finite presentation and `P` is locally of finite type with geometrically
  reduced fibres.
* `CategoryTheory.Functor.RepresentableBy.isIsogeny_mumfordPicardZeroGroupHom`: under the same
  hypotheses, the Mumford homomorphism `φ_L` of a relatively ample line bundle `L` with trivial cube
  class is an isogeny.

## References

* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §2.
* J. S. Milne, *Abelian Varieties* (2008), I, §8 and §11.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

noncomputable section

namespace TauCeti.GroupScheme.IsPolarization

open CategoryTheory.Functor.RepresentableBy

/-- The morphism to the representing scheme given by a polarization is a homomorphism, for the
group structure of tensor products of line bundles. -/
theorem isMonHom_homOfNatTrans {S : Scheme.{u}} {G P : Over S} [MonObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    (hφ : IsPolarization φ)
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    IsMonHom ((Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ) :=
  isMonHom_homOfNatTrans_of_app_mul
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) _ hP fun _ a b ↦ by
      simpa only [uliftYoneda_homEquiv_apply] using hφ.map_mul a b

/-- The homomorphism of group schemes `G ⟶ P` given by a polarization of `G`, for a scheme `P` that
represents `Pic⁰` of `G`. For an abelian scheme this is the polarization as a homomorphism
`A ⟶ A^∨`. -/
def groupHom {S : Scheme.{u}} {G P : Over S} [GrpObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    (hφ : IsPolarization φ)
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    Grp.mk G ⟶ Grp.mk P :=
  letI := CommGrpObj.ofRepresentableBy P _ hP
  letI := hφ.isMonHom_homOfNatTrans hP
  Grp.ofHom ((Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ)

/-- The morphism underlying the homomorphism `G ⟶ P` given by a polarization. -/
@[simp]
theorem groupHom_hom_hom {S : Scheme.{u}} {G P : Over S} [GrpObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    (hφ : IsPolarization φ)
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    (hφ.groupHom hP).hom.hom =
      (Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ :=
  (rfl)

/-- The homomorphism `G ⟶ P` given by the polarization `φ_L` is the Mumford homomorphism of `L`. -/
@[simp]
theorem groupHom_mumfordPicardZeroMap {S : Scheme.{u}} {G P : Over S} [GrpObj G]
    {L : InvertibleSheaf G.left} {hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1}
    (h : IsPolarization (mumfordPicardZeroMap hc))
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    h.groupHom hP = hP.mumfordPicardZeroGroupHom hc := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  ext1
  ext1
  rw [groupHom_hom_hom, hP.homOfNatTrans_mumfordPicardZeroMap hc,
    hP.mumfordPicardZeroGroupHom_hom_hom hc]

attribute [local instance] baseChangeGrpObj

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G]
  {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
  (hφ : IsPolarization φ)
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

include hφ

/-- **A polarization is finite.** If a separated scheme `P` represents `Pic⁰` of a proper group
scheme `G`, then the morphism `G ⟶ P` given by a polarization is finite. -/
theorem isFinite_homOfNatTrans_left [IsProper G.hom] [IsSeparated P.hom] :
    IsFinite ((Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ).left := by
  have := ((Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ).isProper_left
  refine (Over.Hom.isFinite_left_iff_forall_pullback_fromSpecAlgebraicClosure _).mpr fun x ↦ ?_
  let s := S.fromSpecAlgebraicClosure x
  let G' := Over.mk (pullback.fst s G.hom)
  have : IsProper G'.hom := by
    simp only [G', Over.mk_hom]
    infer_instance
  have : IsSeparated ((Over.pullback s).obj P).hom := by
    simp only [Over.pullback_obj_hom]
    infer_instance
  let hP' := rigidifiedPicardZeroFunctorBaseChangeRepresentableBy G s hP
  obtain ⟨L, hc, ha, h⟩ := isPolarization_iff_exists_eq_mumfordPicardZeroMap.mp (hφ.baseChange s)
  have hfin := hP'.isFinite_mumfordPicardZeroMorphism hc (ha.isRelativelyAmple _)
  rw [← homOfNatTrans_mumfordPicardZeroMap, ← h, homOfNatTrans_baseChangePointMap,
    Over.comp_left] at hfin
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite _ _).mp hfin

/-- **A polarization is surjective.** If `P` represents `Pic⁰` of a proper group scheme `G` with
geometrically integral fibres, then the morphism `G ⟶ P` given by a polarization is surjective. -/
theorem surjective_homOfNatTrans_left [IsProper G.hom] [GeometricallyIntegral G.hom] :
    Surjective ((Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ).left := by
  refine Scheme.Hom.surjective_of_geometricPoint_lifts _ fun K _ _ p ↦ ?_
  let p' : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p
  obtain ⟨a, h⟩ := exists_comp_eq_of_homEquiv_comp _ hP φ _
    (homEquiv_comp_homOfNatTrans _ hP φ) p' (hφ.app_mk_surjective (p ≫ P.hom))
  exact ⟨a.left, by simpa only [Over.comp_left, p', Over.homMk_left] using congrArg Over.Hom.left h⟩

/-- **A polarization is an isogeny.** Let `G` be a proper flat group scheme of finite presentation
with geometrically integral fibres, for instance an abelian scheme, and let `P` represent `Pic⁰` of
`G`. If `P` is separated and locally of finite type with geometrically reduced fibres, as the dual
abelian scheme is, then the homomorphism `G ⟶ P` given by a polarization is finite, flat and
surjective. -/
theorem isIsogeny_groupHom [IsProper G.hom] [GeometricallyIntegral G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] [IsSeparated P.hom] [LocallyOfFiniteType P.hom]
    [GeometricallyReduced P.hom] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    IsIsogeny (hφ.groupHom hP) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := hφ.isMonHom_homOfNatTrans hP
  let f := (Functor.RepresentableBy.uliftYoneda.{u + 1} G).homOfNatTrans hP φ
  have := hφ.isFinite_homOfNatTrans_left hP
  have := hφ.surjective_homOfNatTrans_left hP
  have : LocallyOfFinitePresentation (f.left ≫ P.hom) := by rwa [Over.w]
  have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_of_comp _ P.hom
  have := f.flat_left_of_finite_of_surjective
  rw [isIsogeny_iff, groupHom_hom_hom]
  exact ⟨‹_›, ‹_›, ‹_›⟩

end TauCeti.GroupScheme.IsPolarization

/-- **The Mumford homomorphism of a relatively ample line bundle is an isogeny.** Let `G` be a
proper flat group scheme of finite presentation with geometrically integral fibres, and let `P`
represent `Pic⁰` of `G`, separated and locally of finite type with geometrically reduced fibres. If
`L` is relatively ample with trivial cube class, then `φ_L : G ⟶ P` is finite, flat and
surjective. -/
theorem CategoryTheory.Functor.RepresentableBy.isIsogeny_mumfordPicardZeroGroupHom
    {S : Scheme.{u}} {G P : Over S} [GrpObj G]
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
    (ha : (LineBundleClass.mk L).IsRelativelyAmple G.hom) [IsProper G.hom]
    [GeometricallyIntegral G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [IsSeparated P.hom] [LocallyOfFiniteType P.hom] [GeometricallyReduced P.hom] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    IsIsogeny (hP.mumfordPicardZeroGroupHom hc) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  have h := isPolarization_mumfordPicardZeroMap hc ha
  exact h.groupHom_mumfordPicardZeroMap hP ▸ h.isIsogeny_groupHom hP
