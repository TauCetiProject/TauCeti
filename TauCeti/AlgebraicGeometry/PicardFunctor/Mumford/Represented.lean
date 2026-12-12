/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme

/-!
# Represented Mumford morphisms

The normalized Mumford family defines a morphism to a represented relative Picard scheme.
When the line bundle has trivial cube class, the family preserves the product of the two
universal projections and the represented morphism is a monoid homomorphism.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, Theorem 5.5.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- The normalized Mumford family mapped to the relative Picard fppf sheaf. -/
def mumfordPicardSheafMap (L : InvertibleSheaf G.left) :
    uliftYoneda.{u + 1}.obj G ⟶
      (relativePicardFppfSheaf G.hom).obj ⋙ forget AddCommGrpCat :=
  mumfordPicardMap L ≫
    Functor.whiskerRight
      (rigidifiedPicardFunctorIso G.hom η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).hom (forget CommGrpCat) ≫
    relativePicardToFppfSheafOfMul G.hom

/-- The Mumford sheaf map is the rigidified family followed by the comparison and sheafification. -/
theorem mumfordPicardSheafMap_app (L : InvertibleSheaf G.left) {T : Over S} (a : T ⟶ G) :
    (mumfordPicardSheafMap L).app (op T) ⟨a⟩ =
      (relativePicardToFppfSheafOfMul G.hom).app (op T)
        (((rigidifiedPicardFunctorIso G.hom η[G].left
          (η[G].w.trans Over.tensorUnit_hom)).hom.app (op T)).hom
            ((mumfordPicardMap L).app (op T) ⟨a⟩)) :=
  (rfl)

/-- The sheafified Mumford family sends the unit point to the zero relative class. -/
@[simp]
theorem mumfordPicardSheafMap_app_one (L : InvertibleSheaf G.left) (T : Over S) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T ⟶ G))
      (Y := ToType ((relativePicardFppfSheaf G.hom).obj.obj (op T)))
      ((mumfordPicardSheafMap L).app (op T)) ⟨(1 : T ⟶ G)⟩ = 0 := by
  rw [mumfordPicardSheafMap_app, mumfordPicardMap_app_one]
  have h := map_one (((rigidifiedPicardFunctorIso G.hom η[G].left
    (η[G].w.trans Over.tensorUnit_hom)).hom.app (op T)).hom)
  exact (congrArg (fun c ↦ (relativePicardToFppfSheafOfMul G.hom).app (op T) c) h).trans
    (relativePicardToFppfSheafOfMul_app_one G.hom)

/-- The product law on rigidified classes gives the product law in the relative Picard sheaf. -/
theorem mumfordPicardSheafMap_app_mul (L : InvertibleSheaf G.left)
    {T : Over S} (a b : T ⟶ G)
    (hmul : (mumfordPicardMap L).app (op T) ⟨a * b⟩ =
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) *
      (mumfordPicardMap L).app (op T) ⟨b⟩) :
    (mumfordPicardSheafMap L).app (op T) ⟨a * b⟩ =
      (mumfordPicardSheafMap L).app (op T) ⟨a⟩ +
        (mumfordPicardSheafMap L).app (op T) ⟨b⟩ := by
  rw [mumfordPicardSheafMap_app, hmul, map_mul, relativePicardToFppfSheafOfMul_app_mul,
    mumfordPicardSheafMap_app, mumfordPicardSheafMap_app]

variable [HasPicardScheme G.hom]

/-- The relative Picard-scheme morphism represented by the normalized Mumford family. -/
def mumfordMorphism (L : InvertibleSheaf G.left) : G ⟶ picardScheme G.hom :=
  (picardSchemeRepresentableBy G.hom).homEquiv.symm
    ((mumfordPicardSheafMap L).app (op G) ⟨𝟙 _⟩)

/-- The Mumford morphism represents the value of the normalized family at the identity map. -/
-- Match the represented class before simplifying the coerced equivalence application.
@[simp↓]
theorem picardSchemeRepresentableBy_homEquiv_mumfordMorphism (L : InvertibleSheaf G.left) :
    (picardSchemeRepresentableBy G.hom).homEquiv (mumfordMorphism L) =
      (mumfordPicardSheafMap L).app (op G) ⟨𝟙 _⟩ :=
  (picardSchemeRepresentableBy G.hom).homEquiv.apply_symm_apply _

/-- Composition with the represented Mumford morphism has the expected classifying formula. -/
-- Match the represented class before simplifying the coerced equivalence application.
@[simp↓]
theorem picardSchemeRepresentableBy_homEquiv_comp_mumfordMorphism
    (L : InvertibleSheaf G.left) {T : Over S} (a : T ⟶ G) :
    (picardSchemeRepresentableBy G.hom).homEquiv (a ≫ mumfordMorphism L) =
      (mumfordPicardSheafMap L).app (op T) ⟨a⟩ := by
  rw [Functor.RepresentableBy.homEquiv_comp, picardSchemeRepresentableBy_homEquiv_mumfordMorphism]
  refine (ConcreteCategory.congr_hom ((mumfordPicardSheafMap L).naturality a.op)
    ⟨𝟙 _⟩).symm.trans ?_
  simp

/-- The Mumford morphism sends the unit point to the zero class. -/
-- Compute the unit value before expanding the general represented formula.
@[simp↓ high]
theorem picardSchemeRepresentableBy_homEquiv_one_comp_mumfordMorphism
    (L : InvertibleSheaf G.left) (T : Over S) :
    (picardSchemeRepresentableBy G.hom).homEquiv ((1 : T ⟶ G) ≫ mumfordMorphism L) = 0 :=
  (picardSchemeRepresentableBy_homEquiv_comp_mumfordMorphism L _).trans
    (mumfordPicardSheafMap_app_one L T)

/-- The represented Mumford morphism is a monoid homomorphism when the line bundle has trivial
cube class. -/
theorem isMonHom_mumfordMorphism_of_cubeClass_eq_one {L : InvertibleSheaf G.left}
    (hL : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    IsMonHom (mumfordMorphism L) := by
  refine isMonHom_of_picardScheme_homEquiv G.hom _ ?_ ?_
  · rw [MonObj.one_eq_one G, picardSchemeRepresentableBy_homEquiv_one_comp_mumfordMorphism]
  · rw [MonObj.mul_eq_mul G,
      picardSchemeRepresentableBy_homEquiv_comp_mumfordMorphism,
      picardSchemeRepresentableBy_homEquiv_comp_mumfordMorphism,
      picardSchemeRepresentableBy_homEquiv_comp_mumfordMorphism]
    exact mumfordPicardSheafMap_app_mul L _ _
      (mumfordPicardMap_app_mul_of_cubeClass_eq_one hL (fst G G) (snd G G))

end

end TauCeti.GroupScheme
