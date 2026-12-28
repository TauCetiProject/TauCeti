/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Product
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented

/-!
# Represented products of translation-invariant Picard functors

If `P` and `Q` represent the translation-invariant rigidified Picard functors of two
proper geometrically integral monoid schemes `A` and `B` over a field, `P × Q` represents
the functor for `A × B`. At a test morphism into `P × Q`, the corresponding rigidified
line bundle is the tensor product of the families classified by the two projections,
pulled back along the projections from `A × B`. In particular this gives a rigidified
isomorphism to the normalized universal family over `P × Q`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

section Representatives

variable {K : Type u} [Field K] {A B P Q : Over (Spec (.of K))} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)

variable [IsProper A.hom] [GeometricallyIntegral A.hom]
  [IsProper B.hom] [GeometricallyIntegral B.hom]

/-- The product of the given representatives represents `Pic⁰` of the product. -/
def rigidifiedPicardZeroProductRepresentableBy :
    (rigidifiedPicardZeroFunctor (A ⊗ B) ⋙ forget CommGrpCat).RepresentableBy (P ⊗ Q) :=
  (Functor.Monoidal.RepresentableBy.tensorObj hP hQ).ofIso
    ((Functor.Monoidal.tensorObjComp _ _ (forget CommGrpCat)).symm ≪≫
      Functor.isoWhiskerRight (rigidifiedPicardZeroProductIso A B).symm (forget CommGrpCat))

/-- The class of a parameter is the tensor of the pullbacks of its two projected classes. -/
@[simp]
theorem rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply
    {T : Over (Spec (.of K))} (a : T ⟶ P ⊗ Q) :
    (hP.rigidifiedPicardZeroProductRepresentableBy hQ).homEquiv' a =
      rigidifiedPicardZeroProductPullback A B (op T)
        (hP.homEquiv' (a ≫ fst P Q), hQ.homEquiv' (a ≫ snd P Q)) := by
  -- The product equivalence gives the two parameters before the two comparison isomorphisms act.
  change (rigidifiedPicardZeroProductIso A B).inv.app (op T)
    ((prodComparisonIso (forget CommGrpCat.{u + 1})
      ((rigidifiedPicardZeroFunctor A).obj (op T)) ((rigidifiedPicardZeroFunctor B).obj (op T))).inv
      (hP.homEquiv' (a ≫ fst P Q), hQ.homEquiv' (a ≫ snd P Q))) = _
  rw [← Functor.Monoidal.μ_of_cartesianMonoidalCategory, CommGrpCat.μ_forget_apply]
  exact rigidifiedPicardZeroProductIso_inv_app A B (op T) _

/-- Under the product representation, restriction to the first axis is the first projection
of the representatives. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_lift_id_one :
    hP.rigidifiedPicardZeroPullbackMap (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
      (lift (𝟙 A) (1 : A ⟶ B)) = fst P Q := by
  apply hP.homEquiv'.injective
  rw [hP.homEquiv'_rigidifiedPicardZeroPullbackMap,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply, Category.id_comp, Category.id_comp]
  simpa only [rigidifiedPicardZeroProductRestrict_apply] using
    congrArg _root_.Prod.fst (rigidifiedPicardZeroProductRestrict_pullback A B (op (P ⊗ Q))
      (hP.homEquiv' (fst P Q), hQ.homEquiv' (snd P Q)))

/-- Under the product representation, restriction to the second axis is the second projection
of the representatives. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_lift_one_id :
    hQ.rigidifiedPicardZeroPullbackMap (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
      (lift (1 : B ⟶ A) (𝟙 B)) = snd P Q := by
  apply hQ.homEquiv'.injective
  rw [hQ.homEquiv'_rigidifiedPicardZeroPullbackMap,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply, Category.id_comp, Category.id_comp]
  simpa only [rigidifiedPicardZeroProductRestrict_apply] using
    congrArg _root_.Prod.snd (rigidifiedPicardZeroProductRestrict_pullback A B (op (P ⊗ Q))
      (hP.homEquiv' (fst P Q), hQ.homEquiv' (snd P Q)))

/-- The first projection preserves the group law on the product Picard-zero representative. -/
theorem productRepresentative_isMonHom_fst :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy (P ⊗ Q) _
      (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
    IsMonHom (fst P Q) := by
  simpa only [hP.rigidifiedPicardZeroPullbackMap_lift_id_one hQ] using
    hP.isMonHom_rigidifiedPicardZeroPullbackMap (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
      (lift (𝟙 A) (1 : A ⟶ B))

/-- The second projection preserves the group law on the product Picard-zero representative. -/
theorem productRepresentative_isMonHom_snd :
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    letI := CommGrpObj.ofRepresentableBy (P ⊗ Q) _
      (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
    IsMonHom (snd P Q) := by
  simpa only [hP.rigidifiedPicardZeroPullbackMap_lift_one_id hQ] using
    hQ.isMonHom_rigidifiedPicardZeroPullbackMap (hP.rigidifiedPicardZeroProductRepresentableBy hQ)
      (lift (1 : B ⟶ A) (𝟙 B))

end Representatives

section Family

variable {S : Scheme.{u}} {A B P Q : Over S} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)

/-- Tensor of the two normalized families over `T` obtained from the two parameter morphisms
and the two projections of the source product. -/
def rigidifiedPicardZeroProductFamily {T : Over S} (a : T ⟶ P) (b : T ⟶ Q) :
    RigidifiedLineBundle (baseChangeSection (A ⊗ B).hom η[A ⊗ B].left
      (η[A ⊗ B].w.trans Over.tensorUnit_hom) T) :=
  RigidifiedLineBundle.tensorProduct
    (RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[A ⊗ B].w.trans Over.tensorUnit_hom)
        (η[A].w.trans Over.tensorUnit_hom) (fst A B) (Over.one_hom_left (fst A B)) T).trans
          (Category.id_comp _).symm)
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap A.hom η[A].left _ a)
        hP.rigidifiedPicardZeroUniversalBundle))
    (RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[A ⊗ B].w.trans Over.tensorUnit_hom)
        (η[B].w.trans Over.tensorUnit_hom) (snd A B) (Over.one_hom_left (snd A B)) T).trans
          (Category.id_comp _).symm)
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap B.hom η[B].left _ b)
        hQ.rigidifiedPicardZeroUniversalBundle))

/-- The external tensor product realizes the class classified by the pair of parameters. -/
@[simp]
theorem mk_rigidifiedPicardZeroProductFamily {T : Over S}
    (a : T ⟶ P) (b : T ⟶ Q) :
    RigidifiedLineBundleClass.mk (hP.rigidifiedPicardZeroProductFamily hQ a b) =
      (rigidifiedPicardZeroFunctorι (A ⊗ B)).app (op T)
        (rigidifiedPicardZeroProductPullback A B (op T) (hP.homEquiv' a, hQ.homEquiv' b)) := by
  rw [rigidifiedPicardZeroProductFamily,
    rigidifiedPicardZeroProductPullback_apply, map_mul,
    rigidifiedPicardZeroFunctorPullback_ι_app, rigidifiedPicardZeroFunctorPullback_ι_app,
    ← hP.mk_pullback_rigidifiedPicardZeroUniversalBundle a,
    ← hQ.mk_pullback_rigidifiedPicardZeroUniversalBundle b]
  rw [rigidifiedPicardFunctorPullback_app_mk, rigidifiedPicardFunctorPullback_app_mk]
  exact (RigidifiedLineBundleClass.mk_mul_mk _ _).symm

end Family

variable {K : Type u} [Field K] {A B P Q : Over (Spec (.of K))} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)

variable [IsProper A.hom] [GeometricallyIntegral A.hom]
  [IsProper B.hom] [GeometricallyIntegral B.hom]

/-- Pulling the product universal bundle back along a test morphism gives the external tensor
product of the two projected families, by an isomorphism preserving the unit rigidification. -/
theorem nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle_product
    {T : Over (Spec (.of K))} (a : T ⟶ P ⊗ Q) :
    Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap (A ⊗ B).hom η[A ⊗ B].left _ a)
      (hP.rigidifiedPicardZeroProductRepresentableBy hQ).rigidifiedPicardZeroUniversalBundle)
      (hP.rigidifiedPicardZeroProductFamily hQ (a ≫ fst P Q) (a ≫ snd P Q))) := by
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [CategoryTheory.Functor.RepresentableBy.mk_pullback_rigidifiedPicardZeroUniversalBundle,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply,
    mk_rigidifiedPicardZeroProductFamily]

/-- The normalized universal bundle over the product representative is the tensor product of
the projection pullbacks of the two normalized universal bundles, as a rigidified bundle. -/
theorem nonempty_rigidifiedIso_rigidifiedPicardZeroUniversalBundle_product :
    Nonempty (RigidifiedIso
      (hP.rigidifiedPicardZeroProductRepresentableBy hQ).rigidifiedPicardZeroUniversalBundle
      (hP.rigidifiedPicardZeroProductFamily hQ (fst P Q) (snd P Q))) := by
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [CategoryTheory.Functor.RepresentableBy.mk_rigidifiedPicardZeroUniversalBundle,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply, Category.id_comp, Category.id_comp,
    mk_rigidifiedPicardZeroProductFamily]

end

end CategoryTheory.Functor.RepresentableBy
