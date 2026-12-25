/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Rigidified
public import TauCeti.AlgebraicGeometry.PicardFunctor.Poincare
import TauCeti.CategoryTheory.Yoneda

/-!
# The degree-zero rigidified Poincaré bundle

A scheme representing the rigidified degree-zero Picard functor carries a rigidified line
bundle. Pulling it back classifies rigidified line bundles of fibrewise degree zero. When the
full Picard scheme exists and rigidified automorphisms are universally trivial, this bundle
is isomorphic as a rigidified bundle to the restriction of the full Poincaré bundle.

## References

* S. Kleiman, *The Picard scheme*, Sections 9.2 and 9.5.
* The Stacks Project, Tag 0B9N.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor.RepresentableBy

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} {hx₀ : x₀ ≫ f = 𝟙 S} {P : Over S}
  (hP : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)

/-- The degree-zero Poincaré bundle, with an actual trivialization along the section. -/
def degreeZeroPoincareLineBundle : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P) :=
  hP.universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) (forget CommGrpCat))

/-- The class of the degree-zero Poincaré bundle is the class of the identity parameter. -/
@[simp]
theorem mk_degreeZeroPoincareLineBundle :
    RigidifiedLineBundleClass.mk (hP.degreeZeroPoincareLineBundle) =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op P) (hP.homEquiv (𝟙 P)) :=
  hP.mk_universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) (forget CommGrpCat))

/-- A pullback of the degree-zero Poincaré bundle gives the class of the parameter. -/
@[simp↓]
theorem mk_pullback_degreeZeroPoincareLineBundle {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g) (hP.degreeZeroPoincareLineBundle)) =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (hP.homEquiv g) :=
  hP.mk_pullback_universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) (forget CommGrpCat)) g

/-- Pullback of the class of the degree-zero Poincaré bundle gives the class of the parameter. -/
@[simp↓]
theorem pullback_mk_degreeZeroPoincareLineBundle {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g)
      (RigidifiedLineBundleClass.mk hP.degreeZeroPoincareLineBundle) =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (hP.homEquiv g) := by
  rw [RigidifiedLineBundleClass.pullback_mk, hP.mk_pullback_degreeZeroPoincareLineBundle]

/-- Pullbacks of the degree-zero Poincaré bundle have fibrewise degree zero. -/
theorem mk_pullback_degreeZeroPoincareLineBundle_mem {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g) (hP.degreeZeroPoincareLineBundle)) ∈
      rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T) := by
  rw [mk_pullback_degreeZeroPoincareLineBundle]
  exact rigidifiedPicardDegreeZeroFunctorι_app_mem f x₀ hx₀ (hP.homEquiv g)

/-- Forgetting the rigidification gives the relative degree-zero Picard class of the parameter. -/
theorem mk_mk_lineBundle_pullback_degreeZeroPoincareLineBundle {T : Over S} (g : T ⟶ P) :
    (QuotientGroup.mk (LineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g)
      (hP.degreeZeroPoincareLineBundle)).lineBundle) :
        (relativePicardPresheaf f).obj (op T)) =
      (relativePicardDegreeZeroFunctorι f).app (op T)
        ((rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app (op T) (hP.homEquiv g)) := by
  rw [← RigidifiedLineBundleClass.toLineBundleClass_mk,
    ← rigidifiedPicardFunctorIso_hom_app_apply, mk_pullback_degreeZeroPoincareLineBundle]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (rigidifiedPicardDegreeZeroToRelative_comp_relativePicardDegreeZeroFunctorι f x₀ hx₀)
    (op T)) (hP.homEquiv g)).symm

/-- Each degree-zero rigidified line bundle is a pullback along a unique parameter, up to an
isomorphism respecting the rigidification. -/
theorem existsUnique_nonempty_rigidifiedIso_pullback_degreeZeroPoincareLineBundle {T : Over S}
    (L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T))
    (hL : RigidifiedLineBundleClass.mk L ∈ rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T)) :
    ∃! g : T ⟶ P,
      Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g)
          (hP.degreeZeroPoincareLineBundle)) L) := by
  simpa only [degreeZeroPoincareLineBundle, ← RigidifiedLineBundleClass.mk_eq_mk_iff] using
    existsUnique_mk_pullback_universalRigidifiedLineBundle_eq
      hP (Functor.whiskerRight (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) (forget CommGrpCat))
      (rigidifiedPicardDegreeZeroFunctorι_app_injective f x₀ hx₀ (op T))
      ⟨rigidifiedPicardDegreeZeroFunctor.mk f x₀ hx₀ (RigidifiedLineBundleClass.mk L) hL,
        rigidifiedPicardDegreeZeroFunctorι_app_mk f x₀ hx₀ _ _⟩

variable [HasPicardScheme f]

/-- The map from the degree-zero representing object to the full Picard scheme, classifying
the underlying line bundle of its universal rigidified line bundle in the fppf sheaf. -/
def degreeZeroPicardToPicardScheme : P ⟶ picardScheme f :=
  hP.homOfNatTrans (picardSchemeRepresentableBy f)
    (Functor.whiskerRight
      (rigidifiedPicardDegreeZeroToRelative f x₀ hx₀ ≫ relativePicardDegreeZeroFunctorι f)
      (forget CommGrpCat) ≫ relativePicardToFppfSheafOfMul f)

/-- At a test parameter the comparison map classifies the underlying line bundle of the
pullback of the degree-zero Poincaré bundle. -/
-- Spell out the simp-normal codomain of the equivalence so the category laws can simplify
-- the parameter before the evaluation rule runs.
@[simp]
theorem picardSchemeRepresentableBy_homEquiv_comp_degreeZeroPicardToPicardScheme
    {T : Over S} (g : T ⟶ P) :
    @DFunLike.coe ((T ⟶ picardScheme f) ≃ ↑((relativePicardFppfSheaf f).obj.obj (op T)))
      (T ⟶ picardScheme f) (fun _ ↦ ↑((relativePicardFppfSheaf f).obj.obj (op T)))
      _ (picardSchemeRepresentableBy f).homEquiv (g ≫ hP.degreeZeroPicardToPicardScheme) =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (LineBundleClass.mk (RigidifiedLineBundle.pullback
          (baseChangeSection_comp_baseChangeMap f x₀ hx₀ g)
          (hP.degreeZeroPoincareLineBundle)).lineBundle)) := by
  rw [degreeZeroPicardToPicardScheme, hP.homEquiv_comp_homOfNatTrans]
  calc
    _ = (relativePicardToFppfSheafOfMul f).app (op T)
        ((relativePicardDegreeZeroFunctorι f).app (op T)
          ((rigidifiedPicardDegreeZeroToRelative f x₀ hx₀).app (op T) (hP.homEquiv g))) := by
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
        TypeCat.ofHom_apply]
    _ = _ := by
      rw [← mk_mk_lineBundle_pullback_degreeZeroPoincareLineBundle hP g,
        relativePicardToFppfSheafOfMul_app_mk]

/-- The comparison map classifies the underlying line bundle of the degree-zero Poincaré
bundle in the relative Picard sheaf. -/
@[simp]
theorem picardSchemeRepresentableBy_homEquiv_degreeZeroPicardToPicardScheme :
    @DFunLike.coe ((P ⟶ picardScheme f) ≃ ↑((relativePicardFppfSheaf f).obj.obj (op P)))
      (P ⟶ picardScheme f) (fun _ ↦ ↑((relativePicardFppfSheaf f).obj.obj (op P)))
      _ (picardSchemeRepresentableBy f).homEquiv hP.degreeZeroPicardToPicardScheme =
      (relativePicardToFppfSheaf f).app (op P) (relativePicardAddPresheafMk f (op P)
        (LineBundleClass.mk (hP.degreeZeroPoincareLineBundle).lineBundle)) := by
  rw [← Category.id_comp hP.degreeZeroPicardToPicardScheme,
    picardSchemeRepresentableBy_homEquiv_comp_degreeZeroPicardToPicardScheme]
  simp only [← RigidifiedLineBundleClass.toLineBundleClass_mk,
    mk_pullback_degreeZeroPoincareLineBundle, mk_degreeZeroPoincareLineBundle]

variable (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)

/-- On every test scheme the comparison map induces inclusion of the degree-zero classes. -/
@[simp↓]
theorem rigidifiedPicardSchemeIso_hom_app_comp_degreeZeroPicardToPicardScheme
    {T : Over S} (g : T ⟶ P) :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨
      g ≫ hP.degreeZeroPicardToPicardScheme⟩ =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (hP.homEquiv g) := by
  rw [rigidifiedPicardSchemeIso_hom_app,
    picardSchemeRepresentableBy_homEquiv_comp_degreeZeroPicardToPicardScheme,
    ← rigidifiedPicardFppfIso_hom_app_mk f x₀ hx₀ hRigid,
    ← mk_pullback_degreeZeroPoincareLineBundle]
  exact Iso.hom_inv_id_apply ((rigidifiedPicardFppfIso f x₀ hx₀ hRigid).app (op T)) _

/-- The comparison map classifies the universal degree-zero rigidified line bundle. -/
@[simp↓]
theorem rigidifiedPicardSchemeIso_hom_app_degreeZeroPicardToPicardScheme :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op P) ⟨
      hP.degreeZeroPicardToPicardScheme⟩ =
      RigidifiedLineBundleClass.mk (hP.degreeZeroPoincareLineBundle) := by
  simpa only [Category.id_comp, ← mk_degreeZeroPoincareLineBundle] using
    rigidifiedPicardSchemeIso_hom_app_comp_degreeZeroPicardToPicardScheme hP hRigid (𝟙 P)

/-- The degree-zero Poincaré bundle is isomorphic to the restriction of the full Poincaré
bundle, with its rigidification preserved. -/
def degreeZeroPoincareLineBundleIso :
    RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (hP.degreeZeroPicardToPicardScheme))
      (poincareLineBundle f x₀ hx₀ hRigid)) (hP.degreeZeroPoincareLineBundle) :=
  Classical.choice (RigidifiedLineBundleClass.mk_eq_mk_iff.mp (by
    rw [mk_pullback_poincareLineBundle,
      rigidifiedPicardSchemeIso_hom_app_degreeZeroPicardToPicardScheme]))

end

end CategoryTheory.Functor.RepresentableBy
