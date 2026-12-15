/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Rigidified
public import TauCeti.AlgebraicGeometry.PicardFunctor.Poincare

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

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} {hx₀ : x₀ ≫ f = 𝟙 S} {P : Over S}
  (hP : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)

/-- The degree-zero Poincaré bundle, with an actual trivialization along the section. -/
def degreeZeroPoincareLineBundle : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P) :=
  representableRigidifiedLineBundle hP (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀)

/-- A pullback of the degree-zero Poincaré bundle gives the class of the parameter. -/
@[simp↓]
theorem mk_pullback_degreeZeroPoincareLineBundle {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ g) (degreeZeroPoincareLineBundle hP)) =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (hP.homEquiv g) :=
  mk_pullback_representableRigidifiedLineBundle hP (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) g

/-- Pullbacks of the degree-zero Poincaré bundle have fibrewise degree zero. -/
theorem mk_pullback_degreeZeroPoincareLineBundle_mem {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ g) (degreeZeroPoincareLineBundle hP)) ∈
      rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T) := by
  rw [mk_pullback_degreeZeroPoincareLineBundle]
  exact rigidifiedPicardDegreeZeroFunctorι_app_mem f x₀ hx₀ (hP.homEquiv g)

/-- Forgetting the rigidification gives the relative degree-zero Picard class of the parameter. -/
theorem mk_mk_lineBundle_pullback_degreeZeroPoincareLineBundle {T : Over S} (g : T ⟶ P) :
    (QuotientGroup.mk (LineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ g)
      (degreeZeroPoincareLineBundle hP)).lineBundle) :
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
theorem existsUnique_rigidifiedIso_pullback_degreeZeroPoincareLineBundle {T : Over S}
    (L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T))
    (hL : RigidifiedLineBundleClass.mk L ∈ rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T)) :
    ∃! g : T ⟶ P,
      Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ g) (degreeZeroPoincareLineBundle hP)) L) := by
  simpa only [degreeZeroPoincareLineBundle, ← RigidifiedLineBundleClass.mk_eq_mk_iff] using
    existsUnique_mk_pullback_representableRigidifiedLineBundle_eq
      hP (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀)
      (rigidifiedPicardDegreeZeroFunctorι_app_injective f x₀ hx₀ (op T))
      ⟨rigidifiedPicardDegreeZeroFunctor.mk f x₀ hx₀ (RigidifiedLineBundleClass.mk L) hL,
        rigidifiedPicardDegreeZeroFunctorι_app_mk f x₀ hx₀ _ _⟩

variable [HasPicardScheme f] (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)

/-- The map from the degree-zero representing object to the full Picard scheme, classifying
its universal rigidified line bundle. -/
def degreeZeroPicardToPicardScheme : P ⟶ picardScheme f :=
  (((rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).app (op P)).inv
    (RigidifiedLineBundleClass.mk (degreeZeroPoincareLineBundle hP))).down

/-- The comparison map classifies the universal degree-zero rigidified line bundle. -/
@[simp↓]
theorem rigidifiedPicardSchemeIso_hom_app_degreeZeroPicardToPicardScheme :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op P) ⟨
      degreeZeroPicardToPicardScheme hP hRigid⟩ =
      RigidifiedLineBundleClass.mk (degreeZeroPoincareLineBundle hP) := by
  rw [degreeZeroPicardToPicardScheme, ULift.up_down]
  exact Iso.inv_hom_id_apply ((rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).app (op P)) _

/-- On every test scheme the comparison map induces inclusion of the degree-zero classes. -/
theorem rigidifiedPicardSchemeIso_hom_app_comp_degreeZeroPicardToPicardScheme
    {T : Over S} (g : T ⟶ P) :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨
      g ≫ degreeZeroPicardToPicardScheme hP hRigid⟩ =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (hP.homEquiv g) := by
  let e := rigidifiedPicardSchemeIso f x₀ hx₀ hRigid
  have hn := ConcreteCategory.congr_hom (e.hom.naturality g.op)
    ⟨degreeZeroPicardToPicardScheme hP hRigid⟩
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    rigidifiedPicardSchemeIso_hom_app_degreeZeroPicardToPicardScheme] at hn
  rw [← mk_pullback_degreeZeroPoincareLineBundle, ← rigidifiedPicardFunctor_map_mk]
  exact hn

/-- Restricting the full Poincaré bundle to the degree-zero parameter scheme gives the same
rigidified class as the degree-zero Poincaré bundle. -/
theorem mk_pullback_poincareLineBundle_degreeZeroPicardToPicardScheme :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ (degreeZeroPicardToPicardScheme hP hRigid))
      (poincareLineBundle f x₀ hx₀ hRigid)) =
      RigidifiedLineBundleClass.mk (degreeZeroPoincareLineBundle hP) := by
  rw [mk_pullback_poincareLineBundle,
    rigidifiedPicardSchemeIso_hom_app_degreeZeroPicardToPicardScheme]

/-- The degree-zero Poincaré bundle is isomorphic to the restriction of the full Poincaré
bundle, with its rigidification preserved. -/
def degreeZeroPoincareLineBundleIso :
    RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ (degreeZeroPicardToPicardScheme hP hRigid))
      (poincareLineBundle f x₀ hx₀ hRigid)) (degreeZeroPoincareLineBundle hP) :=
  Classical.choice (RigidifiedLineBundleClass.mk_eq_mk_iff.mp
    (mk_pullback_poincareLineBundle_degreeZeroPicardToPicardScheme hP hRigid))

end

end TauCeti.AlgebraicGeometry
