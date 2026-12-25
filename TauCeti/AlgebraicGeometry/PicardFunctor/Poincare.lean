/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf

/-!
# The rigidified Poincaré line bundle

Assume the relative Picard fppf sheaf is represented by a Picard scheme
(`HasPicardScheme f`) and every base change has trivial rigidified automorphisms.
The Picard scheme then represents rigidified line-bundle classes. Its identity
morphism is the universal point and specifies a rigidified line bundle on the universal
base change. Pullback along a morphism to the Picard scheme gives the class represented
by that morphism.

## References

* S. Kleiman, *The Picard scheme*, Section 9.2.
* The Stacks Project, Tag 0B9N.
-/

public section

open CategoryTheory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
  (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀)

/-- If the relative Picard fppf sheaf has a representing scheme and rigidified automorphisms
are trivial on every base change, the Picard scheme represents rigidified
line-bundle classes. -/
def rigidifiedPicardSchemeIso [HasPicardScheme f] :
    uliftYoneda.{u + 1}.obj (picardScheme f) ≅
      rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat :=
  picardSchemeIso f ≪≫
    (Functor.isoWhiskerRight (rigidifiedPicardFppfIso f x₀ hx₀ hRigid) (forget AddCommGrpCat)).symm

variable [HasPicardScheme f]

/-- The class of a morphism to the Picard scheme is its relative Picard section read
as a rigidified line-bundle class. -/
theorem rigidifiedPicardSchemeIso_hom_app (T : (Over S)ᵒᵖ)
    (φ : ULift.{u + 1} (T.unop ⟶ picardScheme f)) :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app T φ =
      (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv.app T
        ((picardSchemeRepresentableBy f).homEquiv φ.down) := by
  -- The two forgetful functors act identically on the underlying maps of the comparison.
  change (rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv.app T
      ((picardSchemeIso f).hom.app T φ) = _
  rw [picardSchemeIso_hom_app]

/-- The unit section of the Picard scheme classifies the trivial rigidified line bundle. -/
@[simp↓]
theorem rigidifiedPicardSchemeIso_hom_app_one (T : Over S) :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨(1 : T ⟶ picardScheme f)⟩ =
      (1 : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) := by
  rw [rigidifiedPicardSchemeIso_hom_app, picardSchemeRepresentableBy_homEquiv_one]
  exact map_zero ((rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv.app (op T)).hom

/-- The group law of the Picard scheme corresponds to tensor product of rigidified
line-bundle classes. -/
@[simp↓]
theorem rigidifiedPicardSchemeIso_hom_app_mul {T : Over S} (φ ψ : T ⟶ picardScheme f) :
    (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨φ * ψ⟩ =
      (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨φ⟩ *
        (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨ψ⟩ := by
  simp only [rigidifiedPicardSchemeIso_hom_app, picardSchemeRepresentableBy_homEquiv_mul]
  exact map_add ((rigidifiedPicardFppfIso f x₀ hx₀ hRigid).inv.app (op T)).hom _ _

/-- The Picard scheme represents the functor of rigidified classes. -/
def rigidifiedPicardSchemeRepresentableBy :
    (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy (picardScheme f) :=
  (Functor.RepresentableBy.equivUliftYonedaIso _ _).symm (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid)

/-- The representing equivalence evaluates the rigidified Picard isomorphism on the lifted
parameter morphism. -/
@[simp↓]
theorem rigidifiedPicardSchemeRepresentableBy_homEquiv {T : Over S} (φ : T ⟶ picardScheme f) :
    (rigidifiedPicardSchemeRepresentableBy f x₀ hx₀ hRigid).homEquiv φ =
      (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨φ⟩ := (rfl)

/-- A representative of the universal rigidified line-bundle class on
`picardScheme f ×_S X`. Its rigidification is along the base-changed section. -/
def poincareLineBundle :
    RigidifiedLineBundle (baseChangeSection f x₀ hx₀ (picardScheme f)) :=
  (rigidifiedPicardSchemeRepresentableBy f x₀ hx₀ hRigid).universalRigidifiedLineBundle (𝟙 _)

/-- The class of the Poincaré bundle corresponds to the identity morphism of
`picardScheme f`, the universal point. -/
@[simp]
theorem mk_poincareLineBundle :
    RigidifiedLineBundleClass.mk (poincareLineBundle f x₀ hx₀ hRigid) =
      (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op (picardScheme f)) ⟨𝟙 _⟩ :=
  ((rigidifiedPicardSchemeRepresentableBy f x₀ hx₀ hRigid).mk_universalRigidifiedLineBundle
    (𝟙 _)).trans
    (rigidifiedPicardSchemeRepresentableBy_homEquiv f x₀ hx₀ hRigid _)

/-- Pulling the Poincaré bundle back along a morphism to the Picard scheme gives the
rigidified line-bundle class classified by that morphism. -/
@[simp↓]
theorem mk_pullback_poincareLineBundle {T : Over S} (φ : T ⟶ picardScheme f) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ) (poincareLineBundle f x₀ hx₀ hRigid)) =
      (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨φ⟩ :=
  let R := rigidifiedPicardSchemeRepresentableBy f x₀ hx₀ hRigid
  (R.mk_pullback_universalRigidifiedLineBundle (𝟙 _) φ).trans
    (rigidifiedPicardSchemeRepresentableBy_homEquiv f x₀ hx₀ hRigid φ)

/-- Pullback of the class of the Poincaré bundle gives the class classified by the morphism. -/
@[simp↓]
theorem pullback_mk_poincareLineBundle {T : Over S} (φ : T ⟶ picardScheme f) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ)
      (RigidifiedLineBundleClass.mk (poincareLineBundle f x₀ hx₀ hRigid)) =
      (rigidifiedPicardSchemeIso f x₀ hx₀ hRigid).hom.app (op T) ⟨φ⟩ := by
  rw [RigidifiedLineBundleClass.pullback_mk, mk_pullback_poincareLineBundle]

/-- A rigidified line bundle has a unique classifying morphism to the Picard scheme.
The pullback of the Poincaré bundle along this morphism has the prescribed rigidified class. -/
theorem existsUnique_mk_pullback_poincareLineBundle_eq_mk {T : Over S}
    (L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    ∃! φ : T ⟶ picardScheme f, RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ) (poincareLineBundle f x₀ hx₀ hRigid)) =
      RigidifiedLineBundleClass.mk L :=
  let R := rigidifiedPicardSchemeRepresentableBy f x₀ hx₀ hRigid
  R.existsUnique_mk_pullback_universalRigidifiedLineBundle_eq (𝟙 _)
    Function.injective_id ⟨RigidifiedLineBundleClass.mk L, rfl⟩

end

end TauCeti.AlgebraicGeometry
