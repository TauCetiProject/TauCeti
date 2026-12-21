/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Orbits of an internal monoid action

In a cartesian monoidal category with coequalizers, the orbit object is the coequalizer
of the projection and the action. Its universal property identifies morphisms out of the
orbit object with equivariant morphisms to a trivial action.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (G : C) [MonObj G]

/-- Give any object the trivial action of the internal monoid `G`. -/
-- The map and action formulas use the carrier equation in their types.
@[expose]
def trivialActionFunctor : C ⥤ Mod C G where
  obj X := { X, mod := ModObj.trivialAction G X }
  map f := Mod.Hom.mk' f (whiskerLeft_snd G f).symm
  map_id _ := Mod.hom_ext _ _ rfl
  map_comp _ _ := Mod.hom_ext _ _ rfl

/-- The trivial action has the original object as carrier. -/
@[simp]
lemma trivialActionFunctor_obj_X (Y : C) : ((trivialActionFunctor G).obj Y).X = Y := rfl

/-- Giving an object the trivial action does not change its underlying maps. -/
@[simp]
lemma trivialActionFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((trivialActionFunctor G).map f).hom = f := rfl

/-- The structure map of a trivial action forgets the acting element. -/
@[simp]
lemma trivialActionFunctor_obj_smul (Y : C) :
    ((trivialActionFunctor G).obj Y).mod.smul = snd G Y := rfl

/-- Every morphism between objects with trivial action is equivariant. -/
def fullyFaithfulTrivialActionFunctor : (trivialActionFunctor G).FullyFaithful where
  preimage f := f.hom
  map_preimage _ := Mod.hom_ext _ _ rfl
  preimage_map _ := rfl

/-- A morphism to a trivial action coequalizes the projection and the action. -/
lemma invariant_of_trivialAction {X : Mod C G} {Y : C}
    (f : X ⟶ (trivialActionFunctor G).obj Y) :
    snd G X.X ≫ f.hom = γ[G,X.X] ≫ f.hom :=
  (whiskerLeft_snd G f.hom).symm.trans f.isModHom.smul_hom.symm

variable [HasCoequalizers C]

/-- The orbits functor takes the coequalizer of the projection and the action. -/
def orbits : Mod C G ⥤ C where
  obj X := coequalizer (snd G X.X) γ[G,X.X]
  map {X Y} f := coequalizer.desc
    (f.hom ≫ coequalizer.π (snd G Y.X) γ[G,Y.X]) (by
      have hf : γ[G,X.X] ≫ f.hom = G ◁ f.hom ≫ γ[G,Y.X] := IsModHom.smul_hom
      rw [← Category.assoc, ← whiskerLeft_snd, Category.assoc, coequalizer.condition,
        ← Category.assoc, ← hf, Category.assoc])
  map_id X := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc, Mod.id_hom', Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc, Mod.comp_hom', Category.assoc, coequalizer.π_desc_assoc,
      Category.assoc, coequalizer.π_desc]

/-- The quotient map to orbits. -/
def orbitπ (X : Mod C G) : X.X ⟶ (orbits G).obj X :=
  coequalizer.π (snd G X.X) γ[G,X.X]

/-- The quotient to the orbit object is an epimorphism. -/
instance epi_orbitπ (X : Mod C G) : Epi (orbitπ G X) :=
  inferInstanceAs (Epi (coequalizer.π (snd G X.X) γ[G,X.X]))

/-- Orbit maps commute with equivariant morphisms. -/
@[reassoc (attr := simp)]
lemma orbitπ_map {X Y : Mod C G} (f : X ⟶ Y) :
    orbitπ G X ≫ (orbits G).map f = f.hom ≫ orbitπ G Y :=
  coequalizer.π_desc _ _

/-- Acting by `G` does not change the orbit. -/
@[reassoc]
lemma smul_orbitπ (X : Mod C G) : γ[G,X.X] ≫ orbitπ G X = snd G X.X ≫ orbitπ G X :=
  (coequalizer.condition _ _).symm

/-- The orbit projection coequalizes the projection and the action. -/
abbrev orbitsCofork (X : Mod C G) : Cofork (snd G X.X) γ[G,X.X] :=
  Cofork.ofπ (orbitπ G X) (smul_orbitπ G X).symm

/-- The orbit cofork exhibits the orbit object as the coequalizer. -/
def isColimitOrbitsCofork (X : Mod C G) : IsColimit (orbitsCofork G X) :=
  coequalizerIsCoequalizer _ _

/-- The bijection between maps from orbits and equivariant maps to a trivial action. -/
def orbitsHomEquiv (X : Mod C G) (Y : C) :
    ((orbits G).obj X ⟶ Y) ≃ (X ⟶ (trivialActionFunctor G).obj Y) where
  toFun f := Mod.Hom.mk' (orbitπ G X ≫ f) (by
    rw [trivialActionFunctor_obj_smul]
    refine (smul_orbitπ_assoc G X f).trans ?_
    exact (whiskerLeft_snd G _).symm)
  invFun f := coequalizer.desc f.hom (invariant_of_trivialAction G f)
  left_inv f := by
    apply coequalizer.hom_ext
    exact coequalizer.π_desc _ _
  right_inv f := Mod.hom_ext _ _ (coequalizer.π_desc _ _)

/-- The forward map is precomposition with the quotient. -/
@[simp]
lemma orbitsHomEquiv_apply_hom (X : Mod C G) (Y : C) (f : (orbits G).obj X ⟶ Y) :
    (orbitsHomEquiv G X Y f).hom = orbitπ G X ≫ f := (rfl)

/-- The inverse bijection is descent along the quotient. -/
@[reassoc (attr := simp)]
lemma orbitπ_orbitsHomEquiv_symm (X : Mod C G) (Y : C)
    (f : X ⟶ (trivialActionFunctor G).obj Y) :
    orbitπ G X ≫ (orbitsHomEquiv G X Y).symm f = f.hom :=
  coequalizer.π_desc _ _

/-- Taking orbits is left adjoint to giving an object the trivial action. -/
def orbitsAdjunction : orbits G ⊣ trivialActionFunctor G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := orbitsHomEquiv G
      homEquiv_naturality_left_symm := by
        intro X Y Z f g
        apply (cancel_epi (orbitπ G X)).mp
        rw [orbitπ_orbitsHomEquiv_symm, orbitπ_map_assoc, orbitπ_orbitsHomEquiv_symm,
          Mod.comp_hom']
        rfl
      homEquiv_naturality_right := by
        intro X Y Z f g
        apply Mod.hom_ext
        rw [orbitsHomEquiv_apply_hom, Mod.comp_hom', orbitsHomEquiv_apply_hom,
          trivialActionFunctor_map_hom]
        exact (Category.assoc _ _ _).symm }

/-- The unit of the adjunction is the quotient map. -/
@[simp]
lemma orbitsAdjunction_unit_app_hom (X : Mod C G) :
    ((orbitsAdjunction G).unit.app X).hom = orbitπ G X := by
  rw [← Adjunction.homEquiv_id, orbitsAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (orbitsHomEquiv_apply_hom G X _ _).trans (Category.comp_id _)

/-- The counit inverts the quotient map of a trivial action. -/
@[reassoc (attr := simp)]
lemma orbitπ_orbitsAdjunction_counit_app (X : C) :
    orbitπ G ((trivialActionFunctor G).obj X) ≫ (orbitsAdjunction G).counit.app X = 𝟙 X := by
  rw [← Adjunction.homEquiv_symm_id, orbitsAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact orbitπ_orbitsHomEquiv_symm G _ _ _

end CategoryTheory.Mod
