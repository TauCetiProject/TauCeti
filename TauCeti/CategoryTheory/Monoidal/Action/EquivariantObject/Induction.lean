/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Induction of equivariant objects

Let a group `G` act on a category `C` with coproducts indexed by `G`. This file constructs the left
adjoint of the functor that forgets the equivariant structure of an equivariant object.

* `TauCeti.EquivariantObject.induction`: the induced object of `X` is `∐ g, g ⊙ₗ X`, where `c`
  carries the summand of `c'` to the summand of `c ⊗ c'` by the inverse of the associator of the
  action (`TauCeti.EquivariantObject.inductionι_inductionIso_hom`).
* `TauCeti.EquivariantObject.inductionHomEquiv`: morphisms from the induced object of `X` to `Y`
  are the morphisms from `X` to the underlying object of `Y`.
* `TauCeti.EquivariantObject.inductionForgetAdjunction`: induction is left adjoint to the
  forgetful functor.

The summand inclusions `inductionι` and their naturality only require a monoid action.
For a group, the action functors are equivalences, so they preserve these coproducts.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7 and §4.15, for equivariant objects and the equivariantization.
-/

public section

noncomputable section

namespace TauCeti.EquivariantObject

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

variable {G : Type*} {C : Type*} [Category* C]

section Summands

variable [Monoid G] [MonoidalLeftAction (Discrete G) C] [HasCoproductsOfShape G C]

/-- The inclusion of the summand of `c` in the coproduct of all twists of `X`. -/
def inductionι (X : C) (c : Discrete G) : c ⊙ₗ X ⟶ ∐ fun g : G ↦ Discrete.mk g ⊙ₗ X :=
  Sigma.ι (fun g : G ↦ Discrete.mk g ⊙ₗ X) c.as

/-- At `Discrete.mk g`, `inductionι` is the coproduct inclusion of `g`. -/
lemma inductionι_mk (X : C) (g : G) :
    inductionι X (Discrete.mk g) = Sigma.ι (fun g : G ↦ Discrete.mk g ⊙ₗ X) g := by
  rfl

/-- Two morphisms from the coproduct of all twists of `X` agree when they agree on each summand. -/
lemma inductionι_hom_ext {X Y : C} {f f' : (∐ fun g : G ↦ Discrete.mk g ⊙ₗ X) ⟶ Y}
    (h : ∀ c, inductionι X c ≫ f = inductionι X c ≫ f') : f = f' :=
  Sigma.hom_ext _ _ fun g ↦ h ⟨g⟩

/-- The inclusions of the summands are natural in the acting element. -/
@[reassoc (attr := simp)]
lemma actionHomLeft_inductionι (X : C) {c c' : Discrete G} (f : c ⟶ c') :
    f ⊵ₗ X ≫ inductionι X c' = inductionι X c := by
  obtain rfl := obj_ext_of_isDiscrete f
  simp [Subsingleton.elim f (𝟙 c)]

/-- The inclusions of the summands are natural in the object. -/
@[reassoc (attr := simp)]
lemma inductionι_map {X Y : C} (f : X ⟶ Y) (c : Discrete G) :
    inductionι X c ≫ Limits.Sigma.map (fun g : G ↦ Discrete.mk g ⊴ₗ f) = c ⊴ₗ f ≫ inductionι Y c :=
  Sigma.ι_map _ _

/-- The components of the morphism from the coproduct of all twists of `X` given by `f : X ⟶ Y`. -/
private lemma inductionι_desc {X : C} (Y : EquivariantObject G C) (f : X ⟶ Y.obj)
    (c : Discrete G) :
    inductionι X c ≫ Sigma.desc (fun g : G ↦ Discrete.mk g ⊴ₗ f ≫ (Y.iso ⟨g⟩).hom) =
      c ⊴ₗ f ≫ (Y.iso c).hom :=
  Sigma.ι_comp_desc _ _

end Summands

section Induction

variable [Group G] [MonoidalLeftAction (Discrete G) C] [HasCoproductsOfShape G C]

/-- The action equivalence preserves the coproduct of all twists of `X`. -/
local instance (c : Discrete G) (X : C) :
    PreservesColimit (Discrete.functor (fun g : G ↦ Discrete.mk g ⊙ₗ X)) (actionLeft C c) := by
  rw [← actionLeftEquivalence_functor C c.as]
  infer_instance

/-- The coproduct of all twists of `X` is isomorphic to its twist by `c`: the summand of `c'` goes
to the summand of `c ⊗ c'`. -/
def inductionIso (X : C) (c : Discrete G) :
    c ⊙ₗ (∐ fun g : G ↦ Discrete.mk g ⊙ₗ X) ≅ ∐ fun g : G ↦ Discrete.mk g ⊙ₗ X :=
  PreservesCoproduct.iso (actionLeft C c) (fun g : G ↦ Discrete.mk g ⊙ₗ X) ≪≫
    Sigma.whiskerEquiv (Equiv.mulLeft c.as) fun g ↦ αₗ c (Discrete.mk g) X

/-- On the twisted summand of `c'`, `inductionIso X c` is the inverse of the associator, followed by
the inclusion of the summand of `c ⊗ c'`. -/
@[reassoc (attr := simp)]
lemma inductionι_inductionIso_hom (X : C) (c c' : Discrete G) :
    c ⊴ₗ inductionι X c' ≫ (inductionIso X c).hom = (αₗ c c' X).inv ≫ inductionι X (c ⊗ c') := by
  have h : (actionLeft C c).map (Sigma.ι (fun g : G ↦ Discrete.mk g ⊙ₗ X) c'.as) ≫
      (PreservesCoproduct.iso (actionLeft C c) fun g : G ↦ Discrete.mk g ⊙ₗ X).hom =
      Sigma.ι (fun g : G ↦ (actionLeft C c).obj (Discrete.mk g ⊙ₗ X)) c'.as := by
    rw [← Iso.eq_comp_inv, PreservesCoproduct.iso_inv, ι_comp_sigmaComparison]
  -- `c ⊴ₗ f` is `(actionLeft C c).map f` by definition, and `c ⊗ c'` is the product in `G`.
  exact ((reassoc_of% h) _).trans (Sigma.ι_comp_map' _ _ _)

/-- Two morphisms from a twist of the coproduct agree when they agree on each twisted summand. -/
private lemma actionHomRight_inductionι_hom_ext {X Y : C} (c : Discrete G)
    {f f' : c ⊙ₗ (∐ fun g : G ↦ Discrete.mk g ⊙ₗ X) ⟶ Y}
    (h : ∀ c', c ⊴ₗ inductionι X c' ≫ f = c ⊴ₗ inductionι X c' ≫ f') : f = f' := by
  exact Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit (actionLeft C c)
    fun g : G ↦ Discrete.mk g ⊙ₗ X) _ _ fun g ↦ h ⟨g⟩

variable (G C) in
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
/-- The induction functor for an action of a group `G` on a category with coproducts indexed by
`G`: it carries `X` to the coproduct of all twists `g ⊙ₗ X`, on which `G` permutes the summands. -/
@[expose, simps]
def induction : C ⥤ EquivariantObject G C where
  obj X :=
    { obj := ∐ fun g : G ↦ Discrete.mk g ⊙ₗ X
      iso c := inductionIso X c
      iso_tensor c c' := by
        refine actionHomRight_inductionι_hom_ext _ fun c'' ↦ ?_
        have h := associator_actionHom c c' c'' X
        have h' := congr(c ⊴ₗ $(inductionι_inductionIso_hom X c' c''))
        simp only [actionHomRight_comp] at h'
        rw [inductionι_inductionIso_hom, tensor_actionHomRight]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h',
          inductionι_inductionIso_hom]
        rw [← actionHomLeft_inductionι X (α_ c c' c'').hom, Iso.inv_comp_eq, ← reassoc_of% h]
        simp }
  map f :=
    { hom := Limits.Sigma.map fun g ↦ Discrete.mk g ⊴ₗ f
      comm c := by
        refine actionHomRight_inductionι_hom_ext c fun c' ↦ ?_
        have h := congr(c ⊴ₗ $(inductionι_map f c'))
        simp only [actionHomRight_comp] at h
        simp [reassoc_of% h] }
  map_id X := by
    apply hom_ext
    simp only [id_hom, actionHomRight_id, Limits.Sigma.map_id]
  map_comp f g := by
    apply hom_ext
    simp only [comp_hom, actionHomRight_comp, Limits.Sigma.map_comp_map]

/-- For an equivariant object `Y`, a morphism from the coproduct of all twists of `X` to `Y` that is
compatible with the action is determined by its component at the unit. -/
private lemma inductionι_comp_eq {X : C} {Y : EquivariantObject G C}
    (φ : (∐ fun g : G ↦ Discrete.mk g ⊙ₗ X) ⟶ Y.obj)
    (hφ : ∀ c, c ⊴ₗ φ ≫ (Y.iso c).hom = (inductionIso X c).hom ≫ φ) (c : Discrete G) :
    c ⊴ₗ ((λₗ X).inv ≫ inductionι X (𝟙_ _) ≫ φ) ≫ (Y.iso c).hom = inductionι X c ≫ φ := by
  rw [← cancel_epi ((ρ_ c).hom ⊵ₗ X), actionHomLeft_inductionι_assoc]
  simp only [rightUnitor_actionHom, actionHomRight_comp, Category.assoc, hφ,
    inductionι_inductionIso_hom_assoc, actionHomRight_hom_inv_assoc, Iso.hom_inv_id_assoc]

/-- The morphism from the coproduct of all twists of `X` given by `f : X ⟶ Y` is compatible with
the action. -/
private lemma actionHomRight_desc {X : C} (Y : EquivariantObject G C) (f : X ⟶ Y.obj)
    (c : Discrete G) :
    c ⊴ₗ Sigma.desc (fun g : G ↦ Discrete.mk g ⊴ₗ f ≫ (Y.iso ⟨g⟩).hom) ≫ (Y.iso c).hom =
      (inductionIso X c).hom ≫
        Sigma.desc (fun g : G ↦ Discrete.mk g ⊴ₗ f ≫ (Y.iso ⟨g⟩).hom) := by
  refine actionHomRight_inductionι_hom_ext c fun c' ↦ ?_
  have h := congr(c ⊴ₗ $(inductionι_desc Y f c'))
  simp only [actionHomRight_comp] at h
  rw [reassoc_of% h, inductionι_inductionIso_hom_assoc, inductionι_desc]
  simp [Y.iso_tensor]

/-- Morphisms of equivariant objects from the induced object of `X` to `Y` are the morphisms from
`X` to the underlying object of `Y`. -/
def inductionHomEquiv (X : C) (Y : EquivariantObject G C) :
    ((induction G C).obj X ⟶ Y) ≃ (X ⟶ Y.obj) where
  toFun f := (λₗ X).inv ≫ inductionι X (𝟙_ _) ≫ f.hom
  invFun f :=
    { hom := Sigma.desc fun g ↦ Discrete.mk g ⊴ₗ f ≫ (Y.iso ⟨g⟩).hom
      comm c := by exact actionHomRight_desc Y f c }
  left_inv f := hom_ext (inductionι_hom_ext fun c ↦
    (inductionι_desc Y _ c).trans (inductionι_comp_eq f.hom f.comm c))
  right_inv f := by
    have h : (λₗ X).inv ≫ inductionι X (𝟙_ _) ≫
        Sigma.desc (fun g : G ↦ Discrete.mk g ⊴ₗ f ≫ (Y.iso ⟨g⟩).hom) = f := by
      rw [inductionι_desc]
      simp
    -- The underlying object of the induced object is this coproduct by definition.
    exact h

/-- The morphism `X ⟶ Y` that corresponds to `f` is the component of `f` at the unit. -/
lemma inductionHomEquiv_apply (X : C) (Y : EquivariantObject G C) (f : (induction G C).obj X ⟶ Y) :
    inductionHomEquiv X Y f = (λₗ X).inv ≫ inductionι X (𝟙_ _) ≫ f.hom := by
  rfl

/-- On the summand of `c`, the morphism of equivariant objects that corresponds to `f : X ⟶ Y` is
the twist of `f` by `c`, followed by the isomorphism `c ⊙ₗ Y ≅ Y`. -/
@[simp]
lemma inductionι_inductionHomEquiv_symm_hom (X : C) (Y : EquivariantObject G C) (f : X ⟶ Y.obj)
    (c : Discrete G) :
    inductionι X c ≫ ((inductionHomEquiv X Y).symm f).hom = c ⊴ₗ f ≫ (Y.iso c).hom :=
  inductionι_desc Y f c

/-- The component formula for the inverse bijection after postcomposition in `C`. -/
@[simp]
lemma inductionι_inductionHomEquiv_symm_hom_assoc (X : C) (Y : EquivariantObject G C)
    (f : X ⟶ Y.obj) (c : Discrete G) {Z : C} (h : Y.obj ⟶ Z) :
    inductionι X c ≫ ((inductionHomEquiv X Y).symm f).hom ≫ h =
      c ⊴ₗ f ≫ (Y.iso c).hom ≫ h := by
  -- The middle object is definitionally the coproduct, so specify the maps for associativity.
  calc
    _ = (inductionι X c ≫ ((inductionHomEquiv X Y).symm f).hom) ≫ h :=
      (Category.assoc (inductionι X c) ((inductionHomEquiv X Y).symm f).hom h).symm
    _ = (c ⊴ₗ f ≫ (Y.iso c).hom) ≫ h :=
      congrArg (· ≫ h) (inductionι_inductionHomEquiv_symm_hom X Y f c)
    _ = _ := Category.assoc _ _ _

/-- The inverse bijection is natural in the source. -/
private lemma inductionHomEquiv_symm_comp {X' X : C} {Y : EquivariantObject G C} (f : X' ⟶ X)
    (g : X ⟶ Y.obj) :
    (inductionHomEquiv X' Y).symm (f ≫ g) =
      (induction G C).map f ≫ (inductionHomEquiv X Y).symm g :=
  hom_ext (inductionι_hom_ext fun c ↦ by
    have h : c ⊴ₗ (f ≫ g) ≫ (Y.iso c).hom =
        c ⊴ₗ f ≫ inductionι X c ≫ ((inductionHomEquiv X Y).symm g).hom := by
      rw [inductionι_inductionHomEquiv_symm_hom, actionHomRight_comp_assoc]
    -- The underlying map of `(induction G C).map f` is the map of coproducts by definition.
    exact (inductionι_inductionHomEquiv_symm_hom X' Y (f ≫ g) c).trans
      (h.trans (inductionι_map_assoc f c _).symm))

variable (G C) in
/-- Induction is left adjoint to the functor forgetting the equivariant structure. -/
def inductionForgetAdjunction : induction G C ⊣ forget G C :=
  .mkOfHomEquiv
    { homEquiv := inductionHomEquiv
      homEquiv_naturality_left_symm f g := inductionHomEquiv_symm_comp f g
      homEquiv_naturality_right {X _ _} f g :=
        (congrArg ((λₗ X).inv ≫ ·) (Category.assoc (inductionι X (𝟙_ _)) f.hom g.hom).symm).trans
          (Category.assoc _ _ _).symm }

/-- The bijection of `inductionForgetAdjunction` on morphisms is `inductionHomEquiv`. -/
@[simp]
lemma inductionForgetAdjunction_homEquiv (X : C) (Y : EquivariantObject G C) :
    (inductionForgetAdjunction G C).homEquiv X Y = inductionHomEquiv X Y := by
  exact congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) X Y

end Induction

end TauCeti.EquivariantObject
