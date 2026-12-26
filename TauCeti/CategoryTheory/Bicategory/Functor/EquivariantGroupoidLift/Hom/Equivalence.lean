/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Isomorphism
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Equivalences of equivariant lifts

A morphism of lifts is an equivalence: its component functors are equivalences because
its prescribed-fiber comparisons identify their composites with equivalences. The inverse
strong transformation inherits its fiber comparison from the original comparison and the
component counits (`Hom.ofJointInverse`, which applies to any right inverse of the joint
transformation and gives a right inverse of the morphism, `Hom.ofJointInverseCompIso`). The
component units and counits then give compatible modifications.
Thus every morphism is an adjoint equivalence in the native bicategory of lifts.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Chapter 4: strong
  transformations, modifications, and pointwise equivalences.
-/

public section

universe w v u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift.Hom

open CategoryTheory Bicategory Pseudofunctor.StrongTrans

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {actions : Γ → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  {L L' : EquivariantGroupoidLift Γ actions}

/-- Every component of the joint transformation of a lift morphism is an equivalence. -/
instance isEquivalence_joint_app (φ : L.Hom L')
    (x : LocallyDiscrete (Γ × SingleObj H)) : (φ.joint.app x).toFunctor.IsEquivalence := by
  obtain ⟨p, a⟩ := x
  cases a
  exact isEquivalence_jointFunctor φ p

private lemma inverseComparison_hom_as_app
    {K J A : LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
    (R : J ⟶ K) (S : K ⟶ J) (c : J ⟶ A) (d : K ⟶ A)
    (i : S ≫ c ≅ d) (ε : R ≫ S ≅ 𝟙 J) (a : LocallyDiscrete (SingleObj H)) :
    (whiskerLeftIso R i.symm ≪≫ (α_ R S c).symm ≪≫
        whiskerRightIso ε c ≪≫ λ_ c).hom.as.app a =
      R.app a ◁ i.inv.as.app a ≫ (α_ (R.app a) (S.app a) (c.app a)).inv ≫
        ε.hom.as.app a ▷ c.app a ≫ (λ_ (c.app a)).hom := by
  simp

private lemma inverseComparison_inv_as_app
    {K J A : LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
    (R : J ⟶ K) (S : K ⟶ J) (c : J ⟶ A) (d : K ⟶ A)
    (i : S ≫ c ≅ d) (ε : R ≫ S ≅ 𝟙 J) (a : LocallyDiscrete (SingleObj H)) :
    (whiskerLeftIso R i.symm ≪≫ (α_ R S c).symm ≪≫
        whiskerRightIso ε c ≪≫ λ_ c).inv.as.app a =
      (λ_ (c.app a)).inv ≫ ε.inv.as.app a ▷ c.app a ≫
        (α_ (R.app a) (S.app a) (c.app a)).hom ≫ R.app a ◁ i.hom.as.app a := by
  simp only [comp_app, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc,
    whiskerLeftIso_inv, homCategory_comp_as_app, leftUnitor_inv_as_app, Cat.leftUnitor_inv,
    whiskerRight_as_app, associator_hom_as_app, Cat.associator_hom, whiskerLeft_as_app,
    Category.id_comp]
  -- The identity `2`-cell `(λ_ (c.app a)).inv` is typed `c.app a ⟶ 𝟙 _ ≫ c.app a`, so
  -- `Category.id_comp` only applies up to definitional unfolding of the composite.
  exact Category.id_comp _

private lemma inverseCounit_compatibility {C D A : Cat.{v, w}}
    (F : C ⟶ D) (G : D ⟶ C) (E : D ⟶ A) (E₀ : C ⟶ A)
    (i : F ≫ E ≅ E₀) (ε : G ≫ F ⟶ 𝟙 D) (m : G ≫ E₀ ⟶ E)
    (hm : m = G ◁ i.inv ≫ (α_ G F E).inv ≫ ε ▷ E ≫ (λ_ E).hom) :
    ε ▷ E ≫ (λ_ E).hom = (α_ G F E).hom ≫ G ◁ i.hom ≫ m := by
  simp [hm]

private lemma inverseUnit_compatibility {C D A : Cat.{v, w}}
    (F : C ⟶ D) [F.toFunctor.IsEquivalence] (E : D ⟶ A) (E₀ : C ⟶ A)
    (i : F ≫ E ≅ E₀) (η : 𝟙 C ⟶ F ≫ F.toFunctor.inv.toCatHom)
    (hη : η = (Cat.Hom.isoMk F.toFunctor.asEquivalence.unitIso).hom)
    (m : F.toFunctor.inv.toCatHom ≫ E₀ ⟶ E)
    (hm : m = F.toFunctor.inv.toCatHom ◁ i.inv ≫ (α_ F.toFunctor.inv.toCatHom F E).inv ≫
      (Cat.Hom.isoMk F.toFunctor.asEquivalence.counitIso).hom ▷ E ≫ (λ_ E).hom) :
    η ▷ E₀ ≫ (α_ F F.toFunctor.inv.toCatHom E₀).hom ≫ F ◁ m ≫ i.hom = (λ_ E₀).hom := by
  subst hη hm
  let adj := F.toFunctor.asEquivalence.toAdjunction.toCat
  apply (cancel_epi (λ_ E₀).inv).mp
  have h := congrArg (fun m => m ≫ i.hom) (adj.homEquiv₁.symm_apply_apply i.inv)
  simpa only [Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₁_apply, Category.assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc] using! h

/-- A right inverse `S` of the joint transformation of `φ : L.Hom L'`, up to an invertible
modification `ε`, underlies a morphism of lifts `L' ⟶ L`. Its fiber isomorphisms are the inverses
of those of `φ`, followed by `ε`. -/
-- Exposed so that the joint transformation is definitionally `S`, which the statements about the
-- components of its fiber isomorphisms require.
@[expose] noncomputable def ofJointInverse (φ : L.Hom L') (S : L'.joint ⟶ L.joint)
    (ε : S ≫ φ.joint ≅ 𝟙 L'.joint) : L'.Hom L where
  joint := S
  fiberIso p :=
    -- Restricting along `P` preserves composites and identities of strong transformations by
    -- definition, so the restriction of `ε` has the endpoints that the whiskering requires.
    let P := (CategoryTheory.Prod.sectR p (SingleObj H)).toPseudofunctor
    whiskerLeftIso _ (φ.fiberIso p).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((Pseudofunctor.precomp Cat.{v, w} P).map₂Iso ε) _ ≪≫ λ_ _

section ofJointInverse

variable (φ : L.Hom L') (S : L'.joint ⟶ L.joint) (ε : S ≫ φ.joint ≅ 𝟙 L'.joint)

@[simp]
lemma ofJointInverse_joint : (φ.ofJointInverse S ε).joint = S := (rfl)

@[simp]
lemma ofJointInverse_fiberIso_hom_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    ((φ.ofJointInverse S ε).fiberIso p).hom.as.app a =
      S.app ⟨(p, a.as)⟩ ◁ (φ.fiberIso p).inv.as.app a ≫ (α_ _ _ _).inv ≫
        ε.hom.as.app ⟨(p, a.as)⟩ ▷ (L'.comparison p).app a ≫
          (λ_ ((L'.comparison p).app a)).hom := by
  unfold ofJointInverse
  refine (inverseComparison_hom_as_app _ _ _ _ _ _ a).trans ?_
  -- What remains is that the components at `a` of the restrictions of `S`, `φ.joint` and `ε` along
  -- `(Prod.sectR p _).toPseudofunctor` are by definition their components at `⟨(p, a.as)⟩`.
  rfl

@[simp]
lemma ofJointInverse_fiberIso_inv_as_app (p : Γ) (a : LocallyDiscrete (SingleObj H)) :
    ((φ.ofJointInverse S ε).fiberIso p).inv.as.app a =
      (λ_ ((L'.comparison p).app a)).inv ≫
        ε.inv.as.app ⟨(p, a.as)⟩ ▷ (L'.comparison p).app a ≫ (α_ _ _ _).hom ≫
          S.app ⟨(p, a.as)⟩ ◁ (φ.fiberIso p).hom.as.app a := by
  unfold ofJointInverse
  refine (inverseComparison_inv_as_app _ _ _ _ _ _ a).trans ?_
  -- As for `ofJointInverse_fiberIso_hom_as_app`.
  rfl

lemma ofJointInverse_fiberFunctorIso_hom_app (p : Γ) (Y : L'.jointFiber p) :
    ((φ.ofJointInverse S ε).fiberFunctorIso p).hom.app Y =
      (φ.fiberFunctorIso p).inv.app (((φ.ofJointInverse S ε).jointFunctor p).obj Y) ≫
        (L'.fiberEquivalence p).functor.map
          ((ε.hom.as.app ⟨(p, SingleObj.star H)⟩).toNatTrans.app Y) := by
  refine ((φ.ofJointInverse S ε).fiberFunctorIso_hom_app p Y).trans ?_
  refine (congrArg (fun m ↦ m.toNatTrans.app Y)
    (φ.ofJointInverse_fiberIso_hom_as_app S ε p ⟨SingleObj.star H⟩)).trans ?_
  rw [fiberFunctorIso_inv_app]
  -- The unitors and associators of `Cat` have identity components.
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

lemma ofJointInverse_fiberFunctorIso_inv_app (p : Γ) (Y : L'.jointFiber p) :
    ((φ.ofJointInverse S ε).fiberFunctorIso p).inv.app Y =
      (L'.fiberEquivalence p).functor.map
          ((ε.inv.as.app ⟨(p, SingleObj.star H)⟩).toNatTrans.app Y) ≫
        (φ.fiberFunctorIso p).hom.app (((φ.ofJointInverse S ε).jointFunctor p).obj Y) := by
  refine ((φ.ofJointInverse S ε).fiberFunctorIso_inv_app p Y).trans ?_
  refine (congrArg (fun m ↦ m.toNatTrans.app Y)
    (φ.ofJointInverse_fiberIso_inv_as_app S ε p ⟨SingleObj.star H⟩)).trans ?_
  rw [fiberFunctorIso_hom_app]
  -- The unitors and associators of `Cat` have identity components.
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The morphism of lifts `φ.ofJointInverse S ε` is a right inverse of `φ`: the modification `ε` is
compatible with the fiber isomorphisms. -/
noncomputable def ofJointInverseCompIso :
    (φ.ofJointInverse S ε).comp φ ≅ Hom.id L' :=
  isoMk ε (fun p a ↦ by
    simp only [id_fiberIso_hom_as_app, comp_fiberIso_hom_as_app]
    -- Here and below, the components at `a` of the restrictions along
    -- `(Prod.sectR p _).toPseudofunctor` are by definition the components at `⟨(p, a.as)⟩`.
    have h := inverseCounit_compatibility (φ.joint.app ⟨(p, a.as)⟩) (S.app ⟨(p, a.as)⟩)
      ((L'.comparison p).app a) ((L.comparison p).app a) (isoApp (φ.fiberIso p) a)
      (ε.hom.as.app ⟨(p, a.as)⟩) (((φ.ofJointInverse S ε).fiberIso p).hom.as.app a)
      (by simpa only [isoApp_inv] using! φ.ofJointInverse_fiberIso_hom_as_app S ε p a)
    simpa only [isoApp_hom] using! h)

@[simp]
lemma ofJointInverseCompIso_hom_joint : (φ.ofJointInverseCompIso S ε).hom.joint = ε.hom :=
  isoMk_hom_joint _ _

@[simp]
lemma ofJointInverseCompIso_inv_joint : (φ.ofJointInverseCompIso S ε).inv.joint = ε.inv :=
  isoMk_inv_joint _ _

end ofJointInverse

/-- Every morphism of equivariant lifts is an adjoint equivalence. Its forward morphism is
the given morphism, and its inverse uses the chosen quasi-inverses of the component functors.
The unit and counit are the compatible modifications induced by the component units and counits. -/
-- Exposed so that the joint transformation of `inv` is definitionally the chosen pointwise inverse,
-- which the statements of the lemmas below require.
@[expose] noncomputable def equivalence (φ : L.Hom L') : Bicategory.Equivalence L L' where
  hom := φ
  inv := φ.ofJointInverse φ.joint.equivalenceOfIsEquivalence.inv
    φ.joint.equivalenceOfIsEquivalence.counit
  unit := isoMk φ.joint.equivalenceOfIsEquivalence.unit
    (fun p a => by
      simp only [EquivariantGroupoidLift.id_fiberIso, EquivariantGroupoidLift.comp_fiberIso,
        id_fiberIso_hom_as_app, comp_fiberIso_hom_as_app]
      -- As in `ofJointInverseCompIso`, components of restrictions along
      -- `(Prod.sectR p _).toPseudofunctor` at `a` are components at `⟨(p, a.as)⟩` by definition.
      have h := inverseUnit_compatibility (φ.joint.app ⟨(p, a.as)⟩)
        ((L'.comparison p).app a) ((L.comparison p).app a) (isoApp (φ.fiberIso p) a)
        _ (φ.joint.equivalenceOfIsEquivalence_unit_hom_as_app ⟨(p, a.as)⟩)
        (((φ.ofJointInverse _ φ.joint.equivalenceOfIsEquivalence.counit).fiberIso p).hom.as.app a)
        (by simpa only [equivalenceOfIsEquivalence_counit_hom_as_app, isoApp_inv] using!
          φ.ofJointInverse_fiberIso_hom_as_app _ φ.joint.equivalenceOfIsEquivalence.counit p a)
      simpa only [isoApp_hom] using! h)
  counit := φ.ofJointInverseCompIso _ φ.joint.equivalenceOfIsEquivalence.counit
  left_triangle := Iso.ext (Subsingleton.elim _ _)

@[simp]
lemma equivalence_hom (φ : L.Hom L') : φ.equivalence.hom = φ := (rfl)

/-- The joint transformation of the inverse is the chosen pointwise inverse. -/
@[simp]
lemma equivalence_inv_joint (φ : L.Hom L') :
    φ.equivalence.inv.joint = φ.joint.equivalenceOfIsEquivalence.inv := (rfl)

-- Keep the dependent unit/counit and fiber-comparison equations named: ordinary importing
-- simp does not preserve a common normal form for their carriers.
/-- The unit projects to the unit of the joint pointwise equivalence. -/
lemma equivalence_unit_hom_joint (φ : L.Hom L') :
    φ.equivalence.unit.hom.joint = φ.joint.equivalenceOfIsEquivalence.unit.hom :=
  TauCeti.EquivariantGroupoidLift.Hom.isoMk_hom_joint _ _

lemma equivalence_unit_inv_joint (φ : L.Hom L') :
    φ.equivalence.unit.inv.joint = φ.joint.equivalenceOfIsEquivalence.unit.inv :=
  TauCeti.EquivariantGroupoidLift.Hom.isoMk_inv_joint _ _

/-- The counit projects to the counit of the joint pointwise equivalence. -/
lemma equivalence_counit_hom_joint (φ : L.Hom L') :
    φ.equivalence.counit.hom.joint = φ.joint.equivalenceOfIsEquivalence.counit.hom :=
  φ.ofJointInverseCompIso_hom_joint _ _

lemma equivalence_counit_inv_joint (φ : L.Hom L') :
    φ.equivalence.counit.inv.joint = φ.joint.equivalenceOfIsEquivalence.counit.inv :=
  φ.ofJointInverseCompIso_inv_joint _ _

/-- The inverse fiber comparison is induced by the original comparison and component counit. -/
lemma equivalence_inv_fiberIso_hom_as_app (φ : L.Hom L') (p : Γ)
    (a : LocallyDiscrete (SingleObj H)) :
    (φ.equivalence.inv.fiberIso p).hom.as.app a =
      φ.joint.equivalenceOfIsEquivalence.inv.app ⟨(p, a.as)⟩ ◁ (φ.fiberIso p).inv.as.app a ≫
        (α_ _ _ _).inv ≫
        φ.joint.equivalenceOfIsEquivalence.counit.hom.as.app ⟨(p, a.as)⟩ ▷
          (L'.comparison p).app a ≫ (λ_ ((L'.comparison p).app a)).hom :=
  φ.ofJointInverse_fiberIso_hom_as_app _ _ p a

/-- The inverse direction of the inverse fiber comparison. -/
lemma equivalence_inv_fiberIso_inv_as_app (φ : L.Hom L') (p : Γ)
    (a : LocallyDiscrete (SingleObj H)) :
    (φ.equivalence.inv.fiberIso p).inv.as.app a =
      (λ_ ((L'.comparison p).app a)).inv ≫
        φ.joint.equivalenceOfIsEquivalence.counit.inv.as.app ⟨(p, a.as)⟩ ▷
          (L'.comparison p).app a ≫ (α_ _ _ _).hom ≫
        φ.joint.equivalenceOfIsEquivalence.inv.app ⟨(p, a.as)⟩ ◁ (φ.fiberIso p).hom.as.app a :=
  φ.ofJointInverse_fiberIso_inv_as_app _ _ p a

/-- The inverse of the equivalence uses the chosen quasi-inverse on each joint fiber. -/
@[simp]
lemma equivalence_inv_jointFunctor (φ : L.Hom L') (p : Γ) :
    φ.equivalence.inv.jointFunctor p = (φ.jointFunctor p).inv := (rfl)

end TauCeti.EquivariantGroupoidLift.Hom
