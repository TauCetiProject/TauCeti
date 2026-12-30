/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Family
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear

/-!
# The twisting actions in the family of relative character fibers

The pseudofunctor `TauCeti.prescribedCharacterFamily` of relative character fibers `C_R(p)`
prescribes, for each coefficient object `R` and parameter `p`, an action of the monoid `H R` on
`C_R(p)`: an element `g` acts by `M ↦ F R ⊗[F R] M`, twisted by `g`. The monoid `H R` also acts on
`C_R(p)` directly by twists, by `MonoidHom.relativeDiscreteCentralCharacterMonoidalLeftAction`. The
two functors attached to `g` are isomorphic, by `r ⊗ m ↦ r • m`
(`TauCeti.prescribedActionCharacterFamilyIso`).

This file shows that these isomorphisms respect the units and products of the two actions. So they
form a strong transformation with identity component, and an equivariant lift for the action
prescribed by the family is one for the twisting action.

## Main definitions

* `TauCeti.prescribedActionCharacterFamilyTrans`: the strong transformation from the action
  prescribed by the family to the twisting action.
* `TauCeti.RelativeEquivariantLift.twistLift`: the value over `R` of a relative equivariant lift of
  the family, as an equivariant lift for the twisting action of `H R`.
* `TauCeti.RelativeEquivariantLift.twistLiftTransportIso`: its transport functors are those of the
  relative lift.

## Main results

* `TauCeti.RelativeEquivariantLift.twistLiftTransportIso_hom_app_comp_transportId`,
  `TauCeti.RelativeEquivariantLift.twistLiftTransportIso_transportComp_hom_app` and
  `TauCeti.RelativeEquivariantLift.twistLiftTransportIso_transportCommIso`: this identification is
  compatible with identities, composition and the actions.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  and the loop group actions on them.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3 and §10: categories
  attached to local parameters, with loop group actions.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra

universe w v u v₀ u₀ v₁ u₁ u₂

namespace TauCeti

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k} (χ : ∀ R, Γ.obj R → (Subalgebra.center k Λ →ₐ[k] F.obj R))
  (a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ))
  (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)
  (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))
  (hc : ∀ R h, IsCoefficientwiseContinuous fun l ↦ (a R h).symm ((1 : F.obj R) ⊗ₜ[k] l))
  (hz : ∀ R h (z : Subalgebra.center k Λ), a R h ((1 : F.obj R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))
  (R : A) (p : Γ.obj R)

/-- The comparison `r ⊗ m ↦ r • m` of the action in the family with the twists is compatible with
the units of the two actions. -/
private lemma prescribedActionCharacterFamilyIso_inv_app_comp_actionUnitIso_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
      (hz R)
    (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p 1).inv.app M ≫
        (λₗ[Discrete (H.obj R)] M).hom =
      ((prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p).mapId
        ⟨SingleObj.star _⟩).hom.toNatTrans.app M := by
  rw [Pseudofunctor.comp_mapId_eq_mapId']
  refine ObjectProperty.hom_ext _ (twistedBaseChange_hom_ext fun (r : F.obj R) (m : M.obj) ↦ ?_)
  let := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R) (hz R)
  -- Both sides are `r • m`. The unitor in the fiber is that of all modules, by definition.
  exact ((congrArg (λₗ[Discrete (H.obj R)] M).hom.hom.hom
    (prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul χ a hR ha hc hz hχ R p 1 M r m)).trans
      ((a R).actionUnitIso_hom_twistElem (r • m))).trans
    (prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom_hom_tmul χ a hR ha hc hz hχ
      (X := ⟨(monoidInclusion R p).obj (SingleObj.star _)⟩) M
      ((monoidInclusion (H := H) R p).map (𝟙 (SingleObj.star _))).toLoc
      (congrArg Quiver.Hom.toLoc ((monoidInclusion R p).map_id _)) r m).symm

/-- The comparison `r ⊗ m ↦ r • m` of the action in the family with the twists is compatible with
the products of the two actions. -/
private lemma prescribedActionCharacterFamilyIso_inv_app_comp_actionAssocIso_hom (g g' : H.obj R)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
      (hz R)
    (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p (g' * g)).inv.app M ≫
        (αₗ (Discrete.mk g') (Discrete.mk g) M).hom =
      ((prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p).mapComp
          (a := ⟨SingleObj.star _⟩) (b := ⟨SingleObj.star _⟩) (c := ⟨SingleObj.star _⟩)
          ⟨g⟩ ⟨g'⟩).hom.toNatTrans.app M ≫
        (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g').inv.app _ ≫
          (actionLeft (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory
            (Discrete.mk g')).map
              ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g).inv.app M) := by
  rw [Pseudofunctor.comp_mapComp_eq_mapComp']
  refine ObjectProperty.hom_ext _ (twistedBaseChange_hom_ext fun (r : F.obj R) (m : M.obj) ↦ ?_)
  -- The composition isomorphism of the family sends `r ⊗ m` to `r ⊗ (1 ⊗ m)`.
  have h₁ := prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom_hom_tmul
    χ a hR ha hc hz hχ (X := ⟨(monoidInclusion R p).obj (SingleObj.star _)⟩) M
    ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).toLoc
    ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g').toLoc _
    (congrArg Quiver.Hom.toLoc ((monoidInclusion (H := H) R p).map_comp (X := SingleObj.star _)
      (Y := SingleObj.star _) (Z := SingleObj.star _) g g').symm) r m
  let := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R) (hz R)
  let e := prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p
  let φ := ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g)
  -- The comparison at `g'` sends `r ⊗ (1 ⊗ m)` to `r ⊗ m`, viewed in the twist by `g'`.
  have h₂ := (prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul χ a hR ha hc hz hχ R p g'
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).map φ.toLoc).toFunctor.obj M) r
      (twistedBaseChangeTmul a φ.hom 1 m)).trans (congrArg ((a R).twistElem ⟨g'⟩)
        ((smul_twistedBaseChangeTmul a hR φ.hom r 1 m).trans
          (congrArg (fun x : F.obj R ↦ twistedBaseChangeTmul a φ.hom x m) (mul_one r))))
  refine Eq.trans ?_ (congrArg ((e g').inv.app _ ≫ (actionLeft
    (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory (Discrete.mk g')).map
      ((e g).inv.app M)).hom.hom h₁).symm
  -- Both sides are `r • m`, viewed in the twist by `g'` of the twist by `g`. The associator in the
  -- fiber is that of all modules, by definition.
  exact ((congrArg (αₗ (Discrete.mk g') (Discrete.mk g) M).hom.hom.hom
    (prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul χ a hR ha hc hz hχ R p (g' * g) M r
      m)).trans ((a R).actionAssocIso_hom_twistElem ⟨g'⟩ ⟨g⟩ (r • m))).trans
    ((congrArg ((actionLeft (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory
      (Discrete.mk g')).map ((e g).inv.app M)).hom.hom h₂).trans
        (congrArg ((a R).twistElem ⟨g'⟩)
          (prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul χ a hR ha hc hz hχ R p g M r
            m))).symm

/-- **The action prescribed by the family is the twisting action.** The strong transformation, with
identity component, from the action of `H R` on `C_R(p)` prescribed by the family to the
pseudofunctor of the twisting action `MonoidHom.relativeDiscreteCentralCharacterMonoidalLeftAction`.
Its naturality isomorphisms are the inverses of `TauCeti.prescribedActionCharacterFamilyIso`,
`r ⊗ m ↦ r • m`. -/
-- The body is exposed so that the component is definitionally the identity functor, which the
-- statements about the naturality isomorphisms require.
@[expose] noncomputable def prescribedActionCharacterFamilyTrans :
    letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
      (hz R)
    Pseudofunctor.StrongTrans (prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p)
      (pseudofunctor (H.obj R)
        (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :=
  letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
      (hz R)
  { app _ := (𝟭 (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory).toCatHom
    -- Composition with an identity functor on either side is the functor itself, by definition.
    naturality g := Cat.Hom.isoMk (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p
      g.as).symm
    -- The objects of the two pseudofunctors are the fiber only by definition, so the component
    -- lemmas of `Cat` do not apply, and the conditions are checked on objects as terms.
    naturality_naturality η := by
      obtain rfl := LocallyDiscrete.eq_of_hom η
      rw [Subsingleton.elim η (𝟙 _)]
      simp only [PrelaxFunctor.map₂_id]
      ext M
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    naturality_id _ := by
      ext M
      exact (prescribedActionCharacterFamilyIso_inv_app_comp_actionUnitIso_hom
        χ a hR ha hc hz hχ R p M).trans
          ((Category.comp_id _).trans (Category.comp_id _)).symm
    naturality_comp f g := by
      have hid {X Y Z W : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory}
          (s : X ⟶ Y) (t : Y ⟶ Z) (u : Z ⟶ W) :
          s ≫ 𝟙 _ ≫ t ≫ 𝟙 _ ≫ u ≫ 𝟙 _ = s ≫ t ≫ u := by simp
      have h (g g' : H.obj R)
          (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
          (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p (g' * g)).inv.app M ≫
              ((pseudofunctor (H.obj R)
                (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory).mapComp
                  (a := ⟨SingleObj.star _⟩) (b := ⟨SingleObj.star _⟩) (c := ⟨SingleObj.star _⟩)
                  ⟨g⟩ ⟨g'⟩).hom.toNatTrans.app M =
            ((prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p).mapComp
                (a := ⟨SingleObj.star _⟩) (b := ⟨SingleObj.star _⟩) (c := ⟨SingleObj.star _⟩)
                ⟨g⟩ ⟨g'⟩).hom.toNatTrans.app M ≫ 𝟙 _ ≫
              (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g').inv.app _ ≫ 𝟙 _ ≫
                (actionLeft (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory
                  (Discrete.mk g')).map
                    ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g).inv.app M) ≫
                  𝟙 _ :=
        (congrArg (_ ≫ ·) (pseudofunctor_mapComp_hom_toNatTrans_app ..)).trans
          ((prescribedActionCharacterFamilyIso_inv_app_comp_actionAssocIso_hom
            χ a hR ha hc hz hχ R p g g' M).trans (hid _ _ _).symm)
      ext M
      exact h f.as g.as M }

@[simp]
lemma prescribedActionCharacterFamilyTrans_app (x : LocallyDiscrete (SingleObj (H.obj R))) :
    (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p).app x =
      (𝟭 (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory).toCatHom :=
  rfl

/-- The naturality isomorphisms of `TauCeti.prescribedActionCharacterFamilyTrans` are
`r ⊗ m ↦ r • m`. -/
@[simp]
lemma prescribedActionCharacterFamilyTrans_naturality_hom_toNatTrans_app
    {x y : LocallyDiscrete (SingleObj (H.obj R))} (g : x ⟶ y)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    ((prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p).naturality
        g).hom.toNatTrans.app M =
      (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g.as).inv.app M :=
  rfl

/-- The inverse naturality isomorphisms of `TauCeti.prescribedActionCharacterFamilyTrans` are
`m ↦ 1 ⊗ m`. -/
@[simp]
lemma prescribedActionCharacterFamilyTrans_naturality_inv_toNatTrans_app
    {x y : LocallyDiscrete (SingleObj (H.obj R))} (g : x ⟶ y)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    ((prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R p).naturality
        g).inv.toNatTrans.app M =
      (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g.as).hom.app M :=
  rfl

namespace RelativeEquivariantLift

variable {χ a hR ha hc hz hχ}
  (L : RelativeEquivariantLift (prescribedCharacterFamily χ a hR ha hc hz hχ))

/-- **The value of a relative lift over `R`, for the twisting action.** A relative equivariant lift
of the family of character fibers `(R, p) ↦ C_R(p)` gives, for each coefficient object `R`, an
equivariant lift over the category `Γ R` of the actions of `H R` by twists on the categories
`C_R(p)`. -/
-- Exposed so that `twistLiftTransportIso_eq_mapActionsTransportIso` can be stated.
@[expose] noncomputable def twistLift :
    EquivariantGroupoidLift (Γ.obj R) fun p ↦
      letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
        (hz R)
      pseudofunctor (H.obj R)
        (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory :=
  (L.lift R).mapActions (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R) fun _ ↦
    Functor.isEquivalence_refl

/-- The value over `R` for the twisting action is the lift over `R` with its fiber comparisons
followed by `TauCeti.prescribedActionCharacterFamilyTrans`. -/
lemma twistLift_eq_mapActions :
    L.twistLift R = (L.lift R).mapActions
      (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R) fun _ ↦
        Functor.isEquivalence_refl :=
  rfl

/-- The transport functors of the value over `R` for the twisting action are those of the relative
lift over `R`. -/
-- The category of the functors is given explicitly: finding it from the prescribed fibers unfolds
-- the family of character fibers, which is slow.
noncomputable def twistLiftTransportIso {p q : Γ.obj R} (g : p ⟶ q) :
    Iso (C := (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory ⥤
        (relativeDiscreteCentralCharacterModules.{u} (χ R q)).FullSubcategory)
      ((L.twistLift R).transport g) ((L.lift R).transport g) :=
  -- The components of `prescribedActionCharacterFamilyTrans` are identity functors, by definition.
  (L.lift R).mapActionsTransportIso (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R)
    (fun _ ↦ Functor.isEquivalence_refl) g

/-- The identification of the transport functors is the intertwining of
`TauCeti.EquivariantGroupoidLift.mapActions` by the components of
`TauCeti.prescribedActionCharacterFamilyTrans`, which are identity functors. -/
lemma twistLiftTransportIso_eq_mapActionsTransportIso {p q : Γ.obj R} (g : p ⟶ q) :
    L.twistLiftTransportIso R g =
      (L.lift R).mapActionsTransportIso (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R)
        (fun _ ↦ Functor.isEquivalence_refl) g :=
  (rfl)

/-- The identification of the transport functors is compatible with their unit isomorphisms. -/
@[reassoc]
lemma twistLiftTransportIso_hom_app_comp_transportId
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    (L.twistLiftTransportIso R (𝟙 p)).hom.app M ≫ ((L.lift R).transportId p).hom.app M =
      ((L.twistLift R).transportId p).hom.app M := by
  -- The components of `prescribedActionCharacterFamilyTrans` are identity functors, by definition.
  simp only [twistLiftTransportIso_eq_mapActionsTransportIso]
  exact (L.lift R).mapActionsTransportIso_hom_app_comp_map_transportId
    (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R) (fun _ ↦ Functor.isEquivalence_refl)
      p M

/-- The identification of the transport functors is compatible with their composition
isomorphisms. -/
@[reassoc]
lemma twistLiftTransportIso_transportComp_hom_app {p q r : Γ.obj R} (g : p ⟶ q) (h : q ⟶ r)
    (gh : p ⟶ r) (hgh : g ≫ h = gh)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    ((L.twistLift R).transportComp g h gh hgh).hom.app M ≫
        (L.twistLiftTransportIso R gh).hom.app M =
      ((L.twistLift R).transport h).map ((L.twistLiftTransportIso R g).hom.app M) ≫
        (L.twistLiftTransportIso R h).hom.app (((L.lift R).transport g).obj M) ≫
          ((L.lift R).transportComp g h gh hgh).hom.app M := by
  -- As for `twistLiftTransportIso_hom_app_comp_transportId`.
  simp only [twistLiftTransportIso_eq_mapActionsTransportIso]
  exact (L.lift R).mapActionsTransportIso_transportComp_hom_app
    (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R) (fun _ ↦ Functor.isEquivalence_refl)
      g h gh hgh M

/-- The identification of the transport functors commutes with the actions of `H R`, prescribed by
the family on one side and by twists on the other, through the comparison
`TauCeti.prescribedActionCharacterFamilyIso` of the two actions. -/
@[reassoc]
lemma twistLiftTransportIso_transportCommIso {p q : Γ.obj R} (g : p ⟶ q) (b : H.obj R)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) :
    letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R q) (hc R) (hR R)
      (hz R)
    (L.twistLiftTransportIso R g).hom.app
          ((EquivariantGroupoidLift.act (prescribedAction
            (prescribedCharacterFamily χ a hR ha hc hz hχ) R) p b).obj M) ≫
        ((L.lift R).transportCommIso g b).hom.app M ≫
          (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R q b).inv.app
            (((L.lift R).transport g).obj M) =
      ((L.twistLift R).transport g).map
          ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p b).inv.app M) ≫
        ((L.twistLift R).transportCommIso g b).hom.app M ≫
          (actionLeft (relativeDiscreteCentralCharacterModules.{u} (χ R q)).FullSubcategory
            (Discrete.mk b)).map ((L.twistLiftTransportIso R g).hom.app M) := by
  -- As for `twistLiftTransportIso_hom_app_comp_transportId`.
  simp only [twistLiftTransportIso_eq_mapActionsTransportIso]
  exact (L.lift R).mapActionsTransportIso_transportCommIso
    (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R) (fun _ ↦ Functor.isEquivalence_refl)
      g b M

/-- The value over `R` for the twisting action is linear over a ring `S` of scalars precisely when
the relative lift over `R` is. -/
lemma isLinear_twistLift_iff (S : Type*) [CommRing S] [Algebra S (F.obj R ⊗[k] Λ)] :
    (L.twistLift R).IsLinear S ↔ (L.lift R).IsLinear S := by
  rw [twistLift_eq_mapActions]
  let φ := prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ R
  -- The components of `φ` are identity functors, by definition.
  have (p : Γ.obj R) : Functor.Linear S (show EquivariantGroupoidLift.fiber (prescribedAction
      (prescribedCharacterFamily χ a hR ha hc hz hχ) R) p ⥤ EquivariantGroupoidLift.fiber (fun p ↦
        letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
          (hz R)
        pseudofunctor (H.obj R)
          (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) p
      from ((φ p).app ⟨SingleObj.star _⟩).toFunctor) :=
    inferInstanceAs (Functor.Linear S
      (𝟭 (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory))
  exact (L.lift R).isLinear_mapActions_iff S φ _

end RelativeEquivariantLift

end TauCeti
