/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness
public import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf.LocallyConstant
public import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf.Representability

/-!
# Finite étale covers are the finite locally constant sheaves

Let `S` be a scheme. The sheaf-of-sections functor `TauCeti.FiniteEtaleScheme.toSheaf S` is fully
faithful, its values are locally constant sheaves of finite sets
(`TauCeti.FiniteEtaleScheme.isLocallyConstantIn_toSheaf`), and every such sheaf is isomorphic to
one of its values (`CategoryTheory.Sheaf.IsLocallyConstantIn.exists_toSheaf_iso`). This file
packages these facts as an equivalence of categories
(`TauCeti.FiniteEtaleScheme.locallyConstantSheafEquivalence`).

Through this equivalence an étale path `γ` from a geometric point `x` of `S` to a geometric point
`y`, that is an isomorphism of the geometric fibre functors on finite étale `S`-schemes, transports
the stalks at `x` of finite locally constant sheaves to their stalks at `y`, naturally in the sheaf
(`TauCeti.FiniteEtaleScheme.stalkPathIso`). On germs of sections over a finite étale `S`-scheme
`X`, the transport moves the point of the fibre of `X` along `γ`
(`TauCeti.FiniteEtaleScheme.stalkPathIso_hom_app_germ`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.LocallyConstantSheaf S`: the category of étale sheaves of sets on `S`
  that are locally constant with finite values.
* `TauCeti.FiniteEtaleScheme.locallyConstantSheafEquivalence S`: finite étale `S`-schemes are
  equivalent to finite locally constant étale sheaves of sets on `S`.
* `TauCeti.FiniteEtaleScheme.germ`: the germ, at a point of the geometric fibre of a finite étale
  `S`-scheme `X`, of a section over `X`.
* `TauCeti.FiniteEtaleScheme.stalkPathIso γ`: transport of stalks along an étale path `γ`.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_germ_eq`: every element of a stalk of a finite locally constant
  sheaf is the germ of a section over a finite étale `S`-scheme.
* `TauCeti.FiniteEtaleScheme.stalkPathIso_hom_app_germ`,
  `TauCeti.FiniteEtaleScheme.stalkPathIso_inv_app_germ`: transport along `γ` and back moves the
  point of germs along `γ` and its inverse.
* `TauCeti.FiniteEtaleScheme.stalkPathIso_refl`, `TauCeti.FiniteEtaleScheme.stalkPathIso_trans`:
  transport is compatible with composition of paths.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, Proposition 2.2.
* The Stacks Project, [Tag 03RV](https://stacks.math.columbia.edu/tag/03RV).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable (S : Scheme.{u})

/-- The category of étale sheaves of sets on `S` which are locally constant with finite values. -/
abbrev LocallyConstantSheaf : Type (u + 1) :=
  ObjectProperty.FullSubcategory (Sheaf.IsLocallyConstantIn (Scheme.smallEtaleTopology S)
    (Finite : ObjectProperty (Type u)))

/-- The étale sheaf of sections of a finite étale `S`-scheme, as a finite locally constant
sheaf. -/
@[expose] noncomputable def toLocallyConstantSheaf :
    FiniteEtaleScheme S ⥤ LocallyConstantSheaf S :=
  ObjectProperty.lift _ (toSheaf S) isLocallyConstantIn_toSheaf

/-- Forgetting local constancy of the sheaf of sections of a finite étale scheme gives its sheaf
of sections. -/
@[simp]
theorem toLocallyConstantSheaf_obj_obj (X : FiniteEtaleScheme S) :
    ((toLocallyConstantSheaf S).obj X).obj = (toSheaf S).obj X :=
  (rfl)

instance full_toLocallyConstantSheaf : (toLocallyConstantSheaf S).Full :=
  inferInstanceAs (ObjectProperty.lift _ (toSheaf S) _).Full

instance faithful_toLocallyConstantSheaf : (toLocallyConstantSheaf S).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ (toSheaf S) _).Faithful

instance essSurj_toLocallyConstantSheaf : (toLocallyConstantSheaf S).EssSurj where
  mem_essImage F := by
    obtain ⟨X, ⟨e⟩⟩ := F.property.exists_toSheaf_iso
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩

instance isEquivalence_toLocallyConstantSheaf :
    (toLocallyConstantSheaf S).IsEquivalence where

/-- **Finite étale covers are the finite locally constant sheaves.** Finite étale `S`-schemes are
equivalent to étale sheaves of sets on `S` which are locally constant with finite values, through
the sheaf of sections. -/
@[stacks 03RV, expose]
noncomputable def locallyConstantSheafEquivalence :
    FiniteEtaleScheme S ≌ LocallyConstantSheaf S :=
  (toLocallyConstantSheaf S).asEquivalence

/-- The functor of `locallyConstantSheafEquivalence` is the sheaf of sections. -/
@[simp]
theorem locallyConstantSheafEquivalence_functor :
    (locallyConstantSheafEquivalence S).functor = toLocallyConstantSheaf S :=
  (rfl)

variable {S}

section Stalk

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)

/-- The stalk functor at a geometric point `x`, on finite locally constant sheaves of sets. -/
noncomputable abbrev locallyConstantStalk : LocallyConstantSheaf S ⥤ Type u :=
  ObjectProperty.ι _ ⋙ (Scheme.pointSmallEtale x).sheafFiber

/-- The stalk at `x` of the sheaf of sections of a finite étale scheme is its geometric fibre at
`x`. -/
noncomputable def toLocallyConstantSheafCompStalkIso :
    toLocallyConstantSheaf S ⋙ locallyConstantStalk x ≅ fiber x ⋙ FintypeCat.incl :=
  toSheafCompSheafFiberIso x

/-- The **germ**, at a point `p` of the geometric fibre at `x` of a finite étale `S`-scheme `X`, of
a section over `X` of an étale sheaf on `S`. -/
@[expose] noncomputable def germ {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (Scheme.smallEtaleTopology S) A) :
    F.obj.obj (op ((toEtale S).obj X)) ⟶ (Scheme.pointSmallEtale x).sheafFiber.obj F :=
  (Scheme.pointSmallEtale x).toPresheafFiber ((toEtale S).obj X)
    ((fiberCompInclIso x).hom.app X p) F.obj

/-- `germ` is the germ `GrothendieckTopology.Point.toPresheafFiber` at the lift of `x` attached to
the point of the geometric fibre. -/
theorem germ_def {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (Scheme.smallEtaleTopology S) A) :
    germ x p F = (Scheme.pointSmallEtale x).toPresheafFiber ((toEtale S).obj X)
      ((fiberCompInclIso x).hom.app X p) F.obj :=
  (rfl)

/-- Germs are natural in the sheaf. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_naturality {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]
    {F G : Sheaf (Scheme.smallEtaleTopology S) A} (φ : F ⟶ G) :
    germ x p F ≫ (Scheme.pointSmallEtale x).sheafFiber.map φ = φ.hom.app _ ≫ germ x p G :=
  (Scheme.pointSmallEtale x).toPresheafFiber_naturality φ.hom _ _

/-- The germ at `p` of the restriction of a section along `f` is its germ at the image of `p`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem map_germ {X Y : FiniteEtaleScheme S} (f : X ⟶ Y) (p : (fiber x).obj X)
    {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (Scheme.smallEtaleTopology S) A) :
    F.obj.map ((toEtale S).map f).op ≫ germ x p F = germ x ((fiber x).map f p) F := by
  have h : (fiberCompInclIso x).hom.app Y ((fiber x).map f p) =
      (Scheme.pointSmallEtale x).fiber.map ((toEtale S).map f)
        ((fiberCompInclIso x).hom.app X p) :=
    ConcreteCategory.congr_hom ((fiberCompInclIso x).hom.naturality f) p
  rw [germ_def, germ_def, h]
  exact (Scheme.pointSmallEtale x).toPresheafFiber_w _ _ _

/-- A point of the geometric fibre of `X` corresponds to the germ, at that point, of the
tautological section of the sheaf of sections of `X`. -/
theorem toLocallyConstantSheafCompStalkIso_inv_app_apply (X : FiniteEtaleScheme S)
    (p : (fiber x).obj X) :
    (toLocallyConstantSheafCompStalkIso x).inv.app X p = germ x p ((toSheaf S).obj X) (𝟙 _) :=
  toSheafCompSheafFiberIso_inv_app_apply x X p

/-- The morphism of finite locally constant sheaves attached to a section over a finite étale
scheme. -/
private noncomputable def homOfSection {X : FiniteEtaleScheme S} (F : LocallyConstantSheaf S)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) : (toLocallyConstantSheaf S).obj X ⟶ F :=
  ObjectProperty.homMk ⟨yonedaEquiv.symm s⟩

private theorem locallyConstantStalk_map_homOfSection {X : FiniteEtaleScheme S}
    (F : LocallyConstantSheaf S) (s : F.obj.obj.obj (op ((toEtale S).obj X)))
    (p : (fiber x).obj X) :
    (locallyConstantStalk x).map (homOfSection F s)
      ((toLocallyConstantSheafCompStalkIso x).inv.app X p) = germ x p F.obj s := by
  have h : (toLocallyConstantSheafCompStalkIso x).inv.app X p =
      germ x p ((toSheaf S).obj X) (𝟙 _) :=
    toLocallyConstantSheafCompStalkIso_inv_app_apply x X p
  rw [h]
  refine (germ_naturality_apply x p (homOfSection F s).hom _).trans (congrArg _ ?_)
  exact yonedaEquiv_symm_app_apply s _ _ |>.trans (by simp)

/-- Every element of a stalk of a finite locally constant sheaf is the germ of a section over a
finite étale `S`-scheme. -/
theorem exists_germ_eq (F : LocallyConstantSheaf S) (a : (locallyConstantStalk x).obj F) :
    ∃ (X : FiniteEtaleScheme S) (p : (fiber x).obj X)
      (s : F.obj.obj.obj (op ((toEtale S).obj X))), germ x p F.obj s = a := by
  let X := (toLocallyConstantSheaf S).objPreimage F
  let e : (toLocallyConstantSheaf S).obj X ≅ F := (toLocallyConstantSheaf S).objObjPreimageIso F
  -- The point of the geometric fibre of `X` corresponding to `a`.
  let p : (fiber x).obj X :=
    (toLocallyConstantSheafCompStalkIso x).hom.app X ((locallyConstantStalk x).map e.inv a)
  refine ⟨X, p, yonedaEquiv e.hom.hom.hom, ?_⟩
  have he : homOfSection F (yonedaEquiv e.hom.hom.hom) = e.hom := by
    ext : 2
    exact yonedaEquiv.symm_apply_apply e.hom.hom.hom
  rw [← locallyConstantStalk_map_homOfSection, he]
  have h₁ := ConcreteCategory.congr_hom
    ((toLocallyConstantSheafCompStalkIso x).hom_inv_id_app X) ((locallyConstantStalk x).map e.inv a)
  have h₂ := ConcreteCategory.congr_hom ((locallyConstantStalk x).mapIso e).inv_hom_id a
  exact (congrArg ((locallyConstantStalk x).map e.hom) h₁).trans h₂

/-- Two elements of a stalk of a finite locally constant sheaf are germs, at the same point, of
sections over the same finite étale `S`-scheme. -/
theorem exists_germ_eq₂ (F : LocallyConstantSheaf S) (a b : (locallyConstantStalk x).obj F) :
    ∃ (X : FiniteEtaleScheme S) (p : (fiber x).obj X)
      (s t : F.obj.obj.obj (op ((toEtale S).obj X))),
      germ x p F.obj s = a ∧ germ x p F.obj t = b := by
  obtain ⟨X, p, s, rfl⟩ := exists_germ_eq x F a
  obtain ⟨Y, q, t, rfl⟩ := exists_germ_eq x F b
  obtain ⟨r, rfl, rfl⟩ := exists_fiber_prod x p q
  exact ⟨X ⨯ Y, r, F.obj.obj.map ((toEtale S).map prod.fst).op s,
    F.obj.obj.map ((toEtale S).map prod.snd).op t, map_germ_apply x _ _ _ _,
    map_germ_apply x _ _ _ _⟩

variable {x} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {y : Spec (.of Ω') ⟶ S}
  {Ω'' : Type u} [Field Ω''] [IsSepClosed Ω''] {z : Spec (.of Ω'') ⟶ S}

/-- **Transport of stalks along an étale path.** An étale path `γ` from `x` to `y` identifies the
stalks at `x` and at `y` of finite locally constant étale sheaves of sets, naturally in the sheaf.
On the sheaf of sections of a finite étale scheme it is the component of `γ`. -/
noncomputable def stalkPathIso (γ : EtalePath x y) :
    locallyConstantStalk x ≅ locallyConstantStalk y :=
  ((Functor.whiskeringLeft _ _ _).obj (toLocallyConstantSheaf S)).preimageIso
    (toLocallyConstantSheafCompStalkIso x ≪≫ Functor.isoWhiskerRight γ _ ≪≫
      (toLocallyConstantSheafCompStalkIso y).symm)

/-- On the stalks of the sheaf of sections of a finite étale scheme, which are its geometric fibres,
transport along `γ` is `γ`. -/
theorem stalkPathIso_hom_app_toLocallyConstantSheaf (γ : EtalePath x y) (X : FiniteEtaleScheme S)
    (p : (fiber x).obj X) :
    (stalkPathIso γ).hom.app ((toLocallyConstantSheaf S).obj X)
        ((toLocallyConstantSheafCompStalkIso x).inv.app X p) =
      (toLocallyConstantSheafCompStalkIso y).inv.app X (γ.hom.app X p) := by
  have h := congr_app (((Functor.whiskeringLeft _ _ _).obj
    (toLocallyConstantSheaf S)).map_preimage (toLocallyConstantSheafCompStalkIso x ≪≫
      Functor.isoWhiskerRight γ FintypeCat.incl ≪≫
      (toLocallyConstantSheafCompStalkIso y).symm).hom) X
  have h' := ConcreteCategory.congr_hom h ((toLocallyConstantSheafCompStalkIso x).inv.app X p)
  refine h'.trans (congrArg (fun q ↦ (toLocallyConstantSheafCompStalkIso y).inv.app X
    (γ.hom.app X q)) ?_)
  exact ConcreteCategory.congr_hom ((toLocallyConstantSheafCompStalkIso x).inv_hom_id_app X) p

/-- **Transport along a path moves germs.** The transport along `γ` of the germ at `p` of a section
over a finite étale `S`-scheme `X` is its germ at the image of `p` under `γ`. -/
theorem stalkPathIso_hom_app_germ (γ : EtalePath x y) (F : LocallyConstantSheaf S)
    {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    (stalkPathIso γ).hom.app F (germ x p F.obj s) = germ y (γ.hom.app X p) F.obj s := by
  rw [← locallyConstantStalk_map_homOfSection, ← locallyConstantStalk_map_homOfSection,
    ← stalkPathIso_hom_app_toLocallyConstantSheaf]
  exact ConcreteCategory.congr_hom ((stalkPathIso γ).hom.naturality (homOfSection F s)) _

/-- The inverse transport along `γ` of the germ at `p` of a section over a finite étale `S`-scheme
`X` is its germ at the image of `p` under the inverse of `γ`. -/
theorem stalkPathIso_inv_app_germ (γ : EtalePath x y) (F : LocallyConstantSheaf S)
    {X : FiniteEtaleScheme S} (p : (fiber y).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    (stalkPathIso γ).inv.app F (germ y p F.obj s) = germ x (γ.inv.app X p) F.obj s := by
  have h : γ.hom.app X (γ.inv.app X p) = p := ConcreteCategory.congr_hom (γ.inv_hom_id_app X) p
  refine (((stalkPathIso γ).app F).toEquiv.symm_apply_eq).2 ?_
  exact ((stalkPathIso_hom_app_germ γ F _ s).trans (by rw [h])).symm

/-- Transport along the constant path is the identity. -/
@[simp]
theorem stalkPathIso_refl : stalkPathIso (Iso.refl (fiber x)) = Iso.refl _ := by
  ext F a
  obtain ⟨X, p, s, rfl⟩ := exists_germ_eq x F a
  exact stalkPathIso_hom_app_germ _ F p s

/-- Transport along a composite path is the composite of the transports. -/
@[simp]
theorem stalkPathIso_trans (γ : EtalePath x y) (δ : EtalePath y z) :
    stalkPathIso (γ ≪≫ δ) = stalkPathIso γ ≪≫ stalkPathIso δ := by
  ext F a
  obtain ⟨X, p, s, rfl⟩ := exists_germ_eq x F a
  refine (stalkPathIso_hom_app_germ _ F p s).trans (Eq.symm ?_)
  exact (congrArg _ (stalkPathIso_hom_app_germ γ F p s)).trans (stalkPathIso_hom_app_germ δ F _ s)

end Stalk

end TauCeti.FiniteEtaleScheme
