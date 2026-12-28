/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Functoriality of the presheaves of morphisms in both variables

For a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` and objects `M N` of its fibre over `S`,
Mathlib's presheaf of local morphisms `F.presheafHom M N` on `Over S` is contravariant in `M` and
covariant in `N`: morphisms `φ : M' ⟶ M` and `ψ : N ⟶ N'` act on a local morphism
`p : t^* M ⟶ t^* N` over `t : T ⟶ S` by `t^* φ ≫ p ≫ t^* ψ`
(`Pseudofunctor.presheafHomMap`), precomposition with `φ` (`Pseudofunctor.presheafHomPrecomp`)
followed by postcomposition with `ψ` (`Pseudofunctor.presheafHomPostcomp`). This is compatible
with identities and composition, and for isomorphisms `e : M ≅ M'` and `e' : N ≅ N'` it gives an
isomorphism of presheaves `F.presheafHom M N ≅ F.presheafHom M' N'`
(`Pseudofunctor.presheafHomIso`), and of sheaves when `F` is a prestack
(`Pseudofunctor.sheafHomIso`), compatible with identities, composites and inverses of
isomorphisms. The functors `presheafHomBifunctor` and `sheafHomBifunctor` package this action
in both endpoints.

## Main declarations

* `CategoryTheory.Pseudofunctor.presheafHomBifunctor` and
  `CategoryTheory.Pseudofunctor.sheafHomBifunctor`: the functors of both endpoints.
* `CategoryTheory.Pseudofunctor.presheafHomPrecomp φ N`, with `presheafHomPrecomp_app_apply` and
  `presheafHomPrecomp_id`.
* `CategoryTheory.Pseudofunctor.presheafHomMap φ ψ`, with `presheafHomMap_app_apply`,
  `presheafHomMap_id`, `presheafHomMap_comp` and `presheafHomMap_id_left`.
* `CategoryTheory.Pseudofunctor.presheafHomIso e e'` and
  `CategoryTheory.Pseudofunctor.sheafHomIso J e e'`, with their `_refl`, `_trans` and `_symm`
  lemmas.
* `CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_comp` and
  `CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_id`: the identification of the
  restricted presheaf of morphisms with that of the pullbacks is coherent for composites and
  identities of the base, through the comparison isomorphisms of `F` in both variables.
* `CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_app_map_mapObjMkIdHom` and
  `CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_app_presheafHomObjHomEquiv`: the same
  identification on sections over the terminal object of the smaller slice.
-/

public section

universe v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C}

/-- **Precomposition with a morphism `φ : M' ⟶ M`** as a morphism of presheaves of morphisms
`F.presheafHom M N ⟶ F.presheafHom M' N`: at `(T, t)` a local morphism `p : t^* M ⟶ t^* N` goes
to `t^* φ ≫ p`. -/
def presheafHomPrecomp {M M' : F.obj (.mk (op S))} (φ : M' ⟶ M) (N : F.obj (.mk (op S))) :
    F.presheafHom M N ⟶ F.presheafHom M' N where
  app T := TypeCat.ofHom fun p ↦ (F.map T.unop.hom.op.toLoc).toFunctor.map φ ≫ p
  naturality T T' g := by
    ext p
    dsimp
    rw [pullHom_comp _ _ g.unop.left T'.unop.hom T'.unop.hom T'.unop.hom (Over.w g.unop)
      (Over.w g.unop) (Over.w g.unop), pullHom_map]

theorem presheafHomPrecomp_app_apply {M M' : F.obj (.mk (op S))} (φ : M' ⟶ M)
    (N : F.obj (.mk (op S))) (T : (Over S)ᵒᵖ) (p : (F.presheafHom M N).obj T) :
    (F.presheafHomPrecomp φ N).app T p = (F.map T.unop.hom.op.toLoc).toFunctor.map φ ≫ p :=
  (rfl)

variable {F} in
/-- Precomposition with the pullbacks of `φ` is composition of the global section
`presheafHomGlobalSection φ` with local morphisms. -/
lemma presheafHomPrecomp_eq_lift_comp_presheafHomComp {M' M N : F.obj (.mk (op S))}
    (φ : M' ⟶ M) :
    F.presheafHomPrecomp φ N = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.toUnit _ ≫ presheafHomGlobalSection φ) (𝟙 _) ≫
        presheafHomComp M' M N := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  rw [presheafHomPrecomp_app_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    presheafHomComp_app_apply]
  -- There is no component lemma for Cartesian lift in this functor category. The change
  -- computes its pointwise pairing: the first projection evaluates the composite through
  -- toUnit at the unique terminal element, and the second evaluates the identity at a.
  -- The component lemmas above do not rewrite these projections of the pairing.
  change _ = (presheafHomGlobalSection φ).app T _ ≫ a
  rw [presheafHomGlobalSection_app_apply]

@[simp]
theorem presheafHomPrecomp_id (M N : F.obj (.mk (op S))) :
    F.presheafHomPrecomp (𝟙 M) N = 𝟙 (F.presheafHom M N) := by
  ext T p
  simp [presheafHomPrecomp]

/-- **The action of morphisms on presheaves of morphisms**: for `φ : M' ⟶ M` and `ψ : N ⟶ N'`,
the morphism of presheaves `F.presheafHom M N ⟶ F.presheafHom M' N'` sending a local morphism
`p : t^* M ⟶ t^* N` over `t : T ⟶ S` to `t^* φ ≫ p ≫ t^* ψ`, precomposition with `φ` followed by
postcomposition with `ψ`. -/
def presheafHomMap {M M' N N' : F.obj (.mk (op S))} (φ : M' ⟶ M) (ψ : N ⟶ N') :
    F.presheafHom M N ⟶ F.presheafHom M' N' :=
  F.presheafHomPrecomp φ N ≫ F.presheafHomPostcomp M' ψ

theorem presheafHomMap_app_apply {M M' N N' : F.obj (.mk (op S))} (φ : M' ⟶ M) (ψ : N ⟶ N')
    (T : (Over S)ᵒᵖ) (p : (F.presheafHom M N).obj T) :
    (F.presheafHomMap φ ψ).app T p =
      (F.map T.unop.hom.op.toLoc).toFunctor.map φ ≫ p ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map ψ := by
  simp only [presheafHomMap, NatTrans.comp_app, ConcreteCategory.comp_apply,
    presheafHomPrecomp_app_apply, presheafHomPostcomp_app_apply, Category.assoc]

@[simp]
theorem presheafHomMap_id (M N : F.obj (.mk (op S))) :
    F.presheafHomMap (𝟙 M) (𝟙 N) = 𝟙 _ := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  rw [presheafHomMap_app_apply]
  simp

/-- `presheafHomMap` is compatible with composition, contravariantly in the source and covariantly
in the target. -/
theorem presheafHomMap_comp {M M' M'' N N' N'' : F.obj (.mk (op S))} (φ : M' ⟶ M)
    (φ' : M'' ⟶ M') (ψ : N ⟶ N') (ψ' : N' ⟶ N'') :
    F.presheafHomMap (φ' ≫ φ) (ψ ≫ ψ') = F.presheafHomMap φ ψ ≫ F.presheafHomMap φ' ψ' := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, presheafHomMap_app_apply,
    presheafHomMap_app_apply, presheafHomMap_app_apply]
  simp

/-- With the identity in the source, `presheafHomMap` is postcomposition. -/
theorem presheafHomMap_id_left (M : F.obj (.mk (op S))) {N N' : F.obj (.mk (op S))}
    (ψ : N ⟶ N') : F.presheafHomMap (𝟙 M) ψ = F.presheafHomPostcomp M ψ := by
  rw [presheafHomMap, presheafHomPrecomp_id, Category.id_comp]

/-- **Isomorphisms act on presheaves of morphisms by isomorphisms**: for `e : M ≅ M'` and
`e' : N ≅ N'`, the isomorphism `F.presheafHom M N ≅ F.presheafHom M' N'` sending `p` over `t` to
`t^* e⁻¹ ≫ p ≫ t^* e'`. -/
def presheafHomIso {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    F.presheafHom M N ≅ F.presheafHom M' N' where
  hom := F.presheafHomMap e.inv e'.hom
  inv := F.presheafHomMap e.hom e'.inv
  hom_inv_id := by rw [← presheafHomMap_comp, e.hom_inv_id, e'.hom_inv_id, presheafHomMap_id]
  inv_hom_id := by rw [← presheafHomMap_comp, e.inv_hom_id, e'.inv_hom_id, presheafHomMap_id]

@[simp]
theorem presheafHomIso_hom {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.presheafHomIso e e').hom = F.presheafHomMap e.inv e'.hom :=
  (rfl)

@[simp]
theorem presheafHomIso_inv {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.presheafHomIso e e').inv = F.presheafHomMap e.hom e'.inv :=
  (rfl)

@[simp]
theorem presheafHomIso_refl (M N : F.obj (.mk (op S))) :
    F.presheafHomIso (Iso.refl M) (Iso.refl N) = Iso.refl _ := by
  ext1
  exact presheafHomMap_id F M N

/-- `presheafHomIso` is compatible with composition of isomorphisms. -/
theorem presheafHomIso_trans {M M' M'' N N' N'' : F.obj (.mk (op S))} (e : M ≅ M')
    (f : M' ≅ M'') (e' : N ≅ N') (f' : N' ≅ N'') :
    F.presheafHomIso (e ≪≫ f) (e' ≪≫ f') = F.presheafHomIso e e' ≪≫ F.presheafHomIso f f' := by
  ext1
  exact presheafHomMap_comp F _ _ _ _

@[simp]
theorem presheafHomIso_symm {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.presheafHomIso e e').symm = F.presheafHomIso e.symm e'.symm :=
  (rfl)

/-- **Isomorphisms act on sheaves of morphisms by isomorphisms**: for a prestack `F`, the
isomorphism `F.sheafHom J M N ≅ F.sheafHom J M' N'` of `presheafHomIso e e'`. -/
def sheafHomIso (J : GrothendieckTopology C) [F.IsPrestack J] {M M' N N' : F.obj (.mk (op S))}
    (e : M ≅ M') (e' : N ≅ N') : F.sheafHom J M N ≅ F.sheafHom J M' N' :=
  (fullyFaithfulSheafToPresheaf (J.over S) (Type _)).preimageIso (F.presheafHomIso e e')

@[simp]
theorem sheafHomIso_hom_hom (J : GrothendieckTopology C) [F.IsPrestack J]
    {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.sheafHomIso J e e').hom.hom = F.presheafHomMap e.inv e'.hom :=
  (rfl)

@[simp]
theorem sheafHomIso_inv_hom (J : GrothendieckTopology C) [F.IsPrestack J]
    {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.sheafHomIso J e e').inv.hom = F.presheafHomMap e.hom e'.inv :=
  (rfl)

@[simp]
theorem sheafHomIso_refl (J : GrothendieckTopology C) [F.IsPrestack J] (M N : F.obj (.mk (op S))) :
    F.sheafHomIso J (Iso.refl M) (Iso.refl N) = Iso.refl _ := by
  ext1
  exact Sheaf.hom_ext (presheafHomMap_id F M N)

/-- `sheafHomIso` is compatible with composition of isomorphisms. -/
theorem sheafHomIso_trans (J : GrothendieckTopology C) [F.IsPrestack J]
    {M M' M'' N N' N'' : F.obj (.mk (op S))} (e : M ≅ M') (f : M' ≅ M'') (e' : N ≅ N')
    (f' : N' ≅ N'') :
    F.sheafHomIso J (e ≪≫ f) (e' ≪≫ f') = F.sheafHomIso J e e' ≪≫ F.sheafHomIso J f f' := by
  ext1
  exact Sheaf.hom_ext (presheafHomMap_comp F _ _ _ _)

@[simp]
theorem sheafHomIso_symm (J : GrothendieckTopology C) [F.IsPrestack J]
    {M M' N N' : F.obj (.mk (op S))} (e : M ≅ M') (e' : N ≅ N') :
    (F.sheafHomIso J e e').symm = F.sheafHomIso J e.symm e'.symm :=
  (rfl)

variable (S) in
/-- The presheaves of local morphisms, contravariant in the source and covariant in the target.
The map on local sections is precomposition and postcomposition by the restricted arrows. -/
-- Exposed, like `presheafHomFunctor`, so that its values have the existing local morphisms
-- as their sections, without equality transports.
@[expose] def presheafHomBifunctor :
    (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S)) ⥤ (Over S)ᵒᵖ ⥤ Type v' where
  obj p := F.presheafHom p.1.unop p.2
  map f := F.presheafHomMap f.1.unop f.2
  map_id p := F.presheafHomMap_id p.1.unop p.2
  map_comp f g := F.presheafHomMap_comp f.1.unop g.1.unop f.2 g.2

@[simp]
lemma presheafHomBifunctor_obj (p : (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S))) :
    (F.presheafHomBifunctor S).obj p = F.presheafHom p.1.unop p.2 := (rfl)

/-- The Hom bifunctor restricts both endpoint arrows before composing. -/
@[simp]
lemma presheafHomBifunctor_map_app {p q : (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S))}
    (f : p ⟶ q) (T : (Over S)ᵒᵖ) (h : (F.presheafHom p.1.unop p.2).obj T) :
    ((F.presheafHomBifunctor S).map f).app T h =
      (F.map T.unop.hom.op.toLoc).toFunctor.map f.1.unop ≫ h ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map f.2 :=
  F.presheafHomMap_app_apply f.1.unop f.2 T h

/-- The sheaves of local morphisms of a prestack, as a functor of both endpoints. -/
-- Exposed for the same sectionwise identification as `sheafHomFunctor`.
@[expose] def sheafHomBifunctor (J : GrothendieckTopology C) [F.IsPrestack J] (S : C) :
    (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S)) ⥤ Sheaf (J.over S) (Type v') :=
  ObjectProperty.lift _ (F.presheafHomBifunctor S) fun p ↦ IsPrestack.isSheaf J p.1.unop p.2

@[simp]
lemma sheafHomBifunctor_obj (J : GrothendieckTopology C) [F.IsPrestack J]
    (p : (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S))) :
    (F.sheafHomBifunctor J S).obj p = F.sheafHom J p.1.unop p.2 := (rfl)

/-- The map of local Hom sheaves sends `h` to `e|_T ≫ h ≫ f|_T`. -/
@[simp]
lemma sheafHomBifunctor_map_hom_app (J : GrothendieckTopology C) [F.IsPrestack J]
    {p q : (F.obj (.mk (op S)))ᵒᵖ × F.obj (.mk (op S))} (f : p ⟶ q)
    (T : (Over S)ᵒᵖ) (h : (F.presheafHom p.1.unop p.2).obj T) :
    ((F.sheafHomBifunctor J S).map f).hom.app T h =
      (F.map T.unop.hom.op.toLoc).toFunctor.map f.1.unop ≫ h ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map f.2 :=
  F.presheafHomBifunctor_map_app f T h

/-- A local morphism `p` over `T : Over S`, restricted to the terminal object of `Over T.left`, is
the section over that object given by `p` as a morphism between the pullbacks of `M` and `N`. -/
theorem overMapCompPresheafHomIso_hom_app_map_mapObjMkIdHom (M N : F.obj (.mk (op S))) (T : Over S)
    (p : (F.presheafHom M N).obj (op T)) :
    (F.overMapCompPresheafHomIso M N T.hom).hom.app (op (Over.mk (𝟙 T.left)))
      ((F.presheafHom M N).map (Over.mapObjMkIdHom T).op p) = F.presheafHomObjHomEquiv p := by
  -- The restriction of `p` is its `pullHom` along the identity, which conjugates by the same
  -- comparison isomorphisms.
  have hp : (F.presheafHom M N).map (Over.mapObjMkIdHom T).op p = pullHom p (𝟙 T.left)
      ((Over.map T.hom).obj (Over.mk (𝟙 T.left))).hom
      ((Over.map T.hom).obj (Over.mk (𝟙 T.left))).hom (by simp) (by simp) := by
    rw [Over.mapObjMkIdHom, Over.mapMkIso_hom]
    simp only [presheafHom_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Over.homMk_left]
  rw [overMapCompPresheafHomIso_hom_app, presheafHomObjHomEquiv_eq_map, hp]
  simp [pullHom]

/-- Restricting the section over the terminal object given by `φ : M ⟶ N` along `f : S' ⟶ S` gives
the section over the terminal object given by `f^* φ`. -/
theorem overMapCompPresheafHomIso_hom_app_presheafHomObjHomEquiv {M N : F.obj (.mk (op S))}
    {S' : C} (f : S' ⟶ S) (φ : M ⟶ N) :
    (F.overMapCompPresheafHomIso M N f).hom.app (op (Over.mk (𝟙 S'))) ((F.presheafHom M N).map
      (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 S')))).op
        (F.presheafHomObjHomEquiv φ)) = F.presheafHomObjHomEquiv
          ((F.map f.op.toLoc).toFunctor.map φ) := by
  rw [presheafHom_map_presheafHomObjHomEquiv, overMapCompPresheafHomIso_hom_app]
  -- The object `Over.mk (𝟙 S')` appears both as it is and as `unop (op _)`.
  erw [mapComp'_naturality_1]
  exact (presheafHomObjHomEquiv_eq_map F _).symm

/-- Restricting the presheaf of morphisms along `T.hom` and then along `p.left`, for `p : T' ⟶ T`
in `Over S`, is restricting it along `T'.hom`, up to the comparison isomorphisms of `F` at the
endpoints. -/
theorem overMapCompPresheafHomIso_hom_comp (M N : F.obj (.mk (op S))) {T T' : Over S}
    (p : T' ⟶ T) :
    (Functor.whiskerLeft (Over.map p.left).op (F.overMapCompPresheafHomIso M N T.hom).hom ≫
      (F.overMapCompPresheafHomIso ((F.map T.hom.op.toLoc).toFunctor.obj M)
        ((F.map T.hom.op.toLoc).toFunctor.obj N) p.left).hom) ≫
      F.presheafHomPostcomp _ ((F.mapComp' T.hom.op.toLoc p.left.op.toLoc T'.hom.op.toLoc
        (by rw [← Over.w p]; rfl)).inv.toNatTrans.app N) ≫
      F.presheafHomPrecomp ((F.mapComp' T.hom.op.toLoc p.left.op.toLoc T'.hom.op.toLoc
        (by rw [← Over.w p]; rfl)).hom.toNatTrans.app M) _ =
      Functor.whiskerRight (NatTrans.op (Over.mapCompOfHom p).hom) (F.presheafHom M N) ≫
        (F.overMapCompPresheafHomIso M N T'.hom).hom := by
  refine NatTrans.ext (funext fun Z ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
  have h := mapComp'_conj_eq_pullHom T.hom p.left T'.hom (Over.w p) Z.unop.hom _ _ rfl rfl
    ((Over.mapCompOfHom p).hom.app Z.unop).left (by simp) M N w
  simp only [Category.assoc] at h
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, presheafHomPostcomp_app_apply, presheafHomPrecomp_app_apply,
    overMapCompPresheafHomIso_hom_app, Category.assoc]
  -- The remaining component of `overMapCompPresheafHomIso` is at an object of the form
  -- `(Over.map p.left).op.obj Z`, at which its argument `w` is typed only up to unfolding.
  erw [overMapCompPresheafHomIso_hom_app]
  simp only [Category.assoc]
  exact h

/-- The identification of the restriction of the presheaf of morphisms along the identity is
conjugation by the unit isomorphism of `F` at the endpoints. -/
theorem overMapCompPresheafHomIso_hom_id (M N : F.obj (.mk (op S))) :
    (F.overMapCompPresheafHomIso M N (𝟙 S)).hom =
      Functor.whiskerRight (NatTrans.op (Over.mapId S).inv) (F.presheafHom M N) ≫
        F.presheafHomPostcomp _ ((F.mapId' (𝟙 S).op.toLoc (by simp)).inv.toNatTrans.app N) ≫
          F.presheafHomPrecomp
            ((F.mapId' (𝟙 S).op.toLoc (by simp)).hom.toNatTrans.app M) _ := by
  refine NatTrans.ext (funext fun Z ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
  have h := mapComp'_conj_eq_mapId'_conj_pullHom Z.unop.hom _ rfl
    ((Over.mapId S).inv.app Z.unop).left (by simp) M N w
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    presheafHomPrecomp_app_apply, overMapCompPresheafHomIso_hom_app]
  -- As in `overMapCompPresheafHomIso_hom_comp`, the remaining component
  -- is at an object at which its argument is typed only up to unfolding.
  erw [presheafHomPostcomp_app_apply]
  exact h

/-- Sectionwise form of the coherence of Hom-presheaf restriction along the identity. -/
lemma overMapCompPresheafHomIso_hom_id_apply (M N : F.obj (.mk (op S))) (T : (Over S)ᵒᵖ)
    (p : (F.presheafHom M N).obj ((Over.map (𝟙 S)).op.obj T)) :
    (F.overMapCompPresheafHomIso M N (𝟙 S)).hom.app T p =
      (F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom ≫
        (F.presheafHom M N).map ((Over.mapId S).inv.app T.unop).op p ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso N).inv := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_id M N) T) p
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    presheafHomPrecomp_app_apply] at h
  -- The postcomposition argument is a section of the presheaf obtained by slice restriction.
  erw [presheafHomPostcomp_app_apply] at h
  simpa only [NatTrans.op_app, op_id, Quiver.Hom.id_toLoc, mapId'_eq_mapId,
    ← idIso_hom, ← idIso_inv] using h

/-- Sectionwise form of the coherence of Hom-presheaf restriction along a composite. -/
lemma overMapCompPresheafHomIso_hom_comp_apply (M N : F.obj (.mk (op S))) {T T' : Over S}
    (p : T' ⟶ T) (Z : (Over T'.left)ᵒᵖ)
    (q : (F.presheafHom M N).obj ((Over.map T.hom).op.obj ((Over.map p.left).op.obj Z))) :
    (F.map Z.unop.hom.op.toLoc).toFunctor.map
        (F.compIso T.hom.op p.left.op T'.hom.op (by rw [← op_comp, Over.w p]) M).hom ≫
      (F.overMapCompPresheafHomIso ((F.map T.hom.op.toLoc).toFunctor.obj M)
        ((F.map T.hom.op.toLoc).toFunctor.obj N) p.left).hom.app Z
          ((F.overMapCompPresheafHomIso M N T.hom).hom.app ((Over.map p.left).op.obj Z) q) ≫
      (F.map Z.unop.hom.op.toLoc).toFunctor.map
        (F.compIso T.hom.op p.left.op T'.hom.op (by rw [← op_comp, Over.w p]) N).inv =
      (F.overMapCompPresheafHomIso M N T'.hom).hom.app Z
        ((F.presheafHom M N).map ((Over.mapCompOfHom p).hom.app Z.unop).op q) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_comp M N p) Z) q
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, presheafHomPrecomp_app_apply] at h
  -- The postcomposition argument is a section of the twice-restricted presheaf.
  erw [presheafHomPostcomp_app_apply] at h
  simpa only [NatTrans.op_app, compIso_hom, compIso_inv] using h

end CategoryTheory.Pseudofunctor
