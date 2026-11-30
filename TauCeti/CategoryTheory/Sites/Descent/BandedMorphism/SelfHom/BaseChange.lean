/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Action
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.HomBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.FiberHomTransport
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHom.Transport

/-!
# Base change of the self-morphism sheaves and transport along isomorphisms

Let `b` be an `A`-banding of a prestack `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, and let `X : F ⟶ F` be a
band-preserving self-transformation. For `x` over `U` write `H_x(X) = F.sheafHom J x (X_U x)`.
For `f : V ⟶ U` and an isomorphism `e : x ≅ x'`, restricting the transport
`T_e : H_x(X) ⟶ H_{x'}(X)` (`BandedMorphism.selfHomSheafTransport`) to `Over V` and comparing with
`H_{F(f) x'}(X)` (`BandedMorphism.fiberHomBaseChangeIso`) is comparing with `H_{F(f) x}(X)` and
then transporting along `F(f) e` (`BandedMorphism.selfHomBaseChangeTransport_square`).

When the fibres are groupoids, sections of `H_x(X)` over `t : T ⟶ U` are isomorphisms
`F(t) x ≅ X_T (F(t) x)` (`BandedMorphism.fiberHomTransportIsoEquiv`). For two equal arrows
`h = k : T ⟶ U`, restricting a section over `h` to `k` along `Over.homMk (𝟙 T)` is, on these
isomorphisms, the fibre transport `BandedMorphism.selfTransportActionIso` along any isomorphism
`F(h) x ≅ F(k) x` (`BandedMorphism.selfHomTransport_over_eq`). Consequently base change is coherent
with the identity and composition isomorphisms of `F`: the comparison along `𝟙 U` followed by the
transport along `F(𝟙 U) x ≅ x` is the component of `overMapPullbackId`
(`BandedMorphism.selfHomBaseChangeIso_id`), and the comparison along `g ≫ f` after
`overMapPullbackComp g f` and followed by the transport along `F(g ≫ f) x ≅ F(g) (F(f) x)` is the
restricted comparison along `f` followed by the comparison along `g`
(`BandedMorphism.selfHomBaseChangeIso_comp`). Any connecting isomorphism may replace the
pseudofunctor's (`BandedMorphism.selfHomBaseChangeIso_id_of_iso`,
`BandedMorphism.selfHomBaseChangeIso_comp_of_iso`), and both laws hold as equalities of natural
isomorphisms of functors of `X` (`BandedMorphism.selfHomBaseChangeNatIso_id`,
`BandedMorphism.selfHomBaseChangeNatIso_comp`) (Olsson, Remark 31.5).

## Main results

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `selfHomBaseChangeTransport_square`: base change commutes with transport along isomorphisms.
* `selfHomTransport_over_eq`: restriction along an equality of arrows is transport along any
  connecting isomorphism.
* `selfHomBaseChangeIso_id`, `selfHomBaseChangeIso_comp`, with `selfHomBaseChangeIso_id_of_iso`
  and `selfHomBaseChangeIso_comp_of_iso`: coherence of base change with the identity and
  composition isomorphisms.
* `selfHomBaseChangeNatIso_id`, `selfHomBaseChangeNatIso_comp`, with their `_of_iso` forms: the
  same laws for natural isomorphisms.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {b : F.AbelianBanding J A} [F.IsPrestack J] {U V : C}

/-- The morphism identity behind `selfHomBaseChangeTransport_square`, for a plain morphism `q`
over `t ≫ f`. -/
private theorem selfHomBaseChangeTransport_square_aux (f : V ⟶ U) {T : C} (t : T ⟶ V)
    (X : F ⟶ F) {x x' : F.obj (.mk (op U))} (e : x ≅ x')
    (q : (F.map (t ≫ f).op.toLoc).toFunctor.obj x ⟶
      (F.map (t ≫ f).op.toLoc).toFunctor.obj ((X.app (.mk (op U))).toFunctor.obj x)) :
    (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app x' ≫
        ((F.map (t ≫ f).op.toLoc).toFunctor.map e.inv ≫ q ≫
          (F.map (t ≫ f).op.toLoc).toFunctor.map ((X.app (.mk (op U))).toFunctor.map e.hom)) ≫
        (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x') ≫
        (F.map t.op.toLoc).toFunctor.map (restrictionIso f X x').hom =
      (F.map t.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map e.inv) ≫
        ((F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app x ≫ q ≫
          (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
            ((X.app (.mk (op U))).toFunctor.obj x) ≫
          (F.map t.op.toLoc).toFunctor.map (restrictionIso f X x).hom) ≫
        (F.map t.op.toLoc).toFunctor.map
          ((X.app (.mk (op V))).toFunctor.map ((F.map f.op.toLoc).toFunctor.map e.hom)) := by
  have hinv := (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.naturality e.inv
  have hhom := (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.naturality
    ((X.app (.mk (op U))).toFunctor.map e.hom)
  have hres := congrArg (F.map t.op.toLoc).toFunctor.map
    (restrictionIso_hom_naturality f X e.hom)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp] at hinv hhom hres
  simp only [Category.assoc]
  rw [reassoc_of% hhom, ← hres, reassoc_of% hinv]

/-- **Base change commutes with transport along isomorphisms**: for `f : V ⟶ U` and `e : x ≅ x'`,
restricting `T_e : H_x(X) ⟶ H_{x'}(X)` to `Over V` and comparing with `H_{F(f) x'}(X)` is comparing
with `H_{F(f) x}(X)` and then transporting along `F(f) e`. -/
@[reassoc]
theorem selfHomBaseChangeTransport_square (f : V ⟶ U) (X : HomCategory b b)
    {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    (J.overMapPullback (Type v') f).map (selfHomSheafTransport X e) ≫
        (fiberHomBaseChangeIso f x' x' X).hom =
      (fiberHomBaseChangeIso f x x X).hom ≫
        selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e) := by
  apply Sheaf.hom_ext
  ext T p
  -- A composite of sheaf morphisms applied to a section is the nested application by definition.
  change (fiberHomBaseChangeIso f x' x' X).hom.hom.app T
      ((selfHomSheafTransport X e).hom.app _ p) =
    (selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e)).hom.app T
      ((fiberHomBaseChangeIso f x x X).hom.hom.app T p)
  -- The section `p` lies over `t ≫ f` only up to unfolding `overMapPullback` and `Over.map`, so
  -- the section formulas are chained as terms rather than rewritten.
  refine (fiberHomBaseChangeIso_hom_app f x' x' X T _).trans (Eq.trans ?_
    (selfHomSheafTransport_hom_app X ((F.map f.op.toLoc).toFunctor.mapIso e) T _).symm)
  exact (congrArg (_ ≫ · ≫ _) (selfHomSheafTransport_hom_app X e _ p)).trans
    ((selfHomBaseChangeTransport_square_aux f T.unop.hom X.obj e p).trans
      (congrArg (_ ≫ · ≫ _) (fiberHomBaseChangeIso_hom_app f x x X T p).symm))

/-- **Restriction along an equality of arrows is transport**: for `h = k : T ⟶ U`, a section `p`
over `h`, and any isomorphism `e : F(h) x ≅ F(k) x`, the isomorphism of the restriction of `p`
along `Over.homMk (𝟙 T) : Over.mk k ⟶ Over.mk h` is the fibre transport along `e` of the
isomorphism of `p`. -/
theorem selfHomTransport_over_eq [∀ W : C, IsGroupoid (F.obj (.mk (op W)))]
    (X : HomCategory b b) (x : F.obj (.mk (op U))) {T : C} {h k : T ⟶ U} (hk : h = k)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op (Over.mk h)))
    (e : (F.map h.op.toLoc).toFunctor.obj x ≅ (F.map k.op.toLoc).toFunctor.obj x) :
    fiberHomTransportIsoEquiv x x X (Over.mk k)
        (((fiberHomSheafFunctor b b J U x x).obj X).obj.map
          (Over.homMk (𝟙 T) (by simp [hk]) : Over.mk k ⟶ Over.mk h).op p) =
      (selfTransportActionIso X e).hom.hom (fiberHomTransportIsoEquiv x x X (Over.mk h) p) := by
  subst hk
  rw [selfTransportActionIso_independent X e (Iso.refl _), selfTransportActionIso_refl]
  have h1 : (Over.homMk (𝟙 T) (by simp) : Over.mk h ⟶ Over.mk h) = 𝟙 _ := by ext; simp
  rw [h1, op_id, Functor.map_id]
  simp only [Iso.refl_hom, Action.id_hom, CategoryTheory.id_apply]
  -- The carrier of `fiberAction` is the type of isomorphisms only after unfolding
  -- `Action.ofMulAction`, so `simp` cannot rewrite with `types_id_apply`; `exact` unifies up to it.
  exact (types_id_apply _ _).symm

section Coherence

variable [∀ W : C, IsGroupoid (F.obj (.mk (op W)))]

omit [F.IsPrestack J] [∀ W : C, IsGroupoid (F.obj (.mk (op W)))] in
/-- Two successive fibre transports applied to an isomorphism are the transport along the
composite. -/
private theorem selfTransportActionIso_hom_hom_hom_hom {x x' x'' : F.obj (.mk (op U))}
    (X : HomCategory b b) (e : x ≅ x') (e' : x' ≅ x'')
    (q : x ≅ (X.obj.app (.mk (op U))).toFunctor.obj x) :
    (selfTransportActionIso X e').hom.hom ((selfTransportActionIso X e).hom.hom q) =
      (selfTransportActionIso X (e ≪≫ e')).hom.hom q := by
  rw [selfTransportActionIso_trans]
  rfl

omit [F.IsPrestack J] [∀ W : C, IsGroupoid (F.obj (.mk (op W)))] in
/-- The fibre transport of an isomorphism does not depend on the connecting isomorphism. -/
private theorem selfTransportActionIso_hom_hom_congr {x x' : F.obj (.mk (op U))}
    (X : HomCategory b b) (e e' : x ≅ x') {q q' : x ≅ (X.obj.app (.mk (op U))).toFunctor.obj x}
    (hq : q = q') :
    (selfTransportActionIso X e).hom.hom q = (selfTransportActionIso X e').hom.hom q' := by
  rw [hq, selfTransportActionIso_independent X e e']

/-- **Base change along the identity**, for any connecting isomorphism: for
`e : F(𝟙 U) x ≅ x`, the comparison `(𝟙 U)^* H_x(X) ≅ H_{F(𝟙 U) x}(X)` followed by the transport
along `e` is the component at `H_x(X)` of `overMapPullbackId`. -/
theorem selfHomBaseChangeIso_id_of_iso (X : HomCategory b b) (x : F.obj (.mk (op U)))
    (e : (F.map (𝟙 U).op.toLoc).toFunctor.obj x ≅ x) :
    fiberHomBaseChangeIso (𝟙 U) x x X ≪≫ selfHomSheafTransportIso X e =
      (J.overMapPullbackId (Type v') U).app ((fiberHomSheafFunctor b b J U x x).obj X) := by
  refine Iso.ext ?_
  apply Sheaf.hom_ext
  ext ⟨T⟩ p
  -- The component of `overMapPullbackId` is restriction along `T ⟶ (Over.map (𝟙 U)).obj T`.
  change (selfHomSheafTransport X e).hom.app (op T)
      ((fiberHomBaseChangeIso (𝟙 U) x x X).hom.hom.app (op T) p) =
    ((fiberHomSheafFunctor b b J U x x).obj X).obj.map
      (Over.homMk (𝟙 T.left) (by simp) : T ⟶ (Over.map (𝟙 U)).obj T).op p
  apply (fiberHomTransportIsoEquiv x x X T).injective
  rw [selfHomSheafTransport_transport]
  -- Both sides are fibre transports of the isomorphism of `p`: the left one along the
  -- composition isomorphism followed by `F(t) e`, the right one along any isomorphism.
  refine (congrArg _ (selfHomBaseChangeIso_transport (𝟙 U) x X T p)).trans ?_
  refine Eq.trans ?_ (selfHomTransport_over_eq X x (Category.comp_id T.hom) p
    ((Cat.Hom.toNatIso (F.mapComp' (𝟙 U).op.toLoc T.hom.op.toLoc
      ((Over.map (𝟙 U)).obj T).hom.op.toLoc)).app x ≪≫
        (F.map T.hom.op.toLoc).toFunctor.mapIso e)).symm
  exact selfTransportActionIso_hom_hom_hom_hom X _ _ _

/-- **Base change along the identity**: the comparison `(𝟙 U)^* H_x(X) ≅ H_{F(𝟙 U) x}(X)`
followed by the transport along `F.mapId` at `x` is the component at `H_x(X)` of
`overMapPullbackId`. -/
theorem selfHomBaseChangeIso_id (X : HomCategory b b) (x : F.obj (.mk (op U))) :
    fiberHomBaseChangeIso (𝟙 U) x x X ≪≫
        selfHomSheafTransportIso X ((Cat.Hom.toNatIso (F.mapId' (𝟙 U).op.toLoc)).app x) =
      (J.overMapPullbackId (Type v') U).app ((fiberHomSheafFunctor b b J U x x).obj X) :=
  selfHomBaseChangeIso_id_of_iso X x _

/-- **Base change along a composite**, for any connecting isomorphism: for `f : V ⟶ U`,
`g : W ⟶ V` and `e : F(g ≫ f) x ≅ F(g) (F(f) x)`, the component of `overMapPullbackComp g f`
followed by the comparison along `g ≫ f` and the transport along `e` is the restriction along
`g` of the comparison along `f` followed by the comparison along `g` at `F(f) x`. -/
theorem selfHomBaseChangeIso_comp_of_iso {W : C} (f : V ⟶ U) (g : W ⟶ V) (X : HomCategory b b)
    (x : F.obj (.mk (op U)))
    (e : (F.map (g ≫ f).op.toLoc).toFunctor.obj x ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) :
    (J.overMapPullbackComp (Type v') g f).app ((fiberHomSheafFunctor b b J U x x).obj X) ≪≫
        fiberHomBaseChangeIso (g ≫ f) x x X ≪≫ selfHomSheafTransportIso X e =
      (J.overMapPullback (Type v') g).mapIso (fiberHomBaseChangeIso f x x X) ≪≫
        fiberHomBaseChangeIso g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) X := by
  refine Iso.ext ?_
  apply Sheaf.hom_ext
  ext ⟨T⟩ p
  -- The component of `overMapPullbackComp g f` is restriction along an arrow with underlying
  -- map the identity.
  change (selfHomSheafTransport X e).hom.app (op T)
      ((fiberHomBaseChangeIso (g ≫ f) x x X).hom.hom.app (op T)
        (((fiberHomSheafFunctor b b J U x x).obj X).obj.map
          (Over.homMk (𝟙 T.left) (by simp) :
            (Over.map (g ≫ f)).obj T ⟶ (Over.map f).obj ((Over.map g).obj T)).op p)) =
    (fiberHomBaseChangeIso g _ _ X).hom.hom.app (op T)
      ((fiberHomBaseChangeIso f x x X).hom.hom.app (op ((Over.map g).obj T)) p)
  apply (fiberHomTransportIsoEquiv _ _ X T).injective
  rw [selfHomSheafTransport_transport]
  -- Both sides are fibre transports of the isomorphism of `p` with the same endpoints, so they
  -- agree by independence of the transport.
  refine (congrArg _ ((selfHomBaseChangeIso_transport (g ≫ f) x X T _).trans
    (congrArg _ (selfHomTransport_over_eq X x (Category.assoc T.hom g f) p
      (eqToIso (by rw [Category.assoc])))))).trans ?_
  refine Eq.trans ?_ ((selfHomBaseChangeIso_transport g _ X T _).trans
    (congrArg _ (selfHomBaseChangeIso_transport f x X ((Over.map g).obj T) p))).symm
  rw [selfTransportActionIso_hom_hom_hom_hom, selfTransportActionIso_hom_hom_hom_hom,
    selfTransportActionIso_hom_hom_hom_hom]
  exact selfTransportActionIso_hom_hom_congr X _ _ rfl

/-- **Base change along a composite**: the component of `overMapPullbackComp g f` followed by
the comparison along `g ≫ f` and the transport along the composition isomorphism
`F(g ≫ f) x ≅ F(g) (F(f) x)` is the restriction along `g` of the comparison along `f` followed
by the comparison along `g` at `F(f) x`. -/
theorem selfHomBaseChangeIso_comp {W : C} (f : V ⟶ U) (g : W ⟶ V) (X : HomCategory b b)
    (x : F.obj (.mk (op U))) :
    (J.overMapPullbackComp (Type v') g f).app ((fiberHomSheafFunctor b b J U x x).obj X) ≪≫
        fiberHomBaseChangeIso (g ≫ f) x x X ≪≫ selfHomSheafTransportIso X
          ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc)).app x) =
      (J.overMapPullback (Type v') g).mapIso (fiberHomBaseChangeIso f x x X) ≪≫
        fiberHomBaseChangeIso g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) X :=
  selfHomBaseChangeIso_comp_of_iso f g X x _

/-- **Base change along the identity, naturally in the self-transformation**, for any connecting
isomorphism `e : F(𝟙 U) x ≅ x`: the comparison followed by the transport along `e` is the
whiskering of `overMapPullbackId` followed by the right unitor. -/
theorem selfHomBaseChangeNatIso_id_of_iso (x : F.obj (.mk (op U)))
    (e : (F.map (𝟙 U).op.toLoc).toFunctor.obj x ≅ x) :
    fiberHomBaseChangeNatIso (bF := b) (bG := b) (𝟙 U) x x ≪≫ selfHomSheafTransportNatIso e =
      Functor.isoWhiskerLeft (fiberHomSheafFunctor b b J U x x)
          (J.overMapPullbackId (Type v') U) ≪≫ Functor.rightUnitor _ := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  simp only [Iso.trans_hom, NatTrans.comp_app, fiberHomBaseChangeNatIso_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
  rw [← Iso.app_hom (selfHomSheafTransportNatIso e), selfHomSheafTransportNatIso_app]
  exact congrArg Iso.hom (selfHomBaseChangeIso_id_of_iso X x e)

/-- **Base change along the identity, naturally in the self-transformation**: the comparison
followed by the transport along `F.mapId` at `x` is the whiskering of `overMapPullbackId`
followed by the right unitor. -/
theorem selfHomBaseChangeNatIso_id (x : F.obj (.mk (op U))) :
    fiberHomBaseChangeNatIso (bF := b) (bG := b) (𝟙 U) x x ≪≫
        selfHomSheafTransportNatIso ((Cat.Hom.toNatIso (F.mapId' (𝟙 U).op.toLoc)).app x) =
      Functor.isoWhiskerLeft (fiberHomSheafFunctor b b J U x x)
          (J.overMapPullbackId (Type v') U) ≪≫ Functor.rightUnitor _ :=
  selfHomBaseChangeNatIso_id_of_iso x _

/-- **Base change along a composite, naturally in the self-transformation**, for any connecting
isomorphism `e : F(g ≫ f) x ≅ F(g) (F(f) x)`: the associator, the whiskered
`overMapPullbackComp g f`, the comparison along `g ≫ f` and the transport along `e` compose to
the right whiskering of the comparison along `f` followed by the comparison along `g`. -/
theorem selfHomBaseChangeNatIso_comp_of_iso {W : C} (f : V ⟶ U) (g : W ⟶ V)
    (x : F.obj (.mk (op U)))
    (e : (F.map (g ≫ f).op.toLoc).toFunctor.obj x ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) :
    Functor.associator (fiberHomSheafFunctor b b J U x x) (J.overMapPullback (Type v') f)
          (J.overMapPullback (Type v') g) ≪≫
        Functor.isoWhiskerLeft (fiberHomSheafFunctor b b J U x x)
          (J.overMapPullbackComp (Type v') g f) ≪≫
        fiberHomBaseChangeNatIso (g ≫ f) x x ≪≫ selfHomSheafTransportNatIso e =
      Functor.isoWhiskerRight (fiberHomBaseChangeNatIso f x x) (J.overMapPullback (Type v') g) ≪≫
        fiberHomBaseChangeNatIso g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  simp only [Iso.trans_hom, NatTrans.comp_app, fiberHomBaseChangeNatIso_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp]
  rw [← Iso.app_hom (selfHomSheafTransportNatIso e), selfHomSheafTransportNatIso_app]
  exact congrArg Iso.hom (selfHomBaseChangeIso_comp_of_iso f g X x e)

/-- **Base change along a composite, naturally in the self-transformation**: as
`selfHomBaseChangeNatIso_comp_of_iso`, with the composition isomorphism of `F`. -/
theorem selfHomBaseChangeNatIso_comp {W : C} (f : V ⟶ U) (g : W ⟶ V)
    (x : F.obj (.mk (op U))) :
    Functor.associator (fiberHomSheafFunctor b b J U x x) (J.overMapPullback (Type v') f)
          (J.overMapPullback (Type v') g) ≪≫
        Functor.isoWhiskerLeft (fiberHomSheafFunctor b b J U x x)
          (J.overMapPullbackComp (Type v') g f) ≪≫
        fiberHomBaseChangeNatIso (g ≫ f) x x ≪≫ selfHomSheafTransportNatIso
          ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc)).app x) =
      Functor.isoWhiskerRight (fiberHomBaseChangeNatIso f x x) (J.overMapPullback (Type v') g) ≪≫
        fiberHomBaseChangeNatIso g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) :=
  selfHomBaseChangeNatIso_comp_of_iso f g x _

end Coherence

end CategoryTheory.Pseudofunctor.BandedMorphism
