/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.BaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointTransport

/-!
# Base change of the fibre morphism sheaves commutes with endpoint transport

Let `F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` carry `A`-bandings `bF`, `bG`, with `G` a prestack, and let
`X : F ⟶ G` be a band-preserving transformation. For `x` over `U` in `F` and `y` over `U` in `G`
write `H_U(x, y; X) = G.sheafHom J y (X_U x)` (`BandedMorphism.fiberHomSheafFunctor`). For
`f : V ⟶ U` and isomorphisms `e : x ≅ x'`, `d : y ≅ y'`, restricting the endpoint transport
`T_X(e, d) : H_U(x, y; X) ⟶ H_U(x', y'; X)` (`BandedMorphism.fiberHomEndpointTransport`) to
`Over V` and comparing with `H_V(F(f) x', G(f) y'; X)` (`BandedMorphism.fiberHomBaseChangeIso`) is
comparing with `H_V(F(f) x, G(f) y; X)` and then transporting along `F(f) e` and `G(f) d`
(`BandedMorphism.fiberHomEndpointBaseChange_square`). The two endpoint isomorphisms are
independent, so this generalizes the diagonal square
`BandedMorphism.selfHomBaseChangeTransport_square`. The squares are natural in `X`
(`BandedMorphism.fiberHomEndpointBaseChangeNatIso_square`) (Olsson, Lemmas 31.3 and 31.4,
Remark 31.5).

For two band-preserving transformations `X`, `Y` and one object `x`, base change followed by the
transport along the restriction comparison of `X` identifies the restriction to `Over V` of the
sheaf of morphisms `X_U x ⟶ Y_U x` with the sheaf of morphisms `X_V (F(f) x) ⟶ Y_V (F(f) x)`
(`BandedMorphism.evaluationBaseChangeIso`).

## Main results

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `fiberHomEndpointBaseChange_square`: base change commutes with endpoint transport.
* `fiberHomEndpointBaseChangeIso_square`: the same square for the isomorphisms.
* `fiberHomEndpointBaseChangeNatIso_square`: the same square for the natural isomorphisms of
  functors of the band-preserving transformation.
* `evaluationBaseChangeIso`: base change of the sheaf of morphisms between the images `X_U x` and
  `Y_U x` of one object, with the section formula `evaluationBaseChangeIso_hom_app` and
  `evaluationBaseChangeIso_equivariant` for the action of the band.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemmas 31.3 and 31.4, Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A} {U V : C}

/-- The morphism identity behind `fiberHomEndpointBaseChange_square`, for a plain morphism `q`
over `t ≫ f`. -/
private theorem fiberHomEndpointBaseChange_square_aux (f : V ⟶ U) {T : C} (t : T ⟶ V)
    (X : F ⟶ G) {x x' : F.obj (.mk (op U))} {y y' : G.obj (.mk (op U))} (e : x ≅ x')
    (d : y ≅ y')
    (q : (G.map (t ≫ f).op.toLoc).toFunctor.obj y ⟶
      (G.map (t ≫ f).op.toLoc).toFunctor.obj ((X.app (.mk (op U))).toFunctor.obj x)) :
    (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app y' ≫
        ((G.map (t ≫ f).op.toLoc).toFunctor.map d.inv ≫ q ≫
          (G.map (t ≫ f).op.toLoc).toFunctor.map ((X.app (.mk (op U))).toFunctor.map e.hom)) ≫
        (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x') ≫
        (G.map t.op.toLoc).toFunctor.map (restrictionIso f X x').hom =
      (G.map t.op.toLoc).toFunctor.map ((G.map f.op.toLoc).toFunctor.map d.inv) ≫
        ((G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app y ≫ q ≫
          (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
            ((X.app (.mk (op U))).toFunctor.obj x) ≫
          (G.map t.op.toLoc).toFunctor.map (restrictionIso f X x).hom) ≫
        (G.map t.op.toLoc).toFunctor.map
          ((X.app (.mk (op V))).toFunctor.map ((F.map f.op.toLoc).toFunctor.map e.hom)) := by
  have hinv := (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.naturality d.inv
  have hhom := (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.naturality
    ((X.app (.mk (op U))).toFunctor.map e.hom)
  have hres := congrArg (G.map t.op.toLoc).toFunctor.map
    (restrictionIso_hom_naturality f X e.hom)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp] at hinv hhom hres
  simp only [Category.assoc]
  rw [reassoc_of% hhom, ← hres, reassoc_of% hinv]

variable [G.IsPrestack J]

/-- **Base change commutes with endpoint transport**: for `f : V ⟶ U`, `e : x ≅ x'` and
`d : y ≅ y'`, restricting `T_X(e, d) : H_U(x, y; X) ⟶ H_U(x', y'; X)` to `Over V` and comparing
with `H_V(F(f) x', G(f) y'; X)` is comparing with `H_V(F(f) x, G(f) y; X)` and then transporting
along `F(f) e` and `G(f) d`. -/
@[reassoc]
theorem fiberHomEndpointBaseChange_square (f : V ⟶ U) (X : HomCategory bF bG)
    {x x' : F.obj (.mk (op U))} {y y' : G.obj (.mk (op U))} (e : x ≅ x') (d : y ≅ y') :
    (J.overMapPullback (Type v') f).map (fiberHomEndpointTransport X e d) ≫
        (fiberHomBaseChangeIso f x' y' X).hom =
      (fiberHomBaseChangeIso f x y X).hom ≫
        fiberHomEndpointTransport X ((F.map f.op.toLoc).toFunctor.mapIso e)
          ((G.map f.op.toLoc).toFunctor.mapIso d) := by
  apply Sheaf.hom_ext
  ext T p
  -- A composite of sheaf morphisms applied to a section is the nested application by definition.
  change (fiberHomBaseChangeIso f x' y' X).hom.hom.app T
      ((fiberHomEndpointTransport X e d).hom.app _ p) =
    (fiberHomEndpointTransport X ((F.map f.op.toLoc).toFunctor.mapIso e)
      ((G.map f.op.toLoc).toFunctor.mapIso d)).hom.app T
      ((fiberHomBaseChangeIso f x y X).hom.hom.app T p)
  -- The section `p` lies over `t ≫ f` only up to unfolding `overMapPullback` and `Over.map`, so
  -- the section formulas are chained as terms rather than rewritten.
  refine (fiberHomBaseChangeIso_hom_app f x' y' X T _).trans (Eq.trans ?_
    (fiberHomEndpointTransport_hom_app X ((F.map f.op.toLoc).toFunctor.mapIso e)
      ((G.map f.op.toLoc).toFunctor.mapIso d) T _).symm)
  exact (congrArg (_ ≫ · ≫ _) (fiberHomEndpointTransport_hom_app X e d _ p)).trans
    ((fiberHomEndpointBaseChange_square_aux f T.unop.hom X.obj e d p).trans
      (congrArg (_ ≫ · ≫ _) (fiberHomBaseChangeIso_hom_app f x y X T p).symm))

/-- **Base change commutes with endpoint transport**, as an equality of isomorphisms of
sheaves on `Over V`. -/
theorem fiberHomEndpointBaseChangeIso_square (f : V ⟶ U) (X : HomCategory bF bG)
    {x x' : F.obj (.mk (op U))} {y y' : G.obj (.mk (op U))} (e : x ≅ x') (d : y ≅ y') :
    (J.overMapPullback (Type v') f).mapIso (fiberHomEndpointTransportIso X e d) ≪≫
        fiberHomBaseChangeIso f x' y' X =
      fiberHomBaseChangeIso f x y X ≪≫
        fiberHomEndpointTransportIso X ((F.map f.op.toLoc).toFunctor.mapIso e)
          ((G.map f.op.toLoc).toFunctor.mapIso d) :=
  Iso.ext (fiberHomEndpointBaseChange_square f X e d)

/-- **Base change commutes with endpoint transport naturally in the band-preserving
transformation**: the square of natural isomorphisms of functors of `X`. -/
theorem fiberHomEndpointBaseChangeNatIso_square (f : V ⟶ U) {x x' : F.obj (.mk (op U))}
    {y y' : G.obj (.mk (op U))} (e : x ≅ x') (d : y ≅ y') :
    Functor.isoWhiskerRight (fiberHomEndpointTransportNatIso (bF := bF) (bG := bG) (J := J) e d)
        (J.overMapPullback (Type v') f) ≪≫ fiberHomBaseChangeNatIso f x' y' =
      fiberHomBaseChangeNatIso f x y ≪≫
        fiberHomEndpointTransportNatIso ((F.map f.op.toLoc).toFunctor.mapIso e)
          ((G.map f.op.toLoc).toFunctor.mapIso d) := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, fiberHomBaseChangeNatIso_hom_app]
  rw [← Iso.app_hom, ← Iso.app_hom, fiberHomEndpointTransportNatIso_app,
    fiberHomEndpointTransportNatIso_app]
  exact fiberHomEndpointBaseChange_square f X e d

/-! ### The two images of an object -/

section Evaluation

variable (X Y : HomCategory bF bG) (f : V ⟶ U) (x : F.obj (.mk (op U)))

/-- Base change of the Hom sheaf of the two images of an object, using the restriction
comparisons of both band-preserving transformations. Its value on sections is
`evaluationBaseChangeIso_hom_app`. -/
noncomputable def evaluationBaseChangeIso :
    (J.overMapPullback (Type v') f).obj
        (G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y.obj.app (.mk (op U))).toFunctor.obj x)) ≅
      G.sheafHom J
        ((X.obj.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
        ((Y.obj.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) :=
  fiberHomBaseChangeIso f x ((X.obj.app (.mk (op U))).toFunctor.obj x) Y ≪≫
    fiberHomEndpointTransportIso Y (Iso.refl _) (restrictionIso f X.obj x)

/-- The comparison of the two image Hom sheaves is base change followed by transport along the
restriction comparison of the source. -/
lemma evaluationBaseChangeIso_def :
    evaluationBaseChangeIso X Y f x =
      fiberHomBaseChangeIso f x ((X.obj.app (.mk (op U))).toFunctor.obj x) Y ≪≫
        fiberHomEndpointTransportIso Y (Iso.refl _) (restrictionIso f X.obj x) :=
  (rfl)

/-- A section of the composite defining `evaluationBaseChangeIso` is computed by applying the two
comparisons successively. -/
private lemma evaluationBaseChangeIso_hom_app_eq (T : (Over V)ᵒᵖ)
    (p : (G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj (op ((Over.map f).obj T.unop))) :
    (evaluationBaseChangeIso X Y f x).hom.hom.app T p =
      (fiberHomEndpointTransport Y (Iso.refl _) (restrictionIso f X.obj x)).hom.app T
        ((fiberHomBaseChangeIso f x _ Y).hom.hom.app T p) :=
  -- Composition of morphisms of sheaves of types is composition of functions on sections.
  (rfl)

/-- **The section formula of the comparison of the two image Hom sheaves**: a section `p` over
`t ≫ f` goes to its conjugate by the composition isomorphism `G(t ≫ f) ≅ G(t) ∘ G(f)` followed by
the pullback along `t` of the restriction comparison, at each of the two endpoints. -/
lemma evaluationBaseChangeIso_hom_app (T : (Over V)ᵒᵖ)
    (p : (G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj (op ((Over.map f).obj T.unop))) :
    (evaluationBaseChangeIso X Y f x).hom.hom.app T p =
      (G.map T.unop.hom.op.toLoc).toFunctor.map (restrictionIso f X.obj x).inv ≫
        (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).inv.toNatTrans.app _ ≫ p ≫
        (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).hom.toNatTrans.app _ ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map (restrictionIso f Y.obj x).hom := by
  have hi : (G.map T.unop.hom.op.toLoc).toFunctor.map ((Y.obj.app (.mk (op V))).toFunctor.map
      (Iso.refl ((F.map f.op.toLoc).toFunctor.obj x)).hom) = 𝟙 _ := by simp
  rw [evaluationBaseChangeIso_hom_app_eq, fiberHomEndpointTransport_hom_app]
  -- `p` lies over `t ≫ f` only up to unfolding `overMapPullback` and `Over.map`, so the section
  -- formula of the base change is applied as a term.
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hi).trans
    ((Category.comp_id _).trans (fiberHomBaseChangeIso_hom_app f x _ Y T p)))

/-- The comparison of the two image Hom sheaves respects the action of the band. -/
lemma evaluationBaseChangeIso_equivariant (T : (Over V)ᵒᵖ)
    (p : (G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj (op ((Over.map f).obj T.unop)))
    (a : Multiplicative (A.obj.obj (op T.unop.left))) :
    (evaluationBaseChangeIso X Y f x).hom.hom.app T (bG.homAct p a) =
      bG.homAct ((evaluationBaseChangeIso X Y f x).hom.hom.app T p) a := by
  rw [evaluationBaseChangeIso_hom_app_eq, evaluationBaseChangeIso_hom_app_eq]
  exact (congrArg _ (fiberHomBaseChangeIso_equivariant f x _ Y T p a)).trans
    (fiberHomEndpointTransport_equivariant Y _ _ T _ a)

end Evaluation

end CategoryTheory.Pseudofunctor.BandedMorphism
