/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Actions of a presheaf of monoids on a pseudofunctor

Let `M` be a presheaf of monoids on a category `C` and `F` a `Cat`-valued pseudofunctor on `Cᵒᵖ`,
such as a stack for a topology on `C`. An action of `M` on `F` assigns to every section `c` of `M`
over `U` an endofunctor `x ↦ c • x` of the fibre `F(U)`, with isomorphisms
* `1 • x ≅ x`,
* `(a * b) • x ≅ a • (b • x)`,
* `(c • x)|_V ≅ c|_V • x|_V`,

natural in `x`. These isomorphisms are part of the structure, and they satisfy coherence axioms: the
two identifications of `(a * b * c) • x` with `a • (b • (c • x))` agree, multiplying by a unit gives
the unit isomorphism, and restriction is compatible with the unit and multiplication isomorphisms,
with identities and with composites.

This is the notion of an action of a multiplicative monoid, for example of the affine line, on a
stack. For an action of `𝔸¹` with a vertex, as on a cone stack, Behrend and Fantechi
(Definition 1.5) list the isomorphisms for the multiplication and for the scalar `1`, together with
one from the vertex to multiplication by the scalar `0`, and leave their compatibilities to the
reader. Here the axioms for the isomorphisms for `1`, for products and for restriction are spelled
out. The vertex and its isomorphism are not part of the structure, and nothing is required of a
scalar `0`.

The isomorphisms are indexed by sections `a`, `b`, `c` together with a proof that `c = a * b`, and
similarly for the other two, so that the axioms can be stated without transporting along equalities
of sections.

## Main declarations

* `TauCeti.Stack.MonoidAction M F`: an action of the presheaf of monoids `M` on the pseudofunctor
  `F`.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1,
  Definition 1.5.
-/

public section

universe t v' u' v u

open CategoryTheory Opposite Bicategory

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C]

/-- An action of a presheaf of monoids `M` on a `Cat`-valued pseudofunctor `F`: an endofunctor
`smul c` of the fibre `F(U)` for every section `c` of `M` over `U`, with specified isomorphisms
expressing compatibility with the unit, the multiplication and restriction, which are subject to
coherence axioms. -/
structure MonoidAction (M : Cᵒᵖ ⥤ MonCat.{t}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) where
  /-- The endofunctor of `F(U)` given by a section of `M` over `U`. -/
  smul {U : C} (c : M.obj (op U)) : F.obj (.mk (op U)) ⥤ F.obj (.mk (op U))
  /-- The unit acts trivially. -/
  oneIso {U : C} (c : M.obj (op U)) (h : c = 1) : smul c ≅ 𝟭 _
  /-- A product acts by the composite of the actions. -/
  mulIso {U : C} (a b c : M.obj (op U)) (h : c = a * b) : smul c ≅ smul b ⋙ smul a
  /-- The action commutes with restriction. -/
  resIso {U V : C} (f : V ⟶ U) (c : M.obj (op U)) (d : M.obj (op V)) (h : d = M.map f.op c) :
    smul c ⋙ (F.map f.op.toLoc).toFunctor ≅ (F.map f.op.toLoc).toFunctor ⋙ smul d
  /-- The two identifications of `(a * b * c) • x` with `a • (b • (c • x))` agree. -/
  mul_assoc {U : C} (a b c ab bc abc : M.obj (op U)) (hab : ab = a * b) (hbc : bc = b * c)
    (h : abc = ab * c) (h' : abc = a * bc) (x : F.obj (.mk (op U))) :
    (mulIso ab c abc h).hom.app x ≫ (mulIso a b ab hab).hom.app ((smul c).obj x) =
      (mulIso a bc abc h').hom.app x ≫ (smul a).map ((mulIso b c bc hbc).hom.app x)
  /-- The identification of `(1 * c) • x` with `1 • (c • x)` is inverse to the unit isomorphism. -/
  one_mul {U : C} (a c : M.obj (op U)) (ha : a = 1) (h : c = a * c) (x : F.obj (.mk (op U))) :
    (mulIso a c c h).hom.app x ≫ (oneIso a ha).hom.app ((smul c).obj x) = 𝟙 _
  /-- The identification of `(c * 1) • x` with `c • (1 • x)` is inverse to the unit isomorphism. -/
  mul_one {U : C} (a c : M.obj (op U)) (ha : a = 1) (h : c = c * a) (x : F.obj (.mk (op U))) :
    (mulIso c a c h).hom.app x ≫ (smul c).map ((oneIso a ha).hom.app x) = 𝟙 _
  /-- Restriction along an identity is compatible with the unit comparison of `F`. -/
  res_id {U : C} (c : M.obj (op U)) (h : c = M.map (𝟙 U).op c) (x : F.obj (.mk (op U))) :
    (resIso (𝟙 U) c c h).hom.app x ≫ (smul c).map ((F.mapId (.mk (op U))).hom.toNatTrans.app x) =
      (F.mapId (.mk (op U))).hom.toNatTrans.app ((smul c).obj x)
  /-- Restriction along a composite is compatible with the composition comparison of `F`. -/
  res_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (c : M.obj (op U)) (d : M.obj (op V))
    (e : M.obj (op W)) (hd : d = M.map f.op c) (he : e = M.map g.op d)
    (h : e = M.map (g ≫ f).op c) (x : F.obj (.mk (op U))) :
    (F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((smul c).obj x) ≫
        (F.map g.op.toLoc).toFunctor.map ((resIso f c d hd).hom.app x) ≫
          (resIso g d e he).hom.app ((F.map f.op.toLoc).toFunctor.obj x) =
      (resIso (g ≫ f) c e h).hom.app x ≫
        (smul e).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)
  /-- Restriction is compatible with the unit isomorphism. -/
  res_one {U V : C} (f : V ⟶ U) (c : M.obj (op U)) (d : M.obj (op V)) (h : d = M.map f.op c)
    (hc : c = 1) (hd : d = 1) (x : F.obj (.mk (op U))) :
    (resIso f c d h).hom.app x ≫ (oneIso d hd).hom.app ((F.map f.op.toLoc).toFunctor.obj x) =
      (F.map f.op.toLoc).toFunctor.map ((oneIso c hc).hom.app x)
  /-- Restriction is compatible with the multiplication isomorphism. -/
  res_mul {U V : C} (f : V ⟶ U) (a b c : M.obj (op U)) (a' b' c' : M.obj (op V))
    (ha : a' = M.map f.op a) (hb : b' = M.map f.op b) (hc : c' = M.map f.op c)
    (h : c = a * b) (h' : c' = a' * b') (x : F.obj (.mk (op U))) :
    (F.map f.op.toLoc).toFunctor.map ((mulIso a b c h).hom.app x) ≫
        (resIso f a a' ha).hom.app ((smul b).obj x) ≫
          (smul a').map ((resIso f b b' hb).hom.app x) =
      (resIso f c c' hc).hom.app x ≫
        (mulIso a' b' c' h').hom.app ((F.map f.op.toLoc).toFunctor.obj x)

end TauCeti.Stack

end
