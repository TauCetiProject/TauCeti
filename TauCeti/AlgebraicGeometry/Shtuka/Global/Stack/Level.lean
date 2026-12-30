/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Stack.Restrict
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Point
import TauCeti.CategoryTheory.Sites.Descent.Pi
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The stack of global shtukas with level structure

Let `k` be a finite field, let `f : X ⟶ Spec k`, for instance a smooth projective curve, and let
`i : N ⟶ X` be a morphism over `k`, in the applications the inclusion of a finite subscheme, the
_level_. Let `S` be a scheme over `k`, and let `(x_j)_{j ∈ I}` be legs over `S` that avoid `N`. This
file defines the stack `shtukaLevelStack ha n i h` over `S` of global shtukas of rank `n` with these
legs and a full level structure along `N`: a trivialization of the restriction to `N`, as a shtuka
without legs. For the moduli stack of shtukas with level structure over `(X ∖ N)^I`, take for `S`
this fibre power and for the `x_j` the projections.

The definition uses only operations on stacks. Restriction of shtukas to `N` is a morphism
`shtukaStack.restrictLevel` from the stack of shtukas on `S × X` to that of shtukas without legs on
`S × N`. The trivial shtuka is a point `shtukaStack.trivial` of the latter stack, that is, a
morphism from the terminal pseudofunctor. The stack of shtukas with level structure is the 2-fibre
product of these two morphisms, so it is a stack in groupoids for the fpqc and fppf topologies. On
the chains of modifications the restriction is pullback along `T × N ⟶ T × X`, for `T` over `S`, by
`modificationChainStack.restrictObjEquivIso`. The groupoids of the shtukas `GlobalShtuka` with the
level structures `GlobalShtuka.LevelStructure` are not compared with the fibres here.

## Main declarations

* `TauCeti.AlgebraicGeometry.shtukaStack.restrictLevel`: restriction of shtukas to `N`;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack`: the stack of shtukas with level structure;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.isStack_fppfTopology`: it is a stack;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.forget`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.universalLevelStructure`: the underlying shtuka and
  its level structure;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.mk`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.levelStructure`: a point is a shtuka with a
  trivialization of its restriction to `N`;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.exists_forget_map_eq_iff`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.isoMk`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.faithful_forget_app`: morphisms of shtukas with level
  structure are the morphisms of shtukas compatible with the level structures.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {m : ℕ}

section Level

variable (ha : Nat.card k = p ^ a) (n : ℕ) {c : I → Fin m} {x : I → (S ⟶ Over.mk f)}
  {N : Over (Spec (.of k))} (i : N ⟶ Over.mk f) (h : LegsAvoid c x i)

/-- **Restriction to the level**, as a morphism of stacks. If the legs avoid `i : N ⟶ X`, a shtuka
on `S × X` restricts to a shtuka without legs on `S × N`. This is the version for stacks of the
functor `GlobalShtuka.restrictLevel i h`. -/
abbrev shtukaStack.restrictLevel :
    shtukaStack ha c n x ⟶
      shtukaStack ha (PEmpty.elim : PEmpty.{1} → Fin m) n
        (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)) :=
  shtukaStack.restrict ha n i fun j ↦ le_top.trans (by
    rw [Over.pullbackLeftHom_left]
    exact (legsAvoid_iff.mp h j).ge)

/-- The **stack of global shtukas with full level structure** along `i : N ⟶ X`, for legs which
avoid `N`. It classifies the shtukas of `shtukaStack ha c n x` with an isomorphism of their
restriction to `N` with the trivial shtuka. It abbreviates a 2-fibre product, so the API of
`TauCeti.Stack.twoFiberProduct` applies; for instance a morphism into it is a morphism to
`shtukaStack ha c n x` with a trivialization of its restriction to `N`. -/
abbrev shtukaLevelStack : LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.twoFiberProduct.{u + 1, u} (shtukaStack.restrictLevel ha n i h)
    (shtukaStack.trivial ha n (PEmpty.elim : PEmpty.{1} → Fin m) PEmpty.elim)

namespace shtukaLevelStack

-- The lemmas on points and morphisms below are those of `Stack.twoFiberProduct.overPoint`, stated
-- for `forget` and `levelStructure`, which are by definition its first projection and its
-- `structureIso`.

/-- The fibres of the stack of global shtukas with level structure are groupoids. This is not an
instance, because instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    IsGroupoid ((shtukaLevelStack ha n i h).obj T) :=
  inferInstance

/-- **Global shtukas with level structure form an fpqc stack.** This is not an instance, because
instance search already finds it. -/
theorem isStack_fpqcTopology :
    (shtukaLevelStack ha n i h).IsStack (Scheme.fpqcTopology.over S.left) :=
  inferInstance

/-- **Global shtukas with level structure form an fppf stack.** This is not an instance, because
instance search already finds it. -/
theorem isStack_fppfTopology :
    (shtukaLevelStack ha n i h).IsStack (Scheme.fppfTopology.over S.left) :=
  inferInstance

-- The body is exposed because the statements of the lemmas below on level structures and morphisms
-- involve the shtuka underlying `mk z φ` or a pullback.
/-- Forget the level structure. -/
@[expose]
def forget : shtukaLevelStack ha n i h ⟶ shtukaStack ha c n x :=
  Stack.twoFiberProduct.fst.{u + 1, u} _ _

/-- The universal level structure: a trivialization of the restriction to `N` of the universal
shtuka. -/
abbrev universalLevelStructure :
    forget ha n i h ≫ shtukaStack.restrictLevel ha n i h ≅
      Stack.twoFiberProduct.snd.{u + 1, u} _ _ ≫ shtukaStack.trivial ha n PEmpty.elim PEmpty.elim :=
  Stack.twoFiberProduct.iso.{u + 1, u} _ _

variable {ha n i h} {T : LocallyDiscrete (Over S.left)ᵒᵖ}

/-- The point of the stack of shtukas with level structure given by a point `z` of the stack of
shtukas and a trivialization `φ` of its restriction to `N`. Its underlying shtuka and level
structure are computed by `forget_app_obj_mk` and `levelStructure_mk`. -/
abbrev mk (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    (shtukaLevelStack ha n i h).obj T :=
  Stack.twoFiberProduct.overPoint.mk.{u + 1, u} z φ

/-- The shtuka underlying `mk z φ` is `z`. -/
@[simp]
lemma forget_app_obj_mk (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    ((forget ha n i h).app T).toFunctor.obj (mk z φ) = z := (rfl)

/-- The shtuka underlying the pullback of a shtuka with level structure is the pullback of the
underlying shtuka. -/
@[simp]
lemma forget_app_obj_map_obj {T' : LocallyDiscrete (Over S.left)ᵒᵖ} (g : T ⟶ T')
    (z : (shtukaLevelStack ha n i h).obj T) :
    ((forget ha n i h).app T').toFunctor.obj
        (((shtukaLevelStack ha n i h).map g).toFunctor.obj z) =
      ((shtukaStack ha c n x).map g).toFunctor.obj
        (((forget ha n i h).app T).toFunctor.obj z) := (rfl)

/-- The morphism of shtukas underlying the pullback of a morphism of shtukas with level structure is
the pullback of the underlying morphism. -/
@[simp]
lemma forget_app_map_map_map {T' : LocallyDiscrete (Over S.left)ᵒᵖ} (g : T ⟶ T')
    {z z' : (shtukaLevelStack ha n i h).obj T} (b : z ⟶ z') :
    ((forget ha n i h).app T').toFunctor.map
        (((shtukaLevelStack ha n i h).map g).toFunctor.map b) =
      ((shtukaStack ha c n x).map g).toFunctor.map
        (((forget ha n i h).app T).toFunctor.map b) := (rfl)

/-- The level structure of a point of the stack of shtukas with level structure: the trivialization
of the restriction to `N` of its underlying shtuka. By `mk_levelStructure`, every point has the form
`mk z φ`, so `levelStructure_mk` determines the level structure of any point. That of a pullback is
computed by `levelStructure_map_obj_hom`. -/
def levelStructure (z : (shtukaLevelStack ha n i h).obj T) :
    ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj
        (((forget ha n i h).app T).toFunctor.obj z) ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default :=
  Stack.twoFiberProduct.overPoint.structureIso.{u + 1, u} z

/-- The level structure of `mk z φ` is `φ`. -/
@[simp]
lemma levelStructure_mk (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    levelStructure (mk z φ) = φ :=
  Stack.twoFiberProduct.overPoint.structureIso_mk.{u + 1, u} z φ

/-- A shtuka with level structure is given by its underlying shtuka and its level structure. -/
@[simp]
lemma mk_levelStructure (z : (shtukaLevelStack ha n i h).obj T) :
    mk (((forget ha n i h).app T).toFunctor.obj z) (levelStructure z) = z :=
  Stack.twoFiberProduct.overPoint.mk_structureIso.{u + 1, u} z

/-- The level structure of the pullback of `z` along `g` is the pullback of that of `z`, up to the
naturality isomorphisms of the restriction to `N` and of the trivial shtuka. The last factor is the
image of the equality between the pullback of the unique object of the terminal pseudofunctor and
the unique object. -/
@[simp]
lemma levelStructure_map_obj_hom {T' : LocallyDiscrete (Over S.left)ᵒᵖ} (g : T ⟶ T')
    (z : (shtukaLevelStack ha n i h).obj T) :
    (levelStructure (((shtukaLevelStack ha n i h).map g).toFunctor.obj z)).hom =
      ((shtukaStack.restrictLevel ha n i h).naturality g).hom.toNatTrans.app
          (((forget ha n i h).app T).toFunctor.obj z) ≫
        ((shtukaStack ha (PEmpty.elim : PEmpty.{1} → Fin m) n
            (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom))).map g).toFunctor.map
              (levelStructure z).hom ≫
          ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).naturality g).inv.toNatTrans.app
              default ≫
            ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T').toFunctor.map
              (eqToHom (Unique.eq_default _)) :=
  Stack.twoFiberProduct.overPoint.structureIso_map_obj_hom.{u + 1, u} g z

/-- The inverse of the level structure of the pullback of `z` along `g`, as in
`levelStructure_map_obj_hom`. -/
@[simp]
lemma levelStructure_map_obj_inv {T' : LocallyDiscrete (Over S.left)ᵒᵖ} (g : T ⟶ T')
    (z : (shtukaLevelStack ha n i h).obj T) :
    (levelStructure (((shtukaLevelStack ha n i h).map g).toFunctor.obj z)).inv =
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T').toFunctor.map
          (eqToHom (Unique.eq_default _).symm) ≫
        ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).naturality g).hom.toNatTrans.app
            default ≫
          ((shtukaStack ha (PEmpty.elim : PEmpty.{1} → Fin m) n
            (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom))).map g).toFunctor.map
              (levelStructure z).inv ≫
            ((shtukaStack.restrictLevel ha n i h).naturality g).inv.toNatTrans.app
              (((forget ha n i h).app T).toFunctor.obj z) :=
  Stack.twoFiberProduct.overPoint.structureIso_map_obj_inv.{u + 1, u} g z

/-- Morphisms of shtukas with level structure commute with the level structures. -/
@[reassoc (attr := simp)]
lemma map_forget_comp_levelStructure_hom {z z' : (shtukaLevelStack ha n i h).obj T} (b : z ⟶ z') :
    ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map
        (((forget ha n i h).app T).toFunctor.map b) ≫ (levelStructure z').hom =
      (levelStructure z).hom :=
  Stack.twoFiberProduct.overPoint.map_fst_comp_structureIso_hom.{u + 1, u} b

/-- **Morphisms of shtukas with level structure.** A morphism between the underlying shtukas comes
from a morphism of shtukas with level structure if and only if its restriction to `N` commutes with
the trivializations. -/
theorem exists_forget_map_eq_iff {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ⟶ ((forget ha n i h).app T).toFunctor.obj z') :
    (∃ g' : z ⟶ z', ((forget ha n i h).app T).toFunctor.map g' = g) ↔
      ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g ≫ (levelStructure z').hom =
        (levelStructure z).hom :=
  -- `forget` sends objects and morphisms to their component `fst`, and `levelStructure` is
  -- `overPoint.structureIso`, by definition.
  Stack.twoFiberProduct.overPoint.exists_fst_eq_iff.{u + 1, u} g

/-- An isomorphism of shtukas with level structure, from an isomorphism of the underlying shtukas
whose restriction to `N` commutes with the trivializations. The underlying isomorphism is computed
by `forget_app_map_isoMk_hom`. -/
def isoMk {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ≅ ((forget ha n i h).app T).toFunctor.obj z')
    (hg : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g.hom ≫
      (levelStructure z').hom = (levelStructure z).hom) : z ≅ z' :=
  -- As for `exists_forget_map_eq_iff`.
  Stack.twoFiberProduct.overPoint.isoMk.{u + 1, u} g hg

/-- The isomorphism of shtukas underlying `isoMk g hg` is `g`. -/
@[simp]
lemma forget_app_map_isoMk_hom {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ≅ ((forget ha n i h).app T).toFunctor.obj z')
    (hg : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g.hom ≫
      (levelStructure z').hom = (levelStructure z).hom) :
    ((forget ha n i h).app T).toFunctor.map (isoMk g hg).hom = g.hom :=
  -- As for `exists_forget_map_eq_iff`.
  Stack.twoFiberProduct.overPoint.isoMk_hom_fst.{u + 1, u} g hg

/-- The inverse of the isomorphism of shtukas underlying `isoMk g hg` is the inverse of `g`. -/
@[simp]
lemma forget_app_map_isoMk_inv {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ≅ ((forget ha n i h).app T).toFunctor.obj z')
    (hg : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g.hom ≫
      (levelStructure z').hom = (levelStructure z).hom) :
    ((forget ha n i h).app T).toFunctor.map (isoMk g hg).inv = g.inv :=
  -- As for `exists_forget_map_eq_iff`.
  Stack.twoFiberProduct.overPoint.isoMk_inv_fst.{u + 1, u} g hg

variable (ha n i h) in
/-- **A morphism of shtukas with level structure is determined by the morphism of shtukas**: the
functor forgetting the level structure is faithful. -/
instance faithful_forget_app (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    ((forget ha n i h).app T).toFunctor.Faithful :=
  Stack.twoFiberProduct.faithful_fst_app.{u + 1, u} _ _ T

end shtukaLevelStack

end Level

end

end TauCeti.AlgebraicGeometry
