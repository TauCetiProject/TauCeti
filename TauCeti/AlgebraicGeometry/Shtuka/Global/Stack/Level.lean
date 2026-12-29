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

/-- Forget the level structure. -/
abbrev forget : shtukaLevelStack ha n i h ⟶ shtukaStack ha c n x :=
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
structure are computed by `Stack.twoFiberProduct.overPoint.mk_fst` and
`Stack.twoFiberProduct.overPoint.structureIso_mk`. -/
abbrev mk (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    (shtukaLevelStack ha n i h).obj T :=
  Stack.twoFiberProduct.overPoint.mk.{u + 1, u} z φ

/-- The level structure of a point of the stack of shtukas with level structure: the trivialization
of the restriction to `N` of its underlying shtuka. The point is recovered from its shtuka and its
level structure by `Stack.twoFiberProduct.overPoint.mk_structureIso`, and the level structure of a
pullback is computed by `Stack.twoFiberProduct.overPoint.structureIso_map_obj_hom`. -/
abbrev levelStructure (z : (shtukaLevelStack ha n i h).obj T) :
    ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj
        (((forget ha n i h).app T).toFunctor.obj z) ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default :=
  Stack.twoFiberProduct.overPoint.structureIso.{u + 1, u} z

/-- **Morphisms of shtukas with level structure.** A morphism between the underlying shtukas comes
from a morphism of shtukas with level structure if and only if its restriction to `N` commutes with
the trivializations. -/
theorem exists_forget_map_eq_iff {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ⟶ ((forget ha n i h).app T).toFunctor.obj z') :
    (∃ g' : z ⟶ z', ((forget ha n i h).app T).toFunctor.map g' = g) ↔
      ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g ≫ (levelStructure z').hom =
        (levelStructure z).hom :=
  -- The first projection sends objects and morphisms to their component `fst` by definition.
  Stack.twoFiberProduct.overPoint.exists_fst_eq_iff.{u + 1, u} g

/-- An isomorphism of shtukas with level structure, from an isomorphism of the underlying shtukas
whose restriction to `N` commutes with the trivializations. The underlying isomorphism is computed
by `Stack.twoFiberProduct.overPoint.isoMk_hom_fst`. -/
abbrev isoMk {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ≅ ((forget ha n i h).app T).toFunctor.obj z')
    (hg : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g.hom ≫
      (levelStructure z').hom = (levelStructure z).hom) : z ≅ z' :=
  -- As for `exists_forget_map_eq_iff`.
  Stack.twoFiberProduct.overPoint.isoMk.{u + 1, u} g hg

variable (ha n i h) in
/-- **A morphism of shtukas with level structure is determined by the morphism of shtukas**: the
functor forgetting the level structure is faithful. This is not an instance, because instance search
already finds it. -/
theorem faithful_forget_app (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    ((forget ha n i h).app T).toFunctor.Faithful :=
  inferInstance

end shtukaLevelStack

end Level

end

end TauCeti.AlgebraicGeometry
