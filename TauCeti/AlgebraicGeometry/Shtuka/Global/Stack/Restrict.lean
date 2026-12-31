/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Stack.Basic

/-!
# Restriction of global shtukas on the stack, and the trivial shtuka

Let `k` be a finite field, let `f : X ⟶ Spec k`, for instance a smooth projective curve, and let `S`
be a scheme over `k`. For a morphism `i : N ⟶ X` over `k`, pullback along
`id_S × i : S × N ⟶ S × X` sends global shtukas on `S × X` to global shtukas on `S × N`, provided
the legs on `N` are chosen so that the complements of their graphs are mapped into the complements
of the graphs of the legs on `X`. This file defines this restriction as a morphism between the
stacks `shtukaStack`. It also defines the trivial shtuka, whose bundles are `𝒪^n`, as a point of the
stack: a morphism from the terminal pseudofunctor.

On the chains of modifications, restriction is pullback along `T × N ⟶ T × X`, for `T` over `S`, by
`modificationChainStack.restrictObjEquivIso`.

## Main declarations

* `TauCeti.AlgebraicGeometry.shtukaStack.restrict`: restriction of shtukas along `i`, with its
  effect on chains (`TauCeti.AlgebraicGeometry.shtukaStack.chain_app_obj_restrict_app_obj`) and
  Frobenius isomorphisms
  (`TauCeti.AlgebraicGeometry.shtukaStack.structureIso_restrict_app_obj_hom`);
* `TauCeti.AlgebraicGeometry.shtukaStack.trivial`: the trivial shtuka, with its chain
  (`TauCeti.AlgebraicGeometry.shtukaStack.chain_app_obj_trivial_app_obj`) and Frobenius isomorphism
  (`TauCeti.AlgebraicGeometry.shtukaStack.structureIso_trivial_app_obj_hom`).

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {m : ℕ}

namespace shtukaStack

variable (ha : Nat.card k = p ^ a) (n : ℕ)

section Restrict

variable {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {J : Type w'} [Fintype J] {c' : J → Fin m}
  {N : Over (Spec (.of k))} (i : N ⟶ Over.mk f) {x' : J → (S ⟶ Over.mk N.hom)}
  (h : ∀ j, legsCompl c' x' j ≤ (Over.pullbackLeftHom S.hom i).left ⁻¹ᵁ legsCompl c x j)

-- The bodies of `restrict` and `trivial` are exposed because the statements of
-- `structureIso_restrict_app_obj_hom` and `structureIso_trivial_app_obj_hom` compare morphisms
-- whose sources and targets involve the bundles of the image of a point.
/-- **Restriction of shtukas**, as a morphism of stacks. For a morphism `i : N ⟶ X` over `k`, it
pulls back a shtuka on `S × X` along `id_S × i : S × N ⟶ S × X`. The result is a shtuka on `S × N`
with legs `x'`, provided the complements of the graphs of the new legs are mapped into the
complements of the graphs of the old ones. -/
@[expose]
def restrict : shtukaStack ha c n x ⟶ shtukaStack ha c' n x' :=
  Stack.isoInserter.map.{u + 1, u}
    (modificationChainStack.restrict n (Over.pullbackLeftHom S.hom i) h)
    (Pseudofunctor.mappingRestrict _ (Over.pullbackLeftHom S.hom i))
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (vectorBundleStack.frobeniusRestrictIso S ha n i) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (Stack.isoChain.mapCompProj _ _ _ 0).symm _ ≪≫ α_ _ _ _)
    (Stack.isoChain.mapCompProj _ _ _ (Fin.last m)).symm

/-- The chain of the restriction of a shtuka is the restriction of its chain. -/
@[simp]
lemma chain_app_obj_restrict_app_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (shtukaStack ha c n x).obj T) :
    ((chain ha c' n x').app T).toFunctor.obj (((restrict ha n i h).app T).toFunctor.obj z) =
      ((modificationChainStack.restrict n (Over.pullbackLeftHom S.hom i) h).app T).toFunctor.obj
        (((chain ha c n x).app T).toFunctor.obj z) := (rfl)

/-- The morphism of chains of the restriction of a morphism of shtukas is the restriction of its
morphism of chains. -/
@[simp]
lemma chain_app_map_restrict_app_map (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    {z z' : (shtukaStack ha c n x).obj T} (g : z ⟶ z') :
    ((chain ha c' n x').app T).toFunctor.map (((restrict ha n i h).app T).toFunctor.map g) =
      ((modificationChainStack.restrict n (Over.pullbackLeftHom S.hom i) h).app T).toFunctor.map
        (((chain ha c n x).app T).toFunctor.map g) := (rfl)

/-- The Frobenius isomorphism of the restriction of a shtuka is the restriction of its Frobenius
isomorphism, up to the commutation of restriction with the Frobenius twist. -/
@[simp]
lemma structureIso_restrict_app_obj_hom (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (shtukaStack ha c n x).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((restrict ha n i h).app T).toFunctor.obj z)).hom =
      ((vectorBundleStack.frobeniusRestrictIso S ha n i).inv.as.app T).toNatTrans.app
          (((bundle ha c n x 0).app T).toFunctor.obj z) ≫
        ((Pseudofunctor.mappingRestrict _ (Over.pullbackLeftHom S.hom i)).app T).toFunctor.map
          (Stack.isoInserter.structureIso.{u + 1, u} z).hom :=
  -- `restrict` is by definition the morphism of iso-inserters in the lemma.
  Stack.isoChain.structureIso_map_map_app_obj_hom.{u + 1, u} _ _ _ _ _ _ z

/-- The inverse of the Frobenius isomorphism of the restriction of a shtuka, as in
`structureIso_restrict_app_obj_hom`. -/
@[simp]
lemma structureIso_restrict_app_obj_inv (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (shtukaStack ha c n x).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((restrict ha n i h).app T).toFunctor.obj z)).inv =
      ((Pseudofunctor.mappingRestrict _ (Over.pullbackLeftHom S.hom i)).app T).toFunctor.map
          (Stack.isoInserter.structureIso.{u + 1, u} z).inv ≫
        ((vectorBundleStack.frobeniusRestrictIso S ha n i).hom.as.app T).toNatTrans.app
          (((bundle ha c n x 0).app T).toFunctor.obj z) :=
  -- As for `structureIso_restrict_app_obj_hom`.
  Stack.isoChain.structureIso_map_map_app_obj_inv.{u + 1, u} _ _ _ _ _ _ z

end Restrict

section Trivial

variable (c : I → Fin m) (x : I → (S ⟶ Over.mk f))

/-- The **trivial shtuka**, as a point of the stack of shtukas: all its bundles are `𝒪^n`, its
modifications are identities, and its Frobenius isomorphism is the identification of the Frobenius
twist of `𝒪^n` with `𝒪^n`. -/
@[expose]
def trivial : Stack.terminal ⟶ shtukaStack ha c n x :=
  Stack.isoInserter.lift.{u + 1, u} _ _
    (modificationChainStack.trivial n (Y := Over.mk (pullback.fst S.hom f)) (legsCompl c x))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (modificationChainStack.trivialCompBundle n
        (Y := Over.mk (pullback.fst S.hom f)) (legsCompl c x) 0) _ ≪≫
      vectorBundleStack.freePointFrobeniusIso f S ha n ≪≫
        (modificationChainStack.trivialCompBundle n
          (Y := Over.mk (pullback.fst S.hom f)) (legsCompl c x) (Fin.last m)).symm)

/-- The chain of the trivial shtuka is the trivial chain. -/
@[simp]
lemma chain_app_obj_trivial_app_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    ((chain ha c n x).app T).toFunctor.obj (((trivial ha n c x).app T).toFunctor.obj z) =
      ((modificationChainStack.trivial n (Y := Over.mk (pullback.fst S.hom f))
        (legsCompl c x)).app T).toFunctor.obj z := (rfl)

/-- The Frobenius isomorphism of the trivial shtuka is the identification of the Frobenius twist
of the free bundle with the free bundle. -/
@[simp]
lemma structureIso_trivial_app_obj_hom (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial ha n c x).app T).toFunctor.obj z)).hom =
      ((vectorBundleStack.freePointFrobeniusIso f S ha n).hom.as.app T).toNatTrans.app z := by
  unfold trivial
  rw [modificationChainStack.trivialCompBundle_def, modificationChainStack.trivialCompBundle_def]
  -- The trivial chain is by definition the morphism `isoChain.lift` in the lemma.
  exact Stack.isoChain.structureIso_lift_lift_app_obj_hom.{u + 1, u} _ _ _ _ _ z

/-- The inverse of the Frobenius isomorphism of the trivial shtuka, as in
`structureIso_trivial_app_obj_hom`. -/
@[simp]
lemma structureIso_trivial_app_obj_inv (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial ha n c x).app T).toFunctor.obj z)).inv =
      ((vectorBundleStack.freePointFrobeniusIso f S ha n).inv.as.app T).toNatTrans.app z := by
  unfold trivial
  rw [modificationChainStack.trivialCompBundle_def, modificationChainStack.trivialCompBundle_def]
  -- The trivial chain is by definition the morphism `isoChain.lift` in the lemma.
  exact Stack.isoChain.structureIso_lift_lift_app_obj_inv.{u + 1, u} _ _ _ _ _ z

end Trivial

end shtukaStack

end

end TauCeti.AlgebraicGeometry
