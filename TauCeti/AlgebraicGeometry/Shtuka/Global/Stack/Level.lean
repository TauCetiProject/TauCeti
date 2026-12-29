/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Stack.Basic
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

* `TauCeti.AlgebraicGeometry.shtukaStack.restrict`: restriction of shtukas along `i`, with its
  effect on chains (`TauCeti.AlgebraicGeometry.shtukaStack.chain_app_obj_restrict_app_obj`) and
  Frobenius isomorphisms
  (`TauCeti.AlgebraicGeometry.shtukaStack.structureIso_restrict_app_obj_hom`);
* `TauCeti.AlgebraicGeometry.shtukaStack.trivial`: the trivial shtuka;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack`: the stack of shtukas with level structure;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.isStack_fppfTopology`: it is a stack;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.forget`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.universalLevel`: the underlying shtuka and its level
  structure;
* `TauCeti.AlgebraicGeometry.shtukaLevelStack.exists_forget_map_eq_iff`,
  `TauCeti.AlgebraicGeometry.shtukaLevelStack.faithful_forget_app`: morphisms of shtukas with level
  structure are the morphisms of shtukas compatible with the level structures.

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
open FiniteLocallyFreeSheaf (FixedRank)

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

-- The bodies of `restrict` and `trivial` are exposed so that the lemmas about points of
-- iso-inserters and of stacks of chains apply to them.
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

/-- The trivial chain `𝒪^n = 𝒪^n = ⋯ = 𝒪^n`, as a point of the Hecke stack. -/
@[expose]
def trivialChain : Stack.terminal ⟶ heckeStack c n x :=
  Stack.isoChain.lift.{u + 1, u} _ (fun _ ↦ Descent.freeVectorBundlePoint n _) fun _ ↦ Iso.refl _

/-- The bundles of the trivial chain are the free sheaves of rank `n`. -/
def trivialChainCompBundle (j : Fin (m + 1)) :
    trivialChain n c x ≫ heckeStack.bundle c n x j ≅ Descent.freeVectorBundlePoint n _ :=
  Stack.isoChain.liftCompProj.{u + 1, u} _ (fun _ ↦ Descent.freeVectorBundlePoint n _)
    (fun _ ↦ Iso.refl _) j

/-- The components of `trivialChainCompBundle` are identities. -/
@[simp]
lemma trivialChainCompBundle_hom_as_app (j : Fin (m + 1)) (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    (trivialChainCompBundle n c x j).hom.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_hom_as_app.{u + 1, u} _ _ _ j T

/-- The components of the inverse of `trivialChainCompBundle` are identities. -/
@[simp]
lemma trivialChainCompBundle_inv_as_app (j : Fin (m + 1)) (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    (trivialChainCompBundle n c x j).inv.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_inv_as_app.{u + 1, u} _ _ _ j T

/-- The **trivial shtuka**, as a point of the stack of shtukas: all its bundles are `𝒪^n`, its
modifications are identities, and its Frobenius isomorphism is the identification of the Frobenius
twist of `𝒪^n` with `𝒪^n`. -/
@[expose]
def trivial : Stack.terminal ⟶ shtukaStack ha c n x :=
  Stack.isoInserter.lift.{u + 1, u} _ _ (trivialChain n c x)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (trivialChainCompBundle n c x 0) _ ≪≫
      vectorBundleStack.freePointFrobeniusIso f S ha n ≪≫
        (trivialChainCompBundle n c x (Fin.last m)).symm)

/-- The chain of the trivial shtuka is the trivial chain. -/
@[simp]
lemma chain_app_obj_trivial_app_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    ((chain ha c n x).app T).toFunctor.obj (((trivial ha n c x).app T).toFunctor.obj z) =
      ((trivialChain n c x).app T).toFunctor.obj z := (rfl)

/-- The bundles of the trivial chain are the free sheaves of rank `n`. -/
@[simp]
lemma bundle_app_obj_trivialChain_app_obj (j : Fin (m + 1)) (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    ((heckeStack.bundle c n x j).app T).toFunctor.obj
        (((trivialChain n c x).app T).toFunctor.obj z) =
      Descent.freeVectorBundle n (((Over.fiberProduct S.left).obj
        (Over.mk (pullback.fst S.hom f))).obj T.as.unop) := (rfl)

/-- The modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivialChain_app_obj_hom (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) (j : Fin m) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivialChain n c x).app T).toFunctor.obj z) j).hom =
      𝟙 _ :=
  -- `trivialChain` is by definition the morphism `isoChain.lift` given by identities.
  Stack.isoChain.stepIso_lift_app_obj_hom.{u + 1, u} _ _ _ T z j

/-- The inverses of the modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivialChain_app_obj_inv (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) (j : Fin m) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivialChain n c x).app T).toFunctor.obj z) j).inv =
      𝟙 _ :=
  -- As for `stepIso_trivialChain_app_obj_hom`.
  Stack.isoChain.stepIso_lift_app_obj_inv.{u + 1, u} _ _ _ T z j

/-- The Frobenius isomorphism of the trivial shtuka is the identification of the Frobenius twist
of the free bundle with the free bundle. -/
@[simp]
lemma structureIso_trivial_app_obj_hom (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial ha n c x).app T).toFunctor.obj z)).hom =
      ((vectorBundleStack.freePointFrobeniusIso f S ha n).hom.as.app T).toNatTrans.app z :=
  -- As for `structureIso_restrict_app_obj_hom`, by the definition of `trivial`.
  Stack.isoChain.structureIso_lift_lift_app_obj_hom.{u + 1, u} _ _ _ _ z

/-- The inverse of the Frobenius isomorphism of the trivial shtuka, as in
`structureIso_trivial_app_obj_hom`. -/
@[simp]
lemma structureIso_trivial_app_obj_inv (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S.left)).obj T) :
    (Stack.isoInserter.structureIso.{u + 1, u}
        (((trivial ha n c x).app T).toFunctor.obj z)).inv =
      ((vectorBundleStack.freePointFrobeniusIso f S ha n).inv.as.app T).toNatTrans.app z :=
  -- As for `structureIso_restrict_app_obj_hom`, by the definition of `trivial`.
  Stack.isoChain.structureIso_lift_lift_app_obj_inv.{u + 1, u} _ _ _ _ z

end Trivial

end shtukaStack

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
abbrev universalLevel :
    forget ha n i h ≫ shtukaStack.restrictLevel ha n i h ≅
      Stack.twoFiberProduct.snd.{u + 1, u} _ _ ≫ shtukaStack.trivial ha n PEmpty.elim PEmpty.elim :=
  Stack.twoFiberProduct.iso.{u + 1, u} _ _

variable {ha n i h} {T : LocallyDiscrete (Over S.left)ᵒᵖ}

/-- The point of the stack of shtukas with level structure given by a point `z` of the stack of
shtukas and a trivialization `φ` of its restriction to `N`. -/
@[expose]
def mk (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    (shtukaLevelStack ha n i h).obj T :=
  ⟨z, default, φ⟩

/-- The shtuka underlying `mk z φ` is `z`. -/
@[simp]
lemma mk_fst (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    (mk z φ).fst = z := (rfl)

/-- The level structure of `mk z φ` is `φ`. -/
@[simp]
lemma mk_iso (z : (shtukaStack ha c n x).obj T)
    (φ : ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.obj z ≅
      ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.obj default) :
    (mk z φ).iso = φ := (rfl)

/-- **Morphisms of shtukas with level structure.** A morphism between the underlying shtukas comes
from a morphism of shtukas with level structure if and only if its restriction to `N` commutes with
the trivializations. -/
theorem exists_forget_map_eq_iff {z z' : (shtukaLevelStack ha n i h).obj T}
    (g : ((forget ha n i h).app T).toFunctor.obj z ⟶ ((forget ha n i h).app T).toFunctor.obj z') :
    (∃ g' : z ⟶ z', ((forget ha n i h).app T).toFunctor.map g' = g) ↔
      ((shtukaStack.restrictLevel ha n i h).app T).toFunctor.map g ≫
          ((universalLevel ha n i h).hom.as.app T).toNatTrans.app z' =
        ((universalLevel ha n i h).hom.as.app T).toNatTrans.app z ≫
          ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.map
            (eqToHom (Subsingleton.elim _ _)) := by
  constructor
  · rintro ⟨g', rfl⟩
    exact g'.w.trans (congrArg (_ ≫ ·)
      (congrArg ((shtukaStack.trivial ha n PEmpty.elim PEmpty.elim).app T).toFunctor.map
        (Subsingleton.elim _ _)))
  · exact fun hg ↦ ⟨⟨g, eqToHom (Subsingleton.elim _ _), hg⟩, rfl⟩

/-- **A morphism of shtukas with level structure is determined by the morphism of shtukas**: the
functor forgetting the level structure is faithful. -/
theorem faithful_forget_app (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    ((forget ha n i h).app T).toFunctor.Faithful :=
  have : ((shtukaStack.trivial ha n (PEmpty.elim : PEmpty.{1} → Fin m)
      (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom))).app T).toFunctor.Faithful :=
    ⟨fun _ ↦ Subsingleton.elim _ _⟩
  inferInstance

end shtukaLevelStack

end Level

end

end TauCeti.AlgebraicGeometry
