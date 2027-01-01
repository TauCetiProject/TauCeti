/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Twisted.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.LineBundleAction
public import TauCeti.CategoryTheory.Monoidal.Action.Inserter

/-!
# Line bundles act on twisted shtukas

Let `k` be a finite field with `q` elements, `X` and `S` schemes over `k`, and `p : S × X ⟶ X` the
projection. A line bundle `L` on `X` acts on the twisted shtukas over `S` (`TwistedShtuka`)

```text
E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m,      (τE₀)⟦δ⟧ ≅ E_m
```

by tensoring every bundle with `p^* L`. Since `(Frob_S × id_X) ≫ p = p`, the Frobenius twist of
`p^* L ⊗ E₀` is `p^* L ⊗ τE₀`, and tensoring with a line bundle commutes with fractional twists. So
`p^* L ⊗ E_j` is again a twisted shtuka, with the same legs, signs and coefficients `δ`. The tensor
products of line bundles act by the associators, and the maps of line bundles act on these shtukas:
this is an action of the monoidal category of line bundles on `X`.

## Main declarations

* `FrobeniusDivisors.frobeniusTwistLeftLinear`: the Frobenius twist of Iwahori bundles on `S × X` is
  left-linear for the action of line bundles on `X`;
* the instance `MonoidalLeftAction (InvertibleSheaf X) (TwistedShtuka 𝔇 c n x μ δ)`;
* `TwistedShtuka.actionObj_chain`, `TwistedShtuka.actionObj_frobeniusIso_hom_hom_app` and
  `TwistedShtuka.actionObj_frobeniusIso_inv_hom_app`: the chain and the Frobenius isomorphism of
  `L ⊙ₗ E`;
* `TwistedShtuka.actionAssocIso_hom_hom_hom`, `TwistedShtuka.actionUnitIso_hom_hom_hom` and their
  inverse forms: the structure isomorphisms of the action.

The quotient by this action is the subject of
`TauCeti/AlgebraicGeometry/Shtuka/Twisted/PicardQuotient.lean`.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {σ : Type w} {I : Type w'} [Fintype I] {m : ℕ}

namespace FrobeniusDivisors

variable (𝔇 : FrobeniusDivisors ha f S σ) (n : ℕ)

/-- Line bundles on `X` act on the Iwahori bundles on `S × X` by tensoring with their pullbacks. -/
abbrev bundleAction : MonoidalLeftAction (InvertibleSheaf X) (IwahoriBundle 𝔇.divisor n) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

attribute [local instance] bundleAction

/-- **The Frobenius twist commutes with tensoring by line bundles on `X`**, since the projection
`S × X ⟶ X` does not change under composition with `Frob_S × id_X`. -/
instance frobeniusTwistLeftLinear : (𝔇.frobeniusTwist n).LeftLinear (InvertibleSheaf X) :=
  IwahoriBundle.pullbackLeftLinear _ _ _
    (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)

/-- The members of the comparison `τ(L ⊙ₗ E) ⟶ L ⊙ₗ τE` are the comparisons of the pullback of
`p^* L ⊗ E(ψ_* d)` along `Frob_S × id_X` with the tensor product of `p^* L` and `τE(d)`. -/
@[simp]
theorem frobeniusTwist_δₗ_hom_app (L : InvertibleSheaf X) (E : IwahoriBundle 𝔇.divisor n)
    (d : σ →₀ ℤ) : (δₗ (𝔇.frobeniusTwist n) L E).hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
          (E.obj.obj (d.mapDomain 𝔇.index))).hom :=
  -- The Frobenius twist is a pullback of Iwahori bundles, by definition.
  IwahoriBundle.pullbackLeftLinear_δₗ_hom_app _ _ _ _ L E d

/-- The members of the comparison `L ⊙ₗ τE ⟶ τ(L ⊙ₗ E)`, which are inverse to those in
`frobeniusTwist_δₗ_hom_app`. -/
@[simp]
theorem frobeniusTwist_μₗ_hom_app (L : InvertibleSheaf X) (E : IwahoriBundle 𝔇.divisor n)
    (d : σ →₀ ℤ) : (μₗ (𝔇.frobeniusTwist n) L E).hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
          (E.obj.obj (d.mapDomain 𝔇.index))).inv :=
  -- The Frobenius twist is a pullback of Iwahori bundles, by definition.
  IwahoriBundle.pullbackLeftLinear_μₗ_hom_app _ _ _ _ L E d

end FrobeniusDivisors

namespace TwistedShtuka

variable {𝔇 : FrobeniusDivisors ha f S σ} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {μ : I → ℤˣ} {δ : σ →₀ ℤ}

variable (𝔇 c n x μ) in
/-- Line bundles on `X` act on chains of modifications on `S × X` by tensoring with their
pullbacks. -/
abbrev chainAction : MonoidalLeftAction (InvertibleSheaf X) (Chain 𝔇 c n x μ) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

attribute [local instance] FrobeniusDivisors.bundleAction chainAction

/-! The functors that define twisted shtukas are left-linear for the action of line bundles on `X`,
because they are so for the action of line bundles on `S × X`. -/

/-- The functor `C ↦ E_j` is left-linear for the action of line bundles on `X`. -/
local instance (j : Fin (m + 1)) : (IwahoriHeckeChain.bundleFunctor 𝔇.divisor n (legsCompl c x) c
    (fun i ↦ graphSection (x i)) μ j).LeftLinear (InvertibleSheaf X) :=
  Functor.restrictLeftLinear _ _

/-- The fractional twists are left-linear for the action of line bundles on `X`. -/
local instance (v : σ →₀ ℤ) :
    (shiftFunctor (IwahoriBundle 𝔇.divisor n) v).LeftLinear (InvertibleSheaf X) :=
  Functor.restrictLeftLinear _ _

/-- **Line bundles on `X` act on twisted shtukas** by tensoring every bundle of the chain with the
pullback of the line bundle to `S × X`. The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`,
tensored with `L`, by the comparison of the pullback of `L` with its Frobenius twist. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (TwistedShtuka 𝔇 c n x μ δ) :=
  ObjectProperty.fullSubcategoryMonoidalLeftAction _

variable (L : InvertibleSheaf X) (E : TwistedShtuka 𝔇 c n x μ δ)

/-! The next four lemmas, `actionObj_chain`, `actionObj_bundle`, `actionHomRight_hom_hom` and
`actionHomLeft_hom_hom`, are not `simp` lemmas, because `simp` proves them from the general lemmas
on iso-inserters. -/

/-- The chain of `L ⊙ₗ E` is that of `E`, tensored with the pullback of `L`. -/
theorem actionObj_chain :
    (L ⊙ₗ E).chain = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊙ₗ E.chain :=
  (rfl)

/-- The bundles of `L ⊙ₗ E` are those of `E`, tensored with the pullback of `L`. -/
theorem actionObj_bundle (j : Fin (m + 1)) :
    (L ⊙ₗ E).bundle j = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊙ₗ E.bundle j :=
  (rfl)

/-- A line bundle acts on a morphism of twisted shtukas by acting on the morphism of chains. -/
theorem actionHomRight_hom_hom {E F : TwistedShtuka 𝔇 c n x μ δ} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊴ₗ φ.hom.hom :=
  (rfl)

/-- A morphism of line bundles acts on a twisted shtuka by the action of its pullback on the
chain. -/
theorem actionHomLeft_hom_hom {L L' : InvertibleSheaf X} (u : L ⟶ L') :
    (u ⊵ₗ E).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).map u ⊵ₗ E.chain :=
  (rfl)

/-! The structure isomorphisms of the action are those of the action of line bundles on `S × X` on
the chain of `E`, after the monoidal comparisons of the pullback along `S × X ⟶ X`. These lemmas are
not `simp` lemmas either, because the general lemmas on iso-inserters apply to their left-hand
sides. -/

/-- The associativity isomorphism of the action, on the underlying chains. -/
theorem actionAssocIso_hom_hom_hom (M : InvertibleSheaf X) :
    (αₗ L M E).hom.hom.hom =
      Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback (pullback.snd S.hom f)) L M ⊵ₗ E.chain ≫
        (αₗ ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L)
          ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj M) E.chain).hom :=
  congr(($(Inserter.monoidalLeftActionStruct_actionAssocIso L M E.obj)).hom.hom).trans
    (Functor.restrictMonoidalLeftAction_actionAssocIso_hom _ L M E.chain)

/-- The inverse of the associativity isomorphism of the action, on the underlying chains. -/
theorem actionAssocIso_inv_hom_hom (M : InvertibleSheaf X) :
    (αₗ L M E).inv.hom.hom =
      (αₗ ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L)
          ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj M) E.chain).inv ≫
        Functor.LaxMonoidal.μ (InvertibleSheaf.pullback (pullback.snd S.hom f)) L M ⊵ₗ E.chain :=
  congr(($(Inserter.monoidalLeftActionStruct_actionAssocIso L M E.obj)).inv.hom).trans
    (Functor.restrictMonoidalLeftAction_actionAssocIso_inv _ L M E.chain)

/-- The unit isomorphism of the action, on the underlying chains. -/
theorem actionUnitIso_hom_hom_hom :
    (λₗ[InvertibleSheaf X] E).hom.hom.hom =
      Functor.OplaxMonoidal.η (InvertibleSheaf.pullback (pullback.snd S.hom f)) ⊵ₗ E.chain ≫
        (λₗ E.chain).hom :=
  congr(($(Inserter.monoidalLeftActionStruct_actionUnitIso E.obj)).hom.hom).trans
    (Functor.restrictMonoidalLeftAction_actionUnitIso_hom _ E.chain)

/-- The inverse of the unit isomorphism of the action, on the underlying chains. -/
theorem actionUnitIso_inv_hom_hom :
    (λₗ[InvertibleSheaf X] E).inv.hom.hom =
      (λₗ E.chain).inv ≫
        Functor.LaxMonoidal.ε (InvertibleSheaf.pullback (pullback.snd S.hom f)) ⊵ₗ E.chain :=
  congr(($(Inserter.monoidalLeftActionStruct_actionUnitIso E.obj)).inv.hom).trans
    (Functor.restrictMonoidalLeftAction_actionUnitIso_inv _ E.chain)

/-- For the first bundle `E₀` of a chain, the members of the comparison
`(τ(L ⊙ₗ E₀))⟦δ⟧ ⟶ L ⊙ₗ (τE₀)⟦δ⟧` are those of the comparison for the Frobenius twist. -/
private theorem bundleFunctorCompFrobeniusTwist_δₗ_hom_app (C : Chain 𝔇 c n x μ) (d : σ →₀ ℤ) :
    (δₗ (IwahoriHeckeChain.bundleFunctor 𝔇.divisor n (legsCompl c x) c
        (fun i ↦ graphSection (x i)) μ 0 ⋙ 𝔇.frobeniusTwist n ⋙
          shiftFunctor (IwahoriBundle 𝔇.divisor n) δ) L C).hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
          (((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).obj C).obj.obj
            ((d + δ).mapDomain 𝔇.index))).hom := by
  rw [Functor.OplaxLeftLinear.comp_δₗ, Functor.OplaxLeftLinear.comp_δₗ,
    Functor.restrictLeftLinear_δₗ, Functor.restrictLeftLinear_δₗ]
  have h₁ := (congrArg (Scheme.Modules.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
    (IwahoriHeckeChain.bundleFunctor_δₗ_hom_app C 0
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L)
        ((d + δ).mapDomain 𝔇.index))).trans (CategoryTheory.Functor.map_id _ _)
  have h₂ := 𝔇.frobeniusTwist_δₗ_hom_app n L
    ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).obj C) (d + δ)
  have h₃ := IwahoriBundle.shiftFunctor_δₗ_hom_app δ
    ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L)
      ((𝔇.frobeniusTwist n).obj ((IwahoriHeckeChain.bundleFunctor _ _ _ _ _ _ 0).obj C)) d
  -- The members of `(-)⟦δ⟧` and of the Frobenius twist of a morphism are members, respectively
  -- pullbacks of members, of the morphism, by definition.
  exact (congr($h₁ ≫ $h₂ ≫ $h₃)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The members of the Frobenius isomorphism of `L ⊙ₗ E`: they are those of the Frobenius
isomorphism of `E`, tensored with `p^* L`, after the comparison of the Frobenius twist of
`p^* L ⊗ E₀` with `p^* L ⊗ τE₀`. -/
@[simp]
theorem actionObj_frobeniusIso_hom_hom_app (d : σ →₀ ℤ) :
    (L ⊙ₗ E).frobeniusIso.hom.hom.app d =
      (InvertibleSheaf.pullbackTensorModulesIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
          ((E.bundle 0).obj.obj ((d + δ).mapDomain 𝔇.index))).hom ≫
        ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L).obj ◁
          E.frobeniusIso.hom.hom.app d := by
  have h := (frobeniusIso_hom (L ⊙ₗ E)).trans 
      (Inserter.monoidalLeftActionStruct_actionObj_hom L E.obj)
  rw [Functor.restrictLeftLinear_μₗ, ← frobeniusIso_hom E] at h
  replace h := congr(($h).hom.app d)
  have h₁ := bundleFunctorCompFrobeniusTwist_δₗ_hom_app (δ := δ) L E.chain d
  have h₂ := IwahoriHeckeChain.bundleFunctor_μₗ_hom_app E.chain (Fin.last m)
    ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) d
  -- The members of `L ⊴ₗ φ` are `p^* L ◁ φ(d)`, by definition.
  exact h.trans ((congr($h₁ ≫ (L ⊴ₗ E.frobeniusIso.hom).hom.app d ≫ $h₂)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _)))

/-- The members of the inverse of the Frobenius isomorphism of `L ⊙ₗ E`. -/
@[simp]
theorem actionObj_frobeniusIso_inv_hom_app (d : σ →₀ ℤ) :
    (L ⊙ₗ E).frobeniusIso.inv.hom.app d =
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L).obj ◁
          E.frobeniusIso.inv.hom.app d ≫
        (InvertibleSheaf.pullbackTensorModulesIsoOfEq
          (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
            ((E.bundle 0).obj.obj ((d + δ).mapDomain 𝔇.index))).inv :=
  let G := ObjectProperty.ι (IsIwahoriChain 𝔇.divisor n) ⋙ (CategoryTheory.evaluation _ _).obj d
  -- The morphisms underlying `G.mapIso e` are `e.hom.hom.app d` and `e.inv.hom.app d`, by
  -- definition.
  (Iso.inv_eq_inv (G.mapIso (L ⊙ₗ E).frobeniusIso)
    (InvertibleSheaf.pullbackTensorModulesIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) L
          ((E.bundle 0).obj.obj ((d + δ).mapDomain 𝔇.index)) ≪≫
      whiskerLeftIso _ (G.mapIso E.frobeniusIso))).mpr (actionObj_frobeniusIso_hom_hom_app L E d)

end TwistedShtuka

end

end TauCeti.AlgebraicGeometry
