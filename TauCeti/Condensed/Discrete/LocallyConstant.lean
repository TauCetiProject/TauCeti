/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Discrete.LocallyConstant
public import Mathlib.Condensed.Functors
public import TauCeti.Topology.Category.Profinite.Basic

/-!
# Discrete condensed sets: finite sets and morphisms from compact Hausdorff spaces

For a finite set `T`, the condensed set represented by the finite profinite set `T` is the
discrete condensed set on `T` (`TauCeti.toProfiniteCompProfiniteToCondensedIso`, natural in `T`):
on sections over a compact Hausdorff space `X`, a continuous map `X → T` is the same as a locally
constant one, since `T` is discrete.

Morphisms from the condensed set of a compact Hausdorff space `S` to the discrete condensed set on
a set `A` are the locally constant maps `S → A` (`CondensedSet.LocallyConstant.toCondensedHomEquiv`,
by the Yoneda lemma); composites with continuous maps agree exactly when they agree pointwise
(`CondensedSet.LocallyConstant.map_comp_eq_map_comp_iff`). A condensed set `X` with `X.IsDiscrete`
is the discrete condensed set on its underlying set (`CondensedSet.locallyConstantFunctorObjIso`).
-/

public section

universe u

open CategoryTheory Functor Opposite

noncomputable section

namespace TauCeti

open Condensed

/-- For a finite set `T`, the condensed set represented by the finite profinite set `T` is the
discrete condensed set on `T`: a continuous map from a compact Hausdorff space to the finite
discrete space `T` is the same as a locally constant one. -/
def toProfiniteCompProfiniteToCondensedIso :
    FintypeCat.toProfinite.{u} ⋙ profiniteToCondensed ≅
      FintypeCat.incl ⋙ uliftFunctor.{u + 1} ⋙ CondensedSet.LocallyConstant.functor :=
  NatIso.ofComponents (fun T ↦ ObjectProperty.isoMk _ <| NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun (g : ULift.{u + 1} (X.unop ⟶ profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T))) :=
        ⟨ULift.up ∘ g.down.hom.hom,
          ((IsLocallyConstant.iff_continuous _).2 g.down.hom.hom.continuous).comp _⟩
      invFun (f : LocallyConstant X.unop (ULift.{u + 1} T)) :=
        ⟨CompHausLike.ofHom _ ⟨ULift.down ∘ f, (f.isLocallyConstant.comp _).continuous⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl) fun _ ↦ rfl

/-- On sections over `X`, `toProfiniteCompProfiniteToCondensedIso` regards a continuous map
`X → T` as a locally constant one. -/
@[simp]
lemma toProfiniteCompProfiniteToCondensedIso_hom_hom_app_apply (T : FintypeCat.{u})
    (X : CompHaus.{u}ᵒᵖ)
    (g : ULift.{u + 1} (X.unop ⟶ profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T)))
    (x : X.unop) :
    (dsimp% (toProfiniteCompProfiniteToCondensedIso.hom.app T).hom.app X g) x =
      ULift.up (g.down x) :=
  (rfl)

/-- On sections over `X`, the inverse of `toProfiniteCompProfiniteToCondensedIso` regards a
locally constant map `X → T` as a continuous one. -/
@[simp]
lemma toProfiniteCompProfiniteToCondensedIso_inv_hom_app_apply (T : FintypeCat.{u})
    (X : CompHaus.{u}ᵒᵖ) (f : LocallyConstant X.unop (ULift.{u + 1} T)) (x : X.unop) :
    (dsimp% ULift.down (α := X.unop ⟶ profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T))
      ((toProfiniteCompProfiniteToCondensedIso.inv.app T).hom.app X f)) x =
      (f x).down :=
  (rfl)

end TauCeti

namespace CondensedSet.LocallyConstant

variable {A : Type (u + 1)}

/-- Morphisms from the condensed set of a compact Hausdorff space `S` to the discrete condensed set
on `A` are the locally constant maps `S → A`. -/
def toCondensedHomEquiv {S : CompHaus.{u}} :
    (S.toCondensed ⟶ functor.obj A) ≃ LocallyConstant S A :=
  (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1}

/-- `CondensedSet.LocallyConstant.toCondensedHomEquiv` is Mathlib's Yoneda equivalence for
sheaves on compact Hausdorff spaces. -/
theorem toCondensedHomEquiv_apply {S : CompHaus.{u}} (F : S.toCondensed ⟶ functor.obj A) :
    toCondensedHomEquiv F = (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1} F :=
  (rfl)

/-- The locally constant map corresponding to a morphism `F` is the section of `F` over `S` at the
identity of `S`. -/
theorem toCondensedHomEquiv_eq_hom_app {S : CompHaus.{u}} (F : S.toCondensed ⟶ functor.obj A) :
    toCondensedHomEquiv F = F.hom.app (op S) ⟨𝟙 S⟩ :=
  (rfl)

/-- Composing with the morphism `functor.map g` induced by a map `g : A ⟶ B` composes the
corresponding locally constant map with `g`. -/
@[simp]
theorem toCondensedHomEquiv_comp_map {B : Type (u + 1)} {S : CompHaus.{u}}
    (F : S.toCondensed ⟶ functor.obj A) (g : A ⟶ B) :
    toCondensedHomEquiv (F ≫ functor.map g) = (toCondensedHomEquiv F).map g :=
  (rfl)

/-- Composing with a continuous map `α` composes the corresponding locally constant map with `α`. -/
@[simp]
theorem toCondensedHomEquiv_map_comp {L S : CompHaus.{u}} (α : L ⟶ S)
    (F : S.toCondensed ⟶ functor.obj A) :
    toCondensedHomEquiv (compHausToCondensed.map α ≫ F) =
      (toCondensedHomEquiv F).comap α.hom.hom :=
  ((coherentTopology CompHaus.{u}).uliftYonedaEquiv_naturality F α).symm

/-- For morphisms `F` and `G` from the condensed sets of compact Hausdorff spaces to the discrete
condensed set on `A`, the composites with continuous maps `α` and `β` agree exactly when the
corresponding locally constant maps agree at `α l` and `β l` for every point `l`. -/
theorem map_comp_eq_map_comp_iff {L S S' : CompHaus.{u}} (α : L ⟶ S) (β : L ⟶ S')
    (F : S.toCondensed ⟶ functor.obj A) (G : S'.toCondensed ⟶ functor.obj A) :
    compHausToCondensed.map α ≫ F = compHausToCondensed.map β ≫ G ↔
      ∀ l, toCondensedHomEquiv F (α l) = toCondensedHomEquiv G (β l) := by
  refine toCondensedHomEquiv.injective.eq_iff.symm.trans ?_
  rw [toCondensedHomEquiv_map_comp, toCondensedHomEquiv_map_comp, LocallyConstant.ext_iff]
  -- The underlying function of a morphism of compact Hausdorff spaces is its continuous map.
  simp only [LocallyConstant.coe_comap, Function.comp_apply]
  exact Iff.rfl

end CondensedSet.LocallyConstant

namespace CondensedSet

variable (X : CondensedSet.{u}) [X.IsDiscrete]

/-- A discrete condensed set is the discrete condensed set on its underlying set. -/
def locallyConstantFunctorObjIso :
    LocallyConstant.functor.obj ((Condensed.underlying _).obj X) ≅ X :=
  have : IsIso (LocallyConstant.adjunction.counit.app X) :=
    ((isDiscrete_tfae X).out 1 5).1 ‹X.IsDiscrete›
  asIso (LocallyConstant.adjunction.counit.app X)

/-- The isomorphism `CondensedSet.locallyConstantFunctorObjIso` is the counit of the adjunction
between `CondensedSet.LocallyConstant.functor` and the underlying set. -/
@[simp]
theorem locallyConstantFunctorObjIso_hom :
    (locallyConstantFunctorObjIso X).hom = LocallyConstant.adjunction.counit.app X :=
  (rfl)

end CondensedSet
