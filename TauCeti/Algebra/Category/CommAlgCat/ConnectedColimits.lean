/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# The forgetful functor from commutative algebras preserves connected colimits

The forgetful functor `CommAlgCat k ⥤ CommRingCat` is, up to natural isomorphism, the forgetful
functor of the equivalent category of commutative rings under `k`. That functor preserves
connected colimits, so the forgetful functor from commutative algebras preserves them too; in
particular it preserves pushouts. It does not preserve binary coproducts: the coproduct of `A`
and `B` in `CommAlgCat k` is `A ⊗[k] B`, not `A ⊗[ℤ] B`.

Since rings under `k` have the colimits of connected diagrams created by the forgetful functor,
the forgetful functor from commutative `k`-algebras also reflects connected colimits. Restriction
of scalars along `k →+* K` commutes with the forgetful functors to rings, so it preserves
connected colimits: a pushout of `K`-algebras is a pushout of the underlying `k`-algebras.

## Main declarations

* `TauCeti.CommAlgCat.underForgetIsoForget₂`: the forgetful functor to rings factors through
  rings under `k`.
* `TauCeti.CommAlgCat.preservesColimitsOfShape_forget₂_of_isConnected`: the forgetful functor to
  commutative rings preserves connected colimits.
* `TauCeti.CommAlgCat.reflectsColimitsOfShape_forget₂_of_isConnected`: it also reflects
  connected colimits.
* `TauCeti.CommAlgCat.preservesColimitsOfShape_restrictScalars_of_isConnected`: restriction of
  scalars along a ring map preserves connected colimits, in particular pushouts.
* `TauCeti.CommAlgCat.isPushout_of_isPullback`: a pullback square in the affine site
  `(CommAlgCat k)ᵒᵖ` is a pushout square of the underlying ring maps.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- The forgetful functor from commutative `k`-algebras to commutative rings is the forgetful
functor of rings under `k`, composed with the equivalence `commAlgCatEquivUnder`. -/
noncomputable def underForgetIsoForget₂ :
    (commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget _ ≅
      forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    -- Both functors send `f` to the ring map underlying `f.hom` (`AlgHom.toUnder_right` and
    -- `CommAlgCat.forget₂_commRingCat_map`); the objects agree only up to the coercion of `k`
    -- to `CommRingCat.of k`, which blocks rewriting, so the elements are compared directly.
    ext a
    exact AlgHom.toUnder_right f.hom a

/-- The forgetful functor from commutative `k`-algebras to commutative rings preserves connected
colimits, in particular pushouts. -/
instance preservesColimitsOfShape_forget₂_of_isConnected {J : Type*} [Category* J]
    [IsConnected J] :
    PreservesColimitsOfShape J (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
  preservesColimitsOfShape_of_natIso (underForgetIsoForget₂ k)

/-- The forgetful functor from commutative `k`-algebras to commutative rings reflects connected
colimits. -/
instance reflectsColimitsOfShape_forget₂_of_isConnected {J : Type*} [Category* J]
    [IsConnected J] :
    ReflectsColimitsOfShape J (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
  reflectsColimitsOfShape_of_natIso (underForgetIsoForget₂ k)

variable {k} in
/-- Restriction of scalars along a ring map `k →+* K` preserves connected colimits, in particular
pushouts: it commutes with the forgetful functors to commutative rings, which preserve and, over
`k`, reflect connected colimits. -/
instance preservesColimitsOfShape_restrictScalars_of_isConnected {K : Type u} [CommRing K]
    (g : k →+* K) {J : Type*} [Category* J] [IsConnected J] :
    PreservesColimitsOfShape J (_root_.CommAlgCat.restrictScalars.{u} g) :=
  have : PreservesColimitsOfShape J (_root_.CommAlgCat.restrictScalars.{u} g ⋙
      forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) := by
    rw [_root_.CommAlgCat.restrictScalars_comp_forget₂]
    infer_instance
  preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})

variable {k} in
/-- **Pullbacks in the affine site are pushouts of rings.** A pullback square in
`(CommAlgCat k)ᵒᵖ` is, on underlying commutative rings, a pushout square. -/
theorem isPushout_of_isPullback {P X Y S : (_root_.CommAlgCat.{u} k)ᵒᵖ} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) :
    IsPushout (CommRingCat.ofHom (f.unop.hom : S.unop →+* X.unop))
      (CommRingCat.ofHom (g.unop.hom : S.unop →+* Y.unop))
      (CommRingCat.ofHom (fst.unop.hom : X.unop →+* P.unop))
      (CommRingCat.ofHom (snd.unop.hom : Y.unop →+* P.unop)) := by
  have hpo := h.unop.map (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})
  simpa only [_root_.CommAlgCat.forget₂_commRingCat_map] using hpo.flip

end TauCeti.CommAlgCat
