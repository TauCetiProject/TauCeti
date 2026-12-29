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

import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# The forgetful functors from commutative algebras preserve limits and connected colimits

The forgetful functor `CommAlgCat k ⥤ CommRingCat` is, up to natural isomorphism, the forgetful
functor of the equivalent category of commutative rings under `k`. That functor preserves
connected colimits, so the forgetful functor from commutative algebras preserves them too; in
particular it preserves pushouts. It does not preserve binary coproducts: the coproduct of `A`
and `B` in `CommAlgCat k` is `A ⊗[k] B`, not `A ⊗[ℤ] B`.

The functor from commutative rings under `k` also preserves all limits. Hence so do the forgetful
functors from commutative algebras to commutative rings and to algebras.

## Main declarations

* `TauCeti.CommAlgCat.underForgetIsoForget₂`: the forgetful functor to rings factors through
  rings under `k`.
* `TauCeti.CommAlgCat.preservesLimits_forget₂CommRingCat` and
  `TauCeti.CommAlgCat.preservesLimits_forget₂AlgCat`: the forgetful functors to commutative rings
  and to algebras preserve limits.
* `TauCeti.CommAlgCat.preservesColimitsOfShape_forget₂_of_isConnected`: the forgetful functor to
  commutative rings preserves connected colimits.
* `TauCeti.CommAlgCat.preservesColimitsOfShape_restrictScalars_of_isConnected`: restriction of
  scalars preserves connected colimits.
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

/-- The forgetful functor from commutative `k`-algebras to commutative rings preserves limits. -/
instance preservesLimits_forget₂CommRingCat :
    PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
  preservesLimits_of_natIso (underForgetIsoForget₂ k)

/-- The forgetful functor from commutative `k`-algebras to `k`-algebras preserves limits. -/
instance preservesLimits_forget₂AlgCat :
    PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) (AlgCat.{u} k)) := by
  -- the algebra and the ring of a commutative algebra have the same underlying set by definition
  have : PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget (AlgCat.{u} k)) :=
    inferInstanceAs (PreservesLimits
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ forget CommRingCat.{u}))
  have : ReflectsLimits (forget (AlgCat.{u} k)) := reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves _ (forget (AlgCat.{u} k))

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
/-- Restriction of scalars along a ring homomorphism preserves connected colimits of commutative
algebras, in particular pushouts. -/
instance preservesColimitsOfShape_restrictScalars_of_isConnected {K : Type u} [CommRing K]
    (f : k →+* K) {J : Type*} [Category* J] [IsConnected J] :
    PreservesColimitsOfShape J (_root_.CommAlgCat.restrictScalars.{u} f) :=
  -- Restriction of scalars does not change the underlying rings.
  have : PreservesColimitsOfShape J (_root_.CommAlgCat.restrictScalars.{u} f ⋙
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
