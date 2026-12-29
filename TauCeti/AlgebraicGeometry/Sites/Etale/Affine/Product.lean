/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

import TauCeti.AlgebraicGeometry.Limits.Affine.Basic
import TauCeti.CategoryTheory.Limits.MorphismProperty
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite products of affine étale objects

Over an affine scheme `X`, finite products in `X.Etale` preserve affineness of the
underlying schemes. In particular, for a surjective étale map `U ⟶ X` with `U` affine,
every term of its Čech nerve is affine. Quasi-compact quasi-separated étale objects are closed
under finite wide pullbacks over a quasi-compact quasi-separated étale object.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u v

/-- A finite fibre product of affine étale schemes over an affine base is affine. -/
instance Etale.isAffine_pi_left {X : Scheme.{u}} [IsAffine X] {ι : Type v} [Finite ι]
    (V : ι → X.Etale) [∀ i, IsAffine (V i).left] : IsAffine (∏ᶜ V).left := by
  have (i : ι) : IsAffine ((Etale.forget X).obj (V i)).left := by
    rw [Etale.forget_obj_left]
    infer_instance
  simpa only [Etale.forget_obj_left] using
    IsAffine.of_isIso (X := ((Etale.forget X).obj (∏ᶜ V)).left)
      (PreservesProduct.iso (Etale.forget X) V).hom.left

/-- A finite wide pullback of quasi-compact quasi-separated étale objects over a quasi-compact
quasi-separated étale object has quasi-compact quasi-separated underlying scheme. -/
theorem Etale.qcqs_widePullback {S : Scheme.{u}} {U : S.Etale} [CompactSpace U.left]
    [QuasiSeparatedSpace U.left] {ι : Type} [Finite ι] {V : ι → S.Etale}
    (f : ∀ i, V i ⟶ U)
    (hV : ∀ i, CompactSpace (V i).left ∧ QuasiSeparatedSpace (V i).left) :
    CompactSpace (widePullback U V f).left ∧ QuasiSeparatedSpace (widePullback U V f).left := by
  let L := Etale.forget S ⋙ CategoryTheory.Over.forget S
  let Q : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @QuasiSeparated
  have : Q.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : Q.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  let P := Q.inverseImage L
  have : P.IsMultiplicative := inferInstanceAs (Q.inverseImage L).IsMultiplicative
  have : P.IsStableUnderBaseChange := inferInstanceAs (Q.inverseImage L).IsStableUnderBaseChange
  let F := Discrete.functor (fun i ↦ Over.mk (f i))
  have hF := IsLimit.ofRightAdjoint (Over.ConstructProducts.conesEquiv U F).symm.toAdjunction
    (limit.isLimit (WidePullbackShape.wideCospan U V f))
  have hP : P (WidePullback.base f) := by
    refine P.overObj.prop_of_isLimit_fan hF fun i ↦ ?_
    have := (hV i).1
    have := (hV i).2
    exact ⟨inferInstanceAs (QuasiCompact (f i).left),
      (quasiSeparated_iff_quasiSeparatedSpace (f i).left).mpr inferInstance⟩
  have : QuasiCompact (WidePullback.base f).left := hP.1
  have : QuasiSeparated (WidePullback.base f).left := hP.2
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (WidePullback.base f).left,
    quasiSeparatedSpace_of_quasiSeparated (WidePullback.base f).left⟩

end AlgebraicGeometry.Scheme
