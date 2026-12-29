/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.AlgebraicGeometry.Limits.Affine.Basic
import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite products of affine étale objects

Over an affine scheme `X`, finite products in `X.Etale` preserve affineness of the
underlying schemes. In particular, for a surjective étale map `U ⟶ X` with `U` affine,
every term of its Čech nerve is affine. More generally, finite wide pullbacks of affine étale
objects over a quasi-compact quasi-separated étale object are quasi-compact and quasi-separated.
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory.Limits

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

/-- A finite wide pullback of affine étale objects over a quasi-compact quasi-separated
étale object has quasi-compact quasi-separated underlying scheme. -/
theorem Etale.qcqs_widePullback {S : Scheme.{u}} {U : S.Etale} [CompactSpace U.left]
    [QuasiSeparatedSpace U.left] {ι : Type} [Finite ι] {V : ι → S.Etale}
    (f : ∀ i, V i ⟶ U) (hV : ∀ i, IsAffine (V i).left)
    [HasWidePullback U V f] :
    CompactSpace (widePullback U V f).left ∧ QuasiSeparatedSpace (widePullback U V f).left := by
  let L := Etale.forget S ⋙ CategoryTheory.Over.forget S
  let Q : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @QuasiSeparated
  have : Q.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : Q.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  let P := Q.inverseImage L
  have : P.IsMultiplicative := inferInstanceAs (Q.inverseImage L).IsMultiplicative
  have : P.IsStableUnderBaseChange := inferInstanceAs (Q.inverseImage L).IsStableUnderBaseChange
  let e : PEmpty ↪ ι := Function.Embedding.ofIsEmpty
  let b := WidePullback.base (fun i ↦ f (e i))
  have hb : IsIso b := by
    have h : IsInitial (C := WidePullbackShape (PEmpty : Type)) none := by
      refine IsInitial.ofUniqueHom (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      cases j with
      | none => exact 𝟙 _
      | some i => exact i.elim
    exact isIso_π_of_isInitial h (WidePullbackShape.wideCospan U _ (fun i ↦ f (e i)))
  have hP : P (WidePullback.base f) := by
    rw [← widePullbackMapOfFun_base f e]
    refine P.comp_mem _ _ (widePullbackMapOfFun_mem_of_injective P f e fun i _ ↦ ?_)
      (P.of_isIso b)
    have : IsAffine (V i).left := hV i
    exact ⟨inferInstanceAs (QuasiCompact (f i).left),
      (quasiSeparated_iff_quasiSeparatedSpace (f i).left).mpr inferInstance⟩
  have : QuasiCompact (WidePullback.base f).left := hP.1
  have : QuasiSeparated (WidePullback.base f).left := hP.2
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (WidePullback.base f).left,
    quasiSeparatedSpace_of_quasiSeparated (WidePullback.base f).left⟩

end AlgebraicGeometry.Scheme
