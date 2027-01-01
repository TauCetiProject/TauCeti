/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.OfRetract

/-!
# Idempotents split in relative Hopf modules

Let `A` be a comodule algebra over a bialgebra `H`. The image of an idempotent endomorphism of a
relative Hopf module over `A` is again a relative Hopf module, so the category of relative Hopf
modules is idempotent complete. No flatness of `H` is needed, because the image of an idempotent is
a direct summand.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe w u v t

namespace TauCeti.RelativeHopfModuleCat

open Comodule (coact)

variable {R : Type u} {H : Type v} {A : Type t} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The category of relative Hopf modules is idempotent complete. -/
instance : IsIdempotentComplete (RelativeHopfModuleCat.{w} R H A) where
  idempotents_split X p hp := by
    have hpp (x : X) : p.hom (p.hom x) = p.hom x :=
      by rw [← hom_comp_apply, hp]
    let i := (LinearMap.range p.hom).subtype
    let r := p.hom.rangeRestrict
    have hir : i ∘ₗ r = p.hom := LinearMap.subtype_comp_rangeRestrict _
    have hri : r ∘ₗ i = .id := LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext <|
      (congrArg p.hom hx.symm).trans ((hpp x).trans hx)
    -- The same identities for the underlying `R`-linear maps.
    have hir' : i.restrictScalars R ∘ₗ r.restrictScalars R = p.hom.restrictScalars R :=
      LinearMap.ext fun x ↦ LinearMap.congr_fun hir x
    have hri' : r.restrictScalars R ∘ₗ i.restrictScalars R = .id :=
      LinearMap.ext fun x ↦ LinearMap.congr_fun hri x
    have h : TensorProduct.map (i.restrictScalars R ∘ₗ r.restrictScalars R) .id ∘ₗ
        coact (R := R) (C := H) = coact ∘ₗ i.restrictScalars R ∘ₗ r.restrictScalars R := by
      rw [hir']
      exact LinearMap.ext fun x ↦ (p.map_coact x).symm
    let := Comodule.ofRetract _ _ hri' h
    have hrc (x : X) :
        coact (R := R) (C := H) (r x) = (r.restrictScalars R).rTensor H (coact x) := by
      have hx := (Comodule.ofRetractProj _ _ hri' h).map_coact_apply x
      rw [Comodule.ofRetractProj_toLinearMap, Comodule.ofRetractProj_apply] at hx
      exact hx.symm
    have hic (y : LinearMap.range p.hom) :
        coact (R := R) (C := H) (i y) = (i.restrictScalars R).rTensor H (coact y) := by
      have hy := (Comodule.ofRetractι _ _ hri' h).map_coact_apply y
      rw [Comodule.ofRetractι_toLinearMap, Comodule.ofRetractι_apply] at hy
      exact hy.symm
    have := IsRelativeHopfModule.of_surjective (R := R) (H := H) r p.hom.surjective_rangeRestrict
      hrc
    exact ⟨of R H A (LinearMap.range p.hom), ofHom i hic, ofHom r hrc, hom_ext hri, hom_ext hir⟩

end TauCeti.RelativeHopfModuleCat
