/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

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
    let δ := (r.restrictScalars R).rTensor H ∘ₗ coact (R := R) (C := H) (M := X) ∘ₗ
      i.restrictScalars R
    have hr : (r.restrictScalars R).rTensor H ∘ₗ coact = δ ∘ₗ r.restrictScalars R := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [δ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      rw [← LinearMap.comp_apply i, hir]
      have h : r.restrictScalars R ∘ₗ p.hom.restrictScalars R = r.restrictScalars R :=
        LinearMap.ext fun x ↦ Subtype.ext (hpp x)
      rw [p.map_coact, ← LinearMap.rTensor_comp_apply, h]
    let := Comodule.ofSurjective (r.restrictScalars R) p.hom.surjective_rangeRestrict δ
      (by rw [← LinearMap.rTensor_def]; exact hr)
    have hrc (x : X) : coact (R := R) (C := H) (r x) = (r.restrictScalars R).rTensor H (coact x) :=
      (LinearMap.congr_fun hr x).symm
    have := IsRelativeHopfModule.of_surjective (R := R) (H := H) r p.hom.surjective_rangeRestrict
      hrc
    refine ⟨of R H A (LinearMap.range p.hom), ofHom i fun y ↦ ?_, ofHom r hrc,
      hom_ext (LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext ?_), hom_ext hir⟩
    · obtain ⟨x, rfl⟩ := p.hom.surjective_rangeRestrict y
      rw [hrc, ← LinearMap.rTensor_comp_apply]
      rw [← LinearMap.restrictScalars_comp, hir]
      exact p.map_coact x
    · -- Both sides are elements of the range; compare their values in `X`.
      exact (congrArg p.hom hx.symm).trans ((hpp x).trans hx)

end TauCeti.RelativeHopfModuleCat
