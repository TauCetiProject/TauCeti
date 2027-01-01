/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
import TauCeti.Algebra.Coalgebra.Comodule.OfRetract

/-!
# Idempotents split in finitely generated comodules

The image of an idempotent endomorphism of a finitely generated comodule is again a finitely
generated comodule, so the category of finitely generated comodules is idempotent complete. No
flatness of the coalgebra is needed, because the image of an idempotent is a direct summand.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

open Comodule (coact)

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The category of finitely generated comodules is idempotent complete. -/
instance : IsIdempotentComplete (FGComoduleCat.{u, v, w} R C) where
  idempotents_split V p hp := by
    let q : V →ₗ[R] V := p.hom.toLinearMap
    have hq (v : V) : q (q v) = q v := ConcreteCategory.congr_hom hp v
    let i := (LinearMap.range q).subtype
    let r := q.rangeRestrict
    have hri : r ∘ₗ i = .id := LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext <|
      (congrArg q hx.symm).trans ((hq x).trans hx)
    have hir : i ∘ₗ r = q := LinearMap.subtype_comp_rangeRestrict _
    have h : TensorProduct.map (i ∘ₗ r) .id ∘ₗ coact (R := R) (C := C) = coact ∘ₗ i ∘ₗ r := by
      rw [hir]
      exact p.hom.map_coact
    let := Comodule.ofRetract i r hri h
    exact ⟨of (LinearMap.range q), ofHom (Comodule.ofRetractι i r hri h),
      ofHom (Comodule.ofRetractProj i r hri h),
      -- The underlying linear maps of these composites are the composites of `i` and `r`.
      hom_ext_toLinearMap <| (congrArg₂ (· ∘ₗ ·) (Comodule.ofRetractProj_toLinearMap i r hri h)
        (Comodule.ofRetractι_toLinearMap i r hri h)).trans hri,
      hom_ext_toLinearMap <| (congrArg₂ (· ∘ₗ ·) (Comodule.ofRetractι_toLinearMap i r hri h)
        (Comodule.ofRetractProj_toLinearMap i r hri h)).trans hir⟩

end TauCeti.FGComoduleCat
