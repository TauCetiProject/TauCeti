/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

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
    have hc : TensorProduct.map q .id ∘ₗ coact (R := R) (C := C) = coact ∘ₗ q := p.hom.map_coact
    let i := (LinearMap.range q).subtype
    let r := q.rangeRestrict
    have hir : i ∘ₗ r = q := LinearMap.subtype_comp_rangeRestrict _
    have hqi : q ∘ₗ i = i := LinearMap.ext fun ⟨_, x, hx⟩ ↦
      (congrArg q hx.symm).trans ((hq x).trans hx)
    have hrq : r ∘ₗ q = r := LinearMap.ext fun x ↦ Subtype.ext (hq x)
    have hri : r ∘ₗ i = .id := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hqi x)
    have hr : TensorProduct.map r .id ∘ₗ coact (R := R) (C := C) =
        (TensorProduct.map r .id ∘ₗ coact ∘ₗ i) ∘ₗ r := by
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hir, ← hc, ← LinearMap.comp_assoc,
        ← TensorProduct.map_comp, LinearMap.id_comp, hrq]
    let := Comodule.ofSurjective r q.surjective_rangeRestrict _ hr
    let ι : Comodule.Hom R C (LinearMap.range q) V :=
      { toLinearMap := i
        map_coact := by
          rw [Comodule.ofSurjective_coact, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, hir,
            LinearMap.id_comp, ← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hqi] }
    let ρ : Comodule.Hom R C V (LinearMap.range q) := { toLinearMap := r, map_coact := hr }
    exact ⟨of (LinearMap.range q), ofHom ι, ofHom ρ, hom_ext_toLinearMap hri,
      hom_ext_toLinearMap hir⟩

end TauCeti.FGComoduleCat
