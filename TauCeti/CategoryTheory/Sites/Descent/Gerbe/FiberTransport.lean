/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.Transport

/-!
# Transporting a gerbe along equivalences of its fibres

Let `F` be a pseudofunctor on `LocallyDiscrete Cᵒᵖ` and `e U : F.obj U ≌ P U` equivalences of its
fibres with other categories, possibly in other universes. If `F` is a gerbe for a Grothendieck
topology, then so is the transported pseudofunctor `F.transport e`
(`CategoryTheory.Pseudofunctor.isGerbe_transport`).
-/

public section

universe v'' v' u'' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {P : Cᵒᵖ → Type u''} [∀ U, Category.{v''} (P U)] (e : ∀ U, F.obj (.mk U) ≌ P U)
  {J : GrothendieckTopology C}

/-- **Transport preserves gerbes**: if `F` is a gerbe for `J`, then so is the pseudofunctor obtained
from `F` by transport along equivalences `e` of its fibres. -/
theorem isGerbe_transport [F.IsGerbe J] : (F.transport e).IsGerbe J where
  toIsStack := (isStack_transport_iff F e).2 inferInstance
  isGroupoid U :=
    have := IsGerbe.isGroupoid (F := F) (J := J) U
    have : IsGroupoid (P (op U)) := isGroupoid_of_reflects_iso (e (op U)).inverse
    -- The fibre of `F.transport e` over `U` is `P (op U)`, by definition.
    this
  exists_covering_nonempty U := by
    obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_nonempty (F := F) (J := J) U
    exact ⟨R, hR, fun V f hf ↦ (h f hf).map (e (op V)).functor.obj⟩
  exists_covering_iso {U} x y := by
    obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_iso (F := F) (J := J)
      ((e (op U)).inverse.obj x) ((e (op U)).inverse.obj y)
    -- The pullback functors of `F.transport e` are those of `F` conjugated by `e`.
    exact ⟨R, hR, fun V f hf ↦ (h f hf).map (e (op V)).functor.mapIso⟩

end CategoryTheory.Pseudofunctor
