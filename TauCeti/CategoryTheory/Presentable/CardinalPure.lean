/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.CardinalPure

/-!
# Pure morphisms and equivalences of categories

For a regular cardinal `κ`, a `κ`-pure morphism (Mathlib's `CategoryTheory.IsCardinalPure`) is
defined by a lifting property against commutative squares whose corners are `κ`-presentable.
An equivalence of categories preserves and reflects `κ`-presentable objects
(`CategoryTheory.isCardinalPresentable_iff_of_isEquivalence`), and therefore preserves and
reflects `κ`-pure morphisms (`CategoryTheory.isCardinalPure_map_iff_of_isEquivalence`). This
transports purity statements between equivalent categories, such as left modules over a ring and
additive functors on the corresponding one-object category.
-/

public section

universe w

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- The functor of an equivalence of categories maps `κ`-pure morphisms to `κ`-pure morphisms. -/
private theorem IsCardinalPure.map_equivalence_functor (e : C ≌ D) {X Y : C} (f : X ⟶ Y)
    [IsCardinalPure κ f] : IsCardinalPure κ (e.functor.map f) where
  exists_of_commSq {X' Y' t l r _ _} sq := by
    -- Transport the square along `e.inverse`, using the unit to return to `X` and `Y`.
    obtain ⟨ρ, hρ⟩ := IsCardinalPure.exists_of_commSq κ (f := f) (t := e.inverse.map t)
      (l := e.inverse.map l ≫ e.unitInv.app X) (r := e.inverse.map r ≫ e.unitInv.app Y)
      ⟨by simp [← e.inverse.map_comp_assoc, sq.w]⟩
    refine ⟨e.counitInv.app Y' ≫ e.functor.map ρ, ?_⟩
    -- Apply `e.functor` to `hρ` and move the counit across `t` and `l` by naturality.
    have h := congr(e.counitInv.app X' ≫ e.functor.map $hρ)
    simp only [Functor.map_comp] at h
    have ht : t ≫ e.counitInv.app Y' = e.counitInv.app X' ≫ e.functor.map (e.inverse.map t) :=
      e.counitInv.naturality t
    have hl : l ≫ e.counitInv.app _ = e.counitInv.app X' ≫ e.functor.map (e.inverse.map l) :=
      e.counitInv.naturality l
    rw [reassoc_of% ht, h, ← reassoc_of% hl]
    simp

/-- An equivalence of categories preserves and reflects `κ`-pure morphisms. -/
theorem isCardinalPure_map_iff_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] {X Y : C}
    (f : X ⟶ Y) : IsCardinalPure κ (F.map f) ↔ IsCardinalPure κ f := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsCardinalPure.map_equivalence_functor κ F.asEquivalence f⟩
  have := IsCardinalPure.map_equivalence_functor κ F.asEquivalence.symm (F.map f)
  exact ((isCardinalPure C κ).arrow_mk_iso_iff
    (Arrow.isoMk (F.asEquivalence.unitIso.app X) (F.asEquivalence.unitIso.app Y)
      (F.asEquivalence.unitIso.hom.naturality f).symm)).mpr this

end CategoryTheory
