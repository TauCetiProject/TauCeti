/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# The radical under full functors and equivalences

A full additive functor `F` carries radical morphisms to radical morphisms. If `F` also
reflects isomorphisms, the radical of the source is the pullback of the radical of the target.
Indeed, every morphism `F.obj Y ⟶ F.obj X` is `F.map g`, and in this case
`𝟙 - F.map f ≫ F.map g` is invertible exactly when `𝟙 - f ≫ g` is.

For an equivalence of categories the same holds for every power of the radical ideal, since the
pullback along an equivalence commutes with products of arbitrary ideals
(`TauCeti.MorphismIdeal.comap_mul_of_equivalence`).

## Main results

* `CategoryTheory.Functor.map_mem_jacobsonRadical` shows that full additive functors preserve
  radical morphisms.
* `CategoryTheory.Functor.jacobsonRadicalIdeal_le_kerIdeal` shows that such a functor kills the
  radical if the target has zero radical.
* `CategoryTheory.Functor.jacobsonRadicalIdeal_comap` identifies the source radical with the
  pullback of the target radical when the functor also reflects isomorphisms.
* `CategoryTheory.Equivalence.jacobsonRadicalIdeal_pow_comap`: an equivalence carries each power
  of the radical ideal to the corresponding power, by
  `TauCeti.MorphismIdeal.comap_mul_of_equivalence` for products of arbitrary ideals.
-/

public section

namespace CategoryTheory

open TauCeti

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- A full additive functor carries radical morphisms to radical morphisms. -/
theorem Functor.map_mem_jacobsonRadical (F : C ⥤ D) [F.Additive] [F.Full] {X Y : C}
    {f : X ⟶ Y} (hf : f ∈ jacobsonRadical X Y) :
    F.map f ∈ jacobsonRadical (F.obj X) (F.obj Y) := by
  refine mem_jacobsonRadical_iff_isIso_id_sub_comp_right.2 fun g ↦ ?_
  obtain ⟨g, rfl⟩ := F.map_surjective g
  have := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 hf g
  simpa only [F.map_sub, F.map_id, F.map_comp] using F.map_isIso (𝟙 X - f ≫ g)

/-- A full additive functor into a category with zero radical sends radical morphisms to zero. -/
theorem Functor.jacobsonRadicalIdeal_le_kerIdeal (F : C ⥤ D) [F.Additive] [F.Full]
    (h : jacobsonRadicalIdeal D = ⊥) : jacobsonRadicalIdeal C ≤ F.kerIdeal := by
  refine MorphismIdeal.le_def.2 fun X Y f hf ↦ F.mem_kerIdeal_hom.2 ?_
  rw [jacobsonRadicalIdeal_hom] at hf
  have hm := F.map_mem_jacobsonRadical hf
  rwa [← jacobsonRadicalIdeal_hom, h, MorphismIdeal.mem_bot] at hm

/-- A fully faithful additive functor into a category with zero radical has source with zero
radical. -/
theorem Functor.jacobsonRadicalIdeal_eq_bot (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (h : jacobsonRadicalIdeal D = ⊥) : jacobsonRadicalIdeal C = ⊥ := by
  refine le_antisymm (MorphismIdeal.le_def.2 fun X Y f hf ↦ ?_) bot_le
  have hm := MorphismIdeal.le_def.1 (F.jacobsonRadicalIdeal_le_kerIdeal h) f hf
  simpa only [F.mem_kerIdeal_hom, F.map_eq_zero_iff, MorphismIdeal.mem_bot] using hm

/-- A full additive functor that reflects isomorphisms preserves and reflects radical morphisms. -/
@[simp]
theorem Functor.map_mem_jacobsonRadical_iff (F : C ⥤ D) [F.Additive] [F.Full]
    [F.ReflectsIsomorphisms] {X Y : C} (f : X ⟶ Y) :
    F.map f ∈ jacobsonRadical (F.obj X) (F.obj Y) ↔ f ∈ jacobsonRadical X Y := by
  refine ⟨fun h ↦ mem_jacobsonRadical_iff_isIso_id_sub_comp_right.2 fun g ↦ ?_,
    F.map_mem_jacobsonRadical⟩
  have := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 h (F.map g)
  rw [← F.map_comp, ← F.map_id, ← F.map_sub] at this
  exact isIso_of_reflects_iso _ F

/-- The radical ideal is the pullback of the target radical along a full additive functor
that reflects isomorphisms. -/
@[simp]
theorem Functor.jacobsonRadicalIdeal_comap (F : C ⥤ D) [F.Additive] [F.Full]
    [F.ReflectsIsomorphisms] :
    (jacobsonRadicalIdeal D).comap F = jacobsonRadicalIdeal C := by
  ext X Y f
  rw [MorphismIdeal.mem_comap_hom, jacobsonRadicalIdeal_hom, jacobsonRadicalIdeal_hom,
    F.map_mem_jacobsonRadical_iff]

/-- **An equivalence carries each power of the radical ideal to the corresponding power.** -/
@[simp]
theorem Equivalence.jacobsonRadicalIdeal_pow_comap (e : C ≌ D) [e.functor.Additive] (n : ℕ) :
    (jacobsonRadicalIdeal D ^ n).comap e.functor = jacobsonRadicalIdeal C ^ n := by
  induction n with
  | zero =>
    ext X Y f
    simp [MorphismIdeal.one_eq_top, MorphismIdeal.mem_comap_hom]
  | succ n ih =>
    rw [pow_succ, pow_succ, MorphismIdeal.comap_mul_of_equivalence, ih,
      e.functor.jacobsonRadicalIdeal_comap]

end CategoryTheory
