/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Reflective subcategories with a monoidal reflector

Let `L ⊣ R` be a monoidal adjunction with `L : C ⥤ D` strong monoidal and `R : D ⥤ C` fully
faithful, for example the inclusion of a reflective subcategory to which the monoidal structure of
`C` localizes. Then `R` is lax monoidal, but usually not strong monoidal. Its unit and tensor
comparisons become isomorphisms after applying `L` (`CategoryTheory.Adjunction.isIso_map_ε`,
`CategoryTheory.Adjunction.isIso_map_μ`).

Let `H : C ⥤ E` be a strong monoidal functor that inverts the unit `X ⟶ R (L X)`, such as the
reflector to a smaller reflective subcategory. Then `R ⋙ H` is strong monoidal
(`CategoryTheory.Adjunction.rightAdjointCompMonoidal`). If `H` is braided and `R` is lax braided,
then `R ⋙ H` is braided (`CategoryTheory.Adjunction.rightAdjointCompBraided`).
-/

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor LaxMonoidal

namespace CategoryTheory.Adjunction

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

section Monoidal

variable [R.Full] [R.Faithful] [MonoidalCategory C] [MonoidalCategory D] [L.Monoidal]
  [R.LaxMonoidal] [adj.IsMonoidal]

include adj

/-- If a strong monoidal functor `L` is left adjoint to a fully faithful functor `R`, then `L`
inverts the unit comparison `𝟙_ C ⟶ R (𝟙_ D)`. -/
theorem isIso_map_ε : IsIso (L.map (ε R)) :=
  .of_isIso_fac_right adj.map_ε_comp_counit_app_unit

/-- If a strong monoidal functor `L` is left adjoint to a fully faithful functor `R`, then `L`
inverts the tensor comparisons `R M ⊗ R N ⟶ R (M ⊗ N)`. -/
theorem isIso_map_μ (M N : D) : IsIso (L.map (μ R M N)) :=
  .of_isIso_fac_right (adj.map_μ_comp_counit_app_tensor M N)

end Monoidal

section Composite

variable [R.Full] [R.Faithful] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [L.Monoidal]

/-- Let `L ⊣ R` be a monoidal adjunction with `L` strong monoidal and `R` fully faithful and lax
monoidal. If a strong monoidal functor `H` inverts the unit `X ⟶ R (L X)`, then `R ⋙ H` is strong
monoidal. Its comparison maps are those of the composite of lax monoidal functors
(`CategoryTheory.Adjunction.rightAdjointCompMonoidal_toLaxMonoidal`). -/
@[expose, instance_reducible]
noncomputable def rightAdjointCompMonoidal [R.LaxMonoidal] [adj.IsMonoidal] (H : C ⥤ E)
    [H.Monoidal] [∀ X, IsIso (H.map (adj.unit.app X))] : (R ⋙ H).Monoidal :=
  -- By naturality of the unit, `H` inverts every morphism that `L` inverts.
  have hH {X Y : C} (f : X ⟶ Y) (_ : IsIso (L.map f)) : IsIso (H.map f) := by
    have h : H.map f ≫ H.map (adj.unit.app Y) =
        H.map (adj.unit.app X) ≫ H.map (R.map (L.map f)) := by
      rw [← H.map_comp, ← H.map_comp]
      exact congr(H.map $(adj.unit.naturality f))
    exact .of_isIso_fac_right h
  have : IsIso (ε (R ⋙ H)) := by
    have := hH (ε R) adj.isIso_map_ε
    rw [comp_ε]
    infer_instance
  have (M N : D) : IsIso (μ (R ⋙ H) M N) := by
    have := hH (μ R M N) (adj.isIso_map_μ M N)
    rw [comp_μ]
    infer_instance
  Monoidal.ofLaxMonoidal (R ⋙ H)

/-- The lax monoidal structure underlying `rightAdjointCompMonoidal` is that of the composite of the
lax monoidal functors `R` and `H`. -/
theorem rightAdjointCompMonoidal_toLaxMonoidal [R.LaxMonoidal] [adj.IsMonoidal] (H : C ⥤ E)
    [H.Monoidal] [∀ X, IsIso (H.map (adj.unit.app X))] :
    (adj.rightAdjointCompMonoidal H).toLaxMonoidal = LaxMonoidal.comp R H :=
  (rfl)

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [R.LaxBraided]
  [adj.IsMonoidal] (H : C ⥤ E) [H.Braided] [∀ X, IsIso (H.map (adj.unit.app X))]

/-- If moreover `R` is lax braided and `H` is braided, then `R ⋙ H` is braided, with the strong
monoidal structure `rightAdjointCompMonoidal`. -/
@[expose, instance_reducible]
noncomputable def rightAdjointCompBraided : (R ⋙ H).Braided where
  toMonoidal := adj.rightAdjointCompMonoidal H
  braided := LaxBraided.braided

/-- The strong monoidal structure underlying `rightAdjointCompBraided` is
`rightAdjointCompMonoidal`. -/
@[simp]
theorem rightAdjointCompBraided_toMonoidal :
    (adj.rightAdjointCompBraided H).toMonoidal = adj.rightAdjointCompMonoidal H :=
  (rfl)

end Composite

end CategoryTheory.Adjunction
