/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalar torsion in a localized linear category

For a scalar `r`, invert the maps `r ^ n • 𝟙 X` using the native localization functor.
The image of an object is zero exactly when some power of `r` kills its identity.
For integral lattices, take `r` to be the prime inverted in the coefficient ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {R : Type*} [CommSemiring R] (C : Type*) [Category* C] [Preadditive C] [Linear R C]
variable (r : R)

/-- The scalar powers on individual objects, including the identity. -/
inductive ScalarPower : ∀ {X Y : C}, (X ⟶ Y) → Prop
  | mk (X : C) (n : ℕ) : ScalarPower (r ^ n • 𝟙 X)

/-- The denominators for localization away from `r`. -/
def scalarPowers : MorphismProperty C := fun _ _ f ↦ ScalarPower C r f

/-- Centrality of scalar multiplication supplies the commutative squares for fractions. -/
instance : (scalarPowers C r).HasLeftCalculusOfFractions where
  id_mem X := by
    simpa [scalarPowers] using (ScalarPower.mk (C := C) (r := r) X 0 : ScalarPower C r _)
  comp_mem {X Y Z} f g hf hg := by
    cases hf with
    | mk n =>
      cases hg with
      | mk m =>
        rw [Linear.smul_comp, Category.id_comp, smul_smul, ← pow_add]
        exact ScalarPower.mk _ (n + m)
  exists_leftFraction {X Y} φ := by
    obtain ⟨s, hs, f⟩ := φ
    cases hs with
    | mk n =>
      refine ⟨⟨f, _, ScalarPower.mk Y n⟩, ?_⟩
      simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  ext X' X Y f g s hs he := by
    cases hs with
    | mk n =>
      refine ⟨Y, _, ScalarPower.mk Y n, ?_⟩
      simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] using he

variable {C}

/-- Two arrows agree after scalar localization exactly when a common power equalizes them. -/
theorem scalarPowers_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (scalarPowers C r).Q.map f = (scalarPowers C r).Q.map g ↔
      ∃ n : ℕ, r ^ n • f = r ^ n • g := by
  rw [MorphismProperty.map_eq_iff_postcomp _ (scalarPowers C r)]
  constructor
  · rintro ⟨Z, s, hs, he⟩
    cases hs with
    | mk n => exact ⟨n, by simpa only [Linear.comp_smul, Category.comp_id] using he⟩
  · rintro ⟨n, he⟩
    exact ⟨Y, _, ScalarPower.mk Y n, by
      simpa only [Linear.comp_smul, Category.comp_id] using he⟩

/-- Scalar localization kills exactly the objects whose identity is scalar torsion. -/
theorem isZero_scalarPowers_obj_iff (X : C) :
    IsZero ((scalarPowers C r).Q.obj X) ↔ ∃ n : ℕ, r ^ n • 𝟙 X = 0 := by
  rw [IsZero.iff_id_eq_zero, ← (scalarPowers C r).Q.map_id, ← (scalarPowers C r).Q.map_zero]
  simpa only [smul_zero] using scalarPowers_map_eq_iff r (𝟙 X) 0

end TauCeti
