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

For a scalar `r`, invert the maps `r ^ n • 𝟙 X` using any localization functor.
The image of an object is zero exactly when some power of `r` kills its identity.
For integral lattices, take `r` to be the prime inverted in the coefficient ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {R : Type*} [Semiring R] (C : Type*) [Category* C] [Preadditive C] [Linear R C]
variable (r : R)

/-- The denominators for localization away from `r`. -/
def scalarPowers : MorphismProperty C :=
  MorphismProperty.ofHoms (X := Prod.fst) (Y := Prod.fst) (fun p : C × ℕ ↦ r ^ p.2 • 𝟙 p.1)

/-- Recognize a denominator by its arrow, even when the endpoints are distinct variables. -/
theorem scalarPowers_iff {X Y : C} (f : X ⟶ Y) :
    scalarPowers C r f ↔ ∃ n : ℕ, Arrow.mk f = Arrow.mk (r ^ n • 𝟙 X) := by
  rw [scalarPowers, MorphismProperty.ofHoms_iff]
  constructor
  · rintro ⟨⟨Z, n⟩, h⟩
    have e : X = Z := congrArg (fun a : Arrow C ↦ a.left) h
    subst Z
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨(X, n), h⟩

/-- Each scalar power is a denominator. -/
@[simp]
theorem scalarPowers_smul_id (X : C) (n : ℕ) : scalarPowers C r (r ^ n • 𝟙 X) :=
  MorphismProperty.ofHoms.mk (X, n)

/-- A functor inverts the denominators precisely when it inverts each scalar power. -/
theorem scalarPowers_isInvertedBy_iff {E : Type*} [Category* E] (F : C ⥤ E) :
    (scalarPowers C r).IsInvertedBy F ↔ ∀ (X : C) (n : ℕ), IsIso (F.map (r ^ n • 𝟙 X)) := by
  constructor
  · exact fun h X n ↦ h _ (scalarPowers_smul_id C r X n)
  · intro h X Y f hf
    obtain ⟨⟨Z, n⟩⟩ := hf
    exact h Z n

/-- The scalar-power denominators admit a left calculus of fractions. -/
instance : (scalarPowers C r).HasLeftCalculusOfFractions where
  id_mem X := by simpa using scalarPowers_smul_id C r X 0
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨⟨X, n⟩⟩ := hf
    obtain ⟨⟨_, m⟩⟩ := hg
    rw [Linear.smul_comp, Category.id_comp, smul_smul, ← pow_add]
    exact scalarPowers_smul_id C r _ (n + m)
  exists_leftFraction {X Y} φ := by
    obtain ⟨s, ⟨⟨_, n⟩⟩, f⟩ := φ
    refine ⟨⟨f, r ^ n • 𝟙 _, scalarPowers_smul_id C r _ n⟩, ?_⟩
    simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  ext X' X Y f g s hs he := by
    obtain ⟨⟨_, n⟩⟩ := hs
    refine ⟨_, r ^ n • 𝟙 _, scalarPowers_smul_id C r _ n, ?_⟩
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] using he

variable {C} {D : Type*} [Category* D] (L : C ⥤ D) [L.IsLocalization (scalarPowers C r)]

/-- Two arrows agree after scalar localization exactly when a common power equalizes them. -/
theorem scalarPowers_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    L.map f = L.map g ↔
      ∃ n : ℕ, r ^ n • f = r ^ n • g := by
  rw [MorphismProperty.map_eq_iff_postcomp _ (scalarPowers C r)]
  constructor
  · rintro ⟨Z, s, hs, he⟩
    obtain ⟨⟨_, n⟩⟩ := hs
    exact ⟨n, by simpa only [Linear.comp_smul, Category.comp_id] using he⟩
  · rintro ⟨n, he⟩
    exact ⟨Y, _, scalarPowers_smul_id C r Y n, by
      simpa only [Linear.comp_smul, Category.comp_id] using he⟩

/-- Scalar localization kills exactly the objects whose identity is scalar torsion. -/
theorem isZero_scalarPowers_obj_iff (X : C) :
    IsZero (L.obj X) ↔ ∃ n : ℕ, r ^ n • 𝟙 X = 0 := by
  let := Localization.preadditive L (scalarPowers C r)
  have := Localization.functor_additive L (scalarPowers C r)
  rw [IsZero.iff_id_eq_zero, ← L.map_id, ← L.map_zero]
  simpa only [smul_zero] using scalarPowers_map_eq_iff r L (𝟙 X) 0

end TauCeti
