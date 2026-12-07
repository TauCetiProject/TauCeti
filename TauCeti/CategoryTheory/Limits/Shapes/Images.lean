/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Skeletal

/-!
# Equality of image factorizations in categories with rigid automorphisms

Strong epi-mono factorizations are unique up to isomorphism. In a skeletal category the
intermediate objects are equal; if automorphisms are identities, the factors are equal too.
These lemmas turn Mathlib's `Limits.image.isoStrongEpiMono` into equalities, as needed for
normal forms in categories of finite ordinals and their categorical presentations.

The proofs follow Mathlib's `SimplexCategory.image_eq`, `SimplexCategory.image_ι_eq`,
and `SimplexCategory.factorThruImage_eq`, with their category-specific rigidity assumptions
made explicit.
-/

public section

namespace TauCeti

open CategoryTheory Limits

variable {C : Type*} [Category* C] [HasStrongEpiMonoFactorisations C]

/-- In a skeletal category, a strong epi-mono factorization has intermediate object `image f`. -/
theorem image_eq_of_skeletal (hC : Skeletal C) {X Y Z : C} {f : X ⟶ Z}
    {e : X ⟶ Y} [StrongEpi e] {m : Y ⟶ Z} [Mono m] (fac : e ≫ m = f) : image f = Y :=
  hC ⟨(image.isoStrongEpiMono e m fac).symm⟩

/-- If automorphisms are identities, the monic factor through `image f` is `image.ι f`. -/
theorem image_ι_eq_of_isIso_eq_id
    (hid : ∀ {X : C} (g : X ⟶ X), IsIso g → g = 𝟙 X)
    {X Z : C} {f : X ⟶ Z} {e : X ⟶ image f} [StrongEpi e]
    {m : image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : image.ι f = m := by
  rw [← image.isoStrongEpiMono_hom_comp_ι e m fac,
    hid (image.isoStrongEpiMono e m fac).hom inferInstance, Category.id_comp]

/-- If automorphisms are identities, the strong epic factor through `image f` is
`factorThruImage f`. -/
theorem factorThruImage_eq_of_isIso_eq_id
    (hid : ∀ {X : C} (g : X ⟶ X), IsIso g → g = 𝟙 X)
    {X Z : C} {f : X ⟶ Z} {e : X ⟶ image f} [StrongEpi e]
    {m : image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : factorThruImage f = e := by
  rw [← cancel_mono m, fac, ← image_ι_eq_of_isIso_eq_id hid fac, image.fac]

end TauCeti
