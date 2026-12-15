/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Monoidal
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Instances

/-!
# Internal-monoid obstructions to companion and conjoint preservation

An internal monoid `A : Mon C` whose underlying object is not isomorphic to `𝟙_ C` yields a
non-normal lax double functor `A.toLaxDoubleFunctor` between monoidal double categories that fails
to preserve the unit companion and unit conjoint
(`CategoryTheory.Mon.not_exists_companion_mapLoose_looseId`,
`CategoryTheory.Mon.not_exists_conjoint_mapLoose_looseId`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §2 and §6.
-/

public section

namespace CategoryTheory.Mon

open TauCeti PseudoDoubleCategoryStruct MonoidalCategory
open scoped PseudoDoubleCategoryStruct

universe u₁ u₂ v₁ w₁ w₂

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]

/-- If `A.X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{u₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapLoose
        (looseId (MonoidalDouble.star.{u₁} (Discrete PUnit.{w₂ + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Companion.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

/-- If `A.X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{u₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapLoose
        (looseId (MonoidalDouble.star.{u₁} (Discrete PUnit.{w₂ + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Conjoint.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

end CategoryTheory.Mon
