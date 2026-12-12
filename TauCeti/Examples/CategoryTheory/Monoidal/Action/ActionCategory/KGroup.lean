/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.KGroup

/-!
# Checks for Quillen's category `S⁻¹S` and the K-theory space `K(S) = B(S⁻¹S)`

* On objects, the coordinate swap carries the inclusion `s ↦ (s, 𝟙_ S)` to the inclusion
  `s ↦ (𝟙_ S, s)` of `S` as the second factor.
* For the trivial monoidal groupoid, with one object and one morphism, `S⁻¹S` again has one object
  and one morphism, so `K(S)` is contractible.
* The construction needs a groupoid as input: the category of finitely generated projective
  modules over a ring, with all linear maps, has the zero module as an initial object, so its
  classifying space is contractible.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.CategoryTheory TauCeti.MonoidalActionCategory

namespace TauCeti.Examples.MonoidalActionCategoryKGroup

/-- The swap of `(s, 𝟙_ S)` is `(𝟙_ S, s)`: on objects, the coordinate swap carries the inclusion
`s ↦ (s, 𝟙_ S)` to the inclusion `toLoc S (𝟙_ S)` of `S` as the second factor. -/
example {S : Type*} [Category* S] [MonoidalCategory S] (s : S) :
    (locSwap S).obj ((locInclusion S).obj s) = (toLoc S (𝟙_ S)).obj s :=
  rfl

/-- For the trivial monoidal groupoid, with one object and one morphism, the K-theory space is
contractible. -/
example : ContractibleSpace (kTheorySpace (Discrete PUnit.{1})) := by
  have : Subsingleton (Loc (Discrete PUnit.{1}) (Discrete PUnit.{1})) :=
    ⟨fun _ _ ↦ MonoidalActionCategory.ext (Prod.ext (Discrete.ext rfl) (Discrete.ext rfl))⟩
  have : Nonempty (Loc (Discrete PUnit.{1}) (Discrete PUnit.{1})) := ⟨⟨(⟨⟨⟩⟩, ⟨⟨⟩⟩)⟩⟩
  have : Quiver.IsThin (Loc (Discrete PUnit.{1}) (Discrete PUnit.{1})) := fun _ _ ↦
    ⟨fun f g ↦ by
      induction f using hom_induction with | homMk s φ => ?_
      induction g using hom_induction with | homMk t ψ => ?_
      exact (homMk_eq_homMk_iff _ _).2 ⟨Discrete.eqToIso rfl, rfl⟩⟩
  infer_instance

/-- The category of finitely generated projective modules over a ring, with all linear maps, has
contractible classifying space: the zero module is an initial object. Only the groupoid of its
isomorphisms is an input for `K(S) = B(S⁻¹S)`. -/
example (R : Type) [Ring R] :
    ContractibleSpace (classifyingSpace (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{0} R ↦ Module.Projective R M ∧ Module.Finite R M)) :=
  (IsInitial.isInitialOfObj (ObjectProperty.ι _)
    ⟨ModuleCat.of R (Fin 0 → R), inferInstance, inferInstance⟩
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (Fin 0 → R))).isInitial
    ).contractibleSpace_classifyingSpace

end TauCeti.Examples.MonoidalActionCategoryKGroup
