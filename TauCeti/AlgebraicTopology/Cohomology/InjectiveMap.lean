/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Maps injective on singular cohomology

The continuous maps `f : X ⟶ Y` for which `f^* : Hⁿ(Y; R, M) → Hⁿ(X; R, M)` is injective in every
degree `n` form a class of morphisms of `TopCat` (`TauCeti.TopCat.singularCohomologyInjective`). It
contains the identities and is closed under composition, by the functoriality of singular
cohomology. The splitting principle produces maps in such a class: an identity between classes that
are natural in a vector bundle can be checked after pulling back along a map that is injective on
cohomology.

## Main definitions

* `TauCeti.TopCat.singularCohomologyInjective R k M`: the maps injective on singular cohomology with
  chain coefficients `R` and values in `M`, in every degree.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.TopCat

variable {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The continuous maps that induce injective maps on singular cohomology with chain coefficients
`R` and values in `M`, in every degree. -/
def singularCohomologyInjective : MorphismProperty TopCat.{w} := fun _ _ f ↦
  ∀ n, Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n)

variable {R k M} in
/-- A map lies in `TauCeti.TopCat.singularCohomologyInjective R k M` when it is injective on
singular cohomology in every degree. -/
@[simp]
theorem singularCohomologyInjective_iff {X Y : TopCat.{w}} (f : X ⟶ Y) :
    singularCohomologyInjective R k M f ↔
      ∀ n, Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  Iff.rfl

instance : (singularCohomologyInjective.{w} R k M).IsMultiplicative where
  id_mem X n := by
    rw [TopCat.singularCohomologyMap_id]
    exact Function.injective_id
  comp_mem f g hf hg n := by
    rw [TopCat.singularCohomologyMap_comp]
    simpa using (hf n).comp (hg n)

end TauCeti.TopCat
