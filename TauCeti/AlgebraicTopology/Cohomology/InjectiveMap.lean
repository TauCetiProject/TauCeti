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
`R` and values in `M`, in every degree: the maps sent to injective linear maps by
`TauCeti.singularCohomologyFunctor R k M n` for every `n`. -/
def singularCohomologyInjective : MorphismProperty TopCat.{w} :=
  ⨅ n, ((MorphismProperty.injective (ModuleCat.{v} k)).inverseImage
    (singularCohomologyFunctor R k M n)).unop

variable {R k M} in
/-- A map lies in `TauCeti.TopCat.singularCohomologyInjective R k M` when it is injective on
singular cohomology in every degree. -/
@[simp]
theorem singularCohomologyInjective_iff {X Y : TopCat.{w}} (f : X ⟶ Y) :
    singularCohomologyInjective R k M f ↔
      ∀ n, Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  MorphismProperty.iInf_iff _ f

instance : (singularCohomologyInjective.{w} R k M).IsMultiplicative :=
  inferInstanceAs (⨅ n, ((MorphismProperty.injective (ModuleCat.{v} k)).inverseImage
    (singularCohomologyFunctor R k M n)).unop).IsMultiplicative

end TauCeti.TopCat
