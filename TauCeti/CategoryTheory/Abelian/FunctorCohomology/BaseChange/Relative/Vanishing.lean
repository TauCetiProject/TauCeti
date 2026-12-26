/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Vanishing of relative cohomology after a coefficient push

Let `T` be an endofunctor of `C` with a unit `𝟭 C ⟶ T`. When the source `A` of `y : A ⟶ D` is
initial and every value of `T` receives a map from `D`, every point of `A` becomes, after `T`, a
point of `D`, so the unit vanishes on `CategoryTheory.relativeFreeOfHom y`. A coefficient map that
factors through this unit therefore kills relative cohomology. Almost descent applies this with
`T` the tensor product with a faithfully flat perfect algebra.

* `CategoryTheory.whiskerRight_relativeFreeOfHom_eq_zero`: the unit vanishes on the relative free
  functor.

The vanishing of the coefficient push is
`CategoryTheory.Functor.postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero`.

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v

open CategoryTheory Functor Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
  {A D : C} {T : C ⥤ C} (y : A ⟶ D) (η : 𝟭 C ⟶ T)

/-- If `A` is initial and every value of `T` receives a map from `D`, then the unit of `T`
vanishes on the relative free abelian functor of `y : A ⟶ D`. -/
theorem whiskerRight_relativeFreeOfHom_eq_zero (hA : IsInitial A)
    (hD : ∀ E : C, Nonempty (D ⟶ T.obj E)) :
    Functor.whiskerRight η (relativeFreeOfHom y) = 0 := by
  let U := Subfunctor.range (coyoneda.map y.op)
  ext E : 2
  have h : Subsingleton ((relativeFreeOfHom y).obj (T.obj E)) :=
    U.subsingleton_cokernel_free_obj fun f ↦ by
      obtain ⟨g⟩ := hD E
      exact ⟨g, hA.hom_ext _ f⟩
  apply ConcreteCategory.hom_ext
  intro x
  exact @Subsingleton.elim _ h _ _

end CategoryTheory
