/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-!
# Cohomology of a coproduct of sheaves of modules

For a scheme over a commutative ring and a family of sheaves of modules with a coproduct,
`Scheme.Modules.cohomologyDirectSum` maps the direct sum of the cohomology modules to the
cohomology of the coproduct. Its restriction to each summand is
`Scheme.Modules.cohomologyDirectSum_lof`. The projections recover the components, so
`Scheme.Modules.cohomologyDirectSum_injective` holds in every degree.

## References

* The Stacks Project, Lemma 30.19.3, Tag 0897, for the use of this comparison in graded
  cohomology.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
variable {ι : Type*} [DecidableEq ι] (F : ι → X.Modules) [HasCoproduct F] (n : ℕ)

/-- The comparison induced by the coproduct inclusions. -/
def cohomologyDirectSum :
    (⨁ i, Cohomology (F i) n) →ₗ[R] Cohomology (∐ F) n :=
  DirectSum.toModule R ι _ fun i => cohomologyMapBaseLinear R X (Sigma.ι F i) n

@[simp]
lemma cohomologyDirectSum_lof (i : ι) (x : Cohomology (F i) n) :
    cohomologyDirectSum R X F n (DirectSum.lof R ι _ i x) =
      cohomologyMapBaseLinear R X (Sigma.ι F i) n x :=
  by rw [cohomologyDirectSum, DirectSum.toModule_lof]

/-- Applying cohomology to a coproduct projection recovers the corresponding component. -/
@[simp]
lemma cohomologyDirectSum_component (i : ι) (z : ⨁ j, Cohomology (F j) n) :
    ConcreteCategory.hom ((cohomologyFunctor X n).map (Sigma.π F i))
      (cohomologyDirectSum R X F n z) =
      DirectSum.component R ι _ i z := by
  rw [← cohomologyMapBaseLinear_apply R X (Sigma.π F i) n]
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    rfl
  | of j a =>
    rw [← DirectSum.lof_eq_of R, cohomologyDirectSum_lof, ← LinearMap.comp_apply,
      ← cohomologyMapBaseLinear_comp, DirectSum.component.of]
    by_cases hj : j = i
    · subst j
      simp [cohomologyMapBaseLinear_id]
      rfl
    · simp [Sigma.ι_π_of_ne F hj, cohomologyMapBaseLinear_zero, hj]
      rfl

/-- The comparison from the direct sum of cohomology modules to the cohomology of the coproduct
is injective. -/
lemma cohomologyDirectSum_injective : Function.Injective (cohomologyDirectSum R X F n) := by
  intro x y h
  apply DirectSum.ext_component R
  intro i
  rw [← cohomologyDirectSum_component R X F n i x, ← cohomologyDirectSum_component R X F n i y, h]

end

end AlgebraicGeometry.Scheme.Modules
