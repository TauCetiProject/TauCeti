/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.Algebra.Category.Grp.Products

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

/-- The underlying additive map is the comparison for the cohomology functor. -/
private lemma cohomologyDirectSum_toAddMonoid :
    (cohomologyDirectSum R X F n).toAddMonoidHom =
      DirectSum.toAddMonoid fun j ↦ ((cohomologyFunctor X n).map (Sigma.ι F j)).hom :=
  DirectSum.addHom_ext fun j x ↦ by
    rw [LinearMap.toAddMonoidHom_coe, ← DirectSum.lof_eq_of R,
      cohomologyDirectSum_lof, cohomologyMapBaseLinear_apply]
    -- The cohomology functor takes values in the underlying groups of the cohomology modules.
    exact (DirectSum.toAddMonoid_of
      (fun i ↦ ((cohomologyFunctor X n).map (Sigma.ι F i)).hom) j x).symm

/-- Applying cohomology to a coproduct projection recovers the corresponding component. -/
@[simp]
lemma cohomologyMap_π_cohomologyDirectSum (i : ι) (z : ⨁ j, Cohomology (F j) n) :
    cohomologyMap (Sigma.π F i) n (cohomologyDirectSum R X F n z) =
      DirectSum.component R ι _ i z := by
  have h := AddCommGrpCat.map_π_toAddMonoid F (cohomologyFunctor X n) i z
  rw [← cohomologyDirectSum_toAddMonoid R, cohomologyFunctor_map] at h
  -- The linear component is the coordinate projection by definition.
  exact h

/-- The comparison from the direct sum of cohomology modules to the cohomology of the coproduct
is injective. -/
lemma cohomologyDirectSum_injective : Function.Injective (cohomologyDirectSum R X F n) := by
  rw [← LinearMap.toAddMonoidHom_coe, cohomologyDirectSum_toAddMonoid]
  exact AddCommGrpCat.toAddMonoid_map_sigmaι_injective F (cohomologyFunctor X n)

end

end AlgebraicGeometry.Scheme.Modules
