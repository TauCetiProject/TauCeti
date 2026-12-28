/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Algebra.Category.Grp.Products

/-!
# Cohomology of a coproduct of sheaves of modules

For a scheme over a commutative ring and a family of sheaves of modules with a coproduct,
`Scheme.Modules.cohomologySigmaComparison` maps the direct sum of the cohomology modules to the
cohomology of the coproduct. Its restriction to each summand is
`Scheme.Modules.cohomologySigmaComparison_lof`. The projections recover the components, so
`Scheme.Modules.cohomologySigmaComparison_injective` holds in every degree.

## References

* The Stacks Project, Lemma 30.19.3, Tag 0897, for the motivation from finiteness of graded
  cohomology and uniform vanishing.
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
def cohomologySigmaComparison :
    (⨁ i, Cohomology (F i) n) →ₗ[R] Cohomology (∐ F) n :=
  DirectSum.toModule R ι _ fun i => cohomologyMapBaseLinear R X (Sigma.ι F i) n

/-- On each summand the comparison is the linear map induced by the coproduct inclusion. -/
@[simp]
lemma cohomologySigmaComparison_lof (i : ι) (x : Cohomology (F i) n) :
    cohomologySigmaComparison R X F n (DirectSum.lof R ι _ i x) =
      cohomologyMapBaseLinear R X (Sigma.ι F i) n x :=
  by rw [cohomologySigmaComparison, DirectSum.toModule_lof]

/-- The underlying additive map is the comparison for the cohomology functor. -/
lemma cohomologySigmaComparison_toAddMonoid :
    (cohomologySigmaComparison R X F n).toAddMonoidHom =
      DirectSum.toAddMonoid fun j ↦ ((cohomologyFunctor X n).map (Sigma.ι F j)).hom := by
  have h : (fun i ↦ (cohomologyMapBaseLinear R X (Sigma.ι F i) n).toAddMonoidHom) =
      fun i ↦ ((cohomologyFunctor X n).map (Sigma.ι F i)).hom := by
    funext i
    exact DFunLike.ext _ _ (cohomologyMapBaseLinear_apply R X (Sigma.ι F i) n)
  rw [← h]
  exact DFunLike.coe_injective (DirectSum.coe_toModule_eq_coe_toAddMonoid R ι _
    (fun i ↦ cohomologyMapBaseLinear R X (Sigma.ι F i) n))

/-- Applying cohomology to a coproduct projection recovers the corresponding component. -/
@[simp]
lemma cohomologyMap_π_cohomologySigmaComparison (i : ι) (z : ⨁ j, Cohomology (F j) n) :
    cohomologyMap (Sigma.π F i) n (cohomologySigmaComparison R X F n z) =
      DirectSum.component R ι _ i z := by
  have h := AddCommGrpCat.map_π_toAddMonoid F (cohomologyFunctor X n) i z
  rw [← cohomologySigmaComparison_toAddMonoid R, cohomologyFunctor_map] at h
  -- The carrier of the cohomology group uses the semireducible identification of
  -- `X.Modules` with sheaves of modules, so `rw` cannot match `hom_ofHom` here.
  erw [AddCommGrpCat.hom_ofHom (cohomologyMap (Sigma.π F i) n),
    LinearMap.toAddMonoidHom_coe, DirectSum.apply_eq_component R z i] at h
  exact h

/-- The comparison from the direct sum of cohomology modules to the cohomology of the coproduct
is injective. -/
lemma cohomologySigmaComparison_injective :
    Function.Injective (cohomologySigmaComparison R X F n) := by
  rw [← LinearMap.toAddMonoidHom_coe, cohomologySigmaComparison_toAddMonoid]
  exact AddCommGrpCat.toAddMonoid_map_sigmaι_injective F (cohomologyFunctor X n)

end

end AlgebraicGeometry.Scheme.Modules
