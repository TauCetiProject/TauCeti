/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Cup products with a degree-zero class

A global section of a sheaf `N` defines a morphism `M ⟶ M ⊗ N` by tensoring on the right.
Applying cohomology and identifying global sections with degree-zero cohomology gives the cup
product `H⁰(X, N) × Hⁿ(X, M) → Hⁿ(X, M ⊗ N)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Section 7.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} {M N P : X.Modules}
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The cup product with a degree-zero class, acting on degree n by tensoring on the right.
Both arguments are linear over the base ring. -/
def cohomologyCupZeroLeft (N M : X.Modules) (n : ℕ) :
    Cohomology N 0 →ₗ[R] Cohomology M n →ₗ[R] Cohomology (M ⊗ N) n where
  toFun s := cohomologyMapBaseLinear R X
    (tensorWithSection M (cohomologyZeroBaseLinearEquiv R X N s)) n
  map_add' s t := by
    rw [map_add, tensorWithSection_add, cohomologyMapBaseLinear_add]
  map_smul' r s := by
    rw [LinearEquiv.map_smul, RingHom.id_apply, base_smul_globalSections, tensorWithSection_smul,
      cohomologyMapBaseLinear_comp]
    ext x
    rw [LinearMap.comp_apply, LinearMap.smul_apply, base_smul_cohomology, cohomology_smul,
      cohomologyMapBaseLinear_apply]

/-- The cup product sends a cohomology class through the morphism defined by the global
section of the degree-zero class. -/
theorem cohomologyCupZeroLeft_apply (n : ℕ) (s : Cohomology N 0) (x : Cohomology M n) :
    cohomologyCupZeroLeft R N M n s x = cohomologyMapBaseLinear R X
      (tensorWithSection M (cohomologyZeroBaseLinearEquiv R X N s)) n x := by
  rfl

/-- The degree-zero factor of the cup product is natural in its coefficient sheaf. -/
theorem cohomologyCupZeroLeft_map_left (n : ℕ) (f : N ⟶ P) (s : Cohomology N 0)
    (x : Cohomology M n) :
    cohomologyCupZeroLeft R P M n (cohomologyMapBaseLinear R X f 0 s) x =
      cohomologyMapBaseLinear R X (M ◁ f) n (cohomologyCupZeroLeft R N M n s x) := by
  rw [cohomologyCupZeroLeft_apply, cohomologyCupZeroLeft_apply,
    cohomologyZeroBaseLinearEquiv_naturality, ← tensorWithSection_comp_whiskerLeft,
    cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

/-- The degree-`n` factor of the cup product is natural in its coefficient sheaf. -/
theorem cohomologyCupZeroLeft_map_right (n : ℕ) (f : M ⟶ P) (s : Cohomology N 0)
    (x : Cohomology M n) :
    cohomologyCupZeroLeft R N P n s (cohomologyMapBaseLinear R X f n x) =
      cohomologyMapBaseLinear R X (f ▷ N) n (cohomologyCupZeroLeft R N M n s x) := by
  simp only [cohomologyCupZeroLeft_apply]
  simp only [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    tensorWithSection_comp_whiskerRight]

end

end AlgebraicGeometry.Scheme.Modules
