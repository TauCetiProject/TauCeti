/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CupProduct
public import TauCeti.AlgebraicGeometry.Cohomology.Pairing
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.DualCohomology

/-!
# Line-bundle cup pairings with a cohomology functional

A functional on the cohomology of a coefficient module induces a pairing on the cohomology
of a line bundle and the degree-zero classes of the twisted dual.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {W : X.Modules} {n : ℕ} (L : InvertibleSheaf X)
  (τ : Module.Dual R (Cohomology W n))

/-- Evaluate the cup product with the twisted-dual class, then apply the given functional. -/
def cohomologyFunctionalCupPairing :
    Cohomology (W ⊗ L.dual.obj) 0 →ₗ[R] Module.Dual R (Cohomology L.obj n) :=
  (cohomologyCupZeroLeft R _ L.obj n).compr₂
    (τ.comp (cohomologyMapBaseLinear R X (L.tensorDualEvaluation W) n))

/-- The pairing evaluates the cup product in coefficient cohomology. -/
@[simp]
theorem cohomologyFunctionalCupPairing_apply_apply
    (s : Cohomology (W ⊗ L.dual.obj) 0) (x : Cohomology L.obj n) :
    L.cohomologyFunctionalCupPairing τ s x =
      τ (cohomologyMapBaseLinear R X (L.tensorDualEvaluation W) n
        (cohomologyCupZeroLeft R _ L.obj n s x)) := by
  rw [cohomologyFunctionalCupPairing, LinearMap.compr₂_apply, LinearMap.comp_apply]

/-- Cup pairing by a class is pairing by the corresponding morphism of modules. -/
theorem cohomologyFunctionalCupPairing_apply_eq_cohomologyFunctionalHom
    (s : Cohomology (W ⊗ L.dual.obj) 0) :
    L.cohomologyFunctionalCupPairing τ s =
      cohomologyFunctionalHom τ L.obj (L.cohomologyZeroTensorDualEquivHom W s) := by
  ext x
  rw [cohomologyFunctionalCupPairing_apply_apply, cohomologyCupZeroLeft_apply,
    cohomologyFunctionalHom_apply, L.cohomologyZeroTensorDualEquivHom_apply W s,
    cohomologyZeroBaseLinearEquiv_apply, cohomologyMapBaseLinear_comp]
  simp only [LinearMap.comp_apply]

/-- Bijectivity of the morphism pairing gives bijectivity of the cup pairing. -/
theorem bijective_cohomologyFunctionalCupPairing
    (h : Function.Bijective (cohomologyFunctionalHom τ L.obj)) :
    Function.Bijective (L.cohomologyFunctionalCupPairing τ) := by
  rw [funext (L.cohomologyFunctionalCupPairing_apply_eq_cohomologyFunctionalHom τ)]
  exact h.comp (L.cohomologyZeroTensorDualEquivHom W).bijective

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
