/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Weight vectors for the extension of a linear map along a base change

Let `f : Y → N` be a base change of modules along `R → A`, let `L` be a Lie algebra over `A` and
let `θ : Y → L` be `R`-linear. A vector of an `L`-module on which the elements `θ y` act through a
linear form `α` on `N` is a weight vector, of weight `α`, for the extension `N → L` of `θ`. For
instance, relations of a Cartan subalgebra `ℚ ⊗ Y` can be checked on the lattice `Y`.

## Main results

* `IsBaseChange.lift_lie_eq_smul`: the statement above.
* `IsBaseChange.lift_lie_eq_zero`: the case `α = 0`.
-/

public section

namespace IsBaseChange

variable {R A Y N L M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Y] [Module R Y]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [LieRing L] [LieAlgebra A L] [Module R L] [IsScalarTower R A L]
  [AddCommGroup M] [Module A M] [LieRingModule L M] [LieModule A L M]
  {f : Y →ₗ[R] N} (hf : IsBaseChange A f) (θ : Y →ₗ[R] L)

/-- If the values `θ y` act on `m` through a linear form `α`, so do the values of the extension of
`θ` along a base change. -/
theorem lift_lie_eq_smul (α : N →ₗ[A] A) {m : M} (h : ∀ y, ⁅θ y, m⁆ = α (f y) • m) (x : N) :
    ⁅hf.lift θ x, m⁆ = α x • m := by
  have h' := hf.algHom_ext ((LieModule.toEnd A L M : L →ₗ[A] Module.End A M).flip m ∘ₗ hf.lift θ)
    (α.smulRight m) fun y ↦ by simpa [hf.lift_eq] using h y
  simpa using LinearMap.congr_fun h' x

/-- If the values `θ y` annihilate `m`, so do the values of the extension of `θ` along a base
change. -/
theorem lift_lie_eq_zero {m : M} (h : ∀ y, ⁅θ y, m⁆ = 0) (x : N) : ⁅hf.lift θ x, m⁆ = 0 := by
  simpa using hf.lift_lie_eq_smul θ 0 (m := m) (fun y ↦ by simpa using h y) x

end IsBaseChange
