/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import TauCeti.Algebra.Group.Units.Hom

/-!
# Multiples by images of units in submodules over the base ring

Let `K` be a division ring that is an algebra over a commutative semiring `A`. Multiplication by a
power of the image in `K` of a unit of `A` does not change membership in an `A`-submodule of a
`K`-vector space.

## Main results

* `TauCeti.algebraMap_units_zpow_smul_mem_iff`: `cⁿ x` is in the submodule exactly when `x` is, for
  `n : ℤ` and `c` the image of a unit.
-/

public section

namespace TauCeti

/-- If `u` is a unit of `A` with image `c` in a division ring `K`, then an `A`-submodule of a
`K`-vector space contains `c^n x` exactly when it contains `x`. -/
theorem algebraMap_units_zpow_smul_mem_iff {A K M σ : Type*} [CommSemiring A] [DivisionRing K]
    [Algebra A K] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower A K M] [SetLike σ M]
    [SMulMemClass σ A M] {S : σ} {x : M} (u : Aˣ) (n : ℤ) :
    algebraMap A K u ^ n • x ∈ S ↔ x ∈ S := by
  have h (m : ℤ) {y : M} (hy : y ∈ S) : algebraMap A K u ^ m • y ∈ S := by
    rw [← map_units_zpow, algebraMap_smul]
    exact SMulMemClass.smul_mem _ hy
  refine ⟨fun hx => ?_, h n⟩
  have hu : algebraMap A K u ≠ 0 := (u.isUnit.map (algebraMap A K)).ne_zero
  simpa only [smul_smul, ← zpow_add₀ hu, neg_add_cancel, zpow_zero, one_smul] using h (-n) hx

end TauCeti
