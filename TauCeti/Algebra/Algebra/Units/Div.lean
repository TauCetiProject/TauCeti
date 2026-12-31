/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Hom

/-!
# Dividing by a unit of the base ring

In an `R`-algebra `K` that is a division semiring, the image of an element of `R` divided by the
image of a unit of `R` is again the image of an element of `R`
(`IsUnit.exists_algebraMap_div_eq_algebraMap`). For `R` a local ring with fraction field `K`, this
says that a fraction whose denominator lies outside the maximal ideal is integral.
-/

public section

/-- In an `R`-algebra `K` that is a division semiring, the image of `x : R` divided by the image of
a unit `d` of `R` is the image of an element of `R`. -/
theorem IsUnit.exists_algebraMap_div_eq_algebraMap {R K : Type*} [CommSemiring R]
    [DivisionSemiring K] [Algebra R K] {d : R} (hd : IsUnit d) (x : R) :
    ∃ c : R, algebraMap R K x / algebraMap R K d = algebraMap R K c := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨x * ↑u⁻¹, by rw [map_mul, map_units_inv, div_eq_mul_inv]⟩
