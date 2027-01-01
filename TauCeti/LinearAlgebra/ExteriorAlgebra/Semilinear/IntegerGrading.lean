/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic

/-!
# Semilinear maps of exterior algebras preserve the integer grading

For a ring homomorphism `a : R →+* R'` and an `a`-semilinear map `f : M → M'`, the induced ring
homomorphism `ExteriorAlgebra.semilinearMap f : ⋀[R] M →+* ⋀[R'] M'` carries the piece of degree `p`
of the `ℤ`-grading by exterior degree into the piece of degree `p`.

## Main results

* `ExteriorAlgebra.semilinearMap_mem_integerGrading`: `semilinearMap f` preserves the integer
  degree.
-/

public section

open TauCeti.ExteriorAlgebra

namespace ExteriorAlgebra

variable {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R' M'] {a : R →+* R'}

/-- `semilinearMap f` preserves the integer grading by exterior degree. -/
theorem semilinearMap_mem_integerGrading (f : M →ₛₗ[a] M') {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ integerGrading R M p) : semilinearMap f x ∈ integerGrading R' M' p := by
  obtain hp | hp := lt_or_ge p 0
  · rw [integerGrading_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · lift p to ℕ using hp
    rw [integerGrading_natCast] at hx ⊢
    exact semilinearMap_mem_exteriorPower f hx

end ExteriorAlgebra
