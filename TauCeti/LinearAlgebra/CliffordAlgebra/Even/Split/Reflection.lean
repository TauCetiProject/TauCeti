/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action

/-!
# The Dickson invariant of a reflection

Let `R` be a commutative ring, `n ≥ 1`, and `q = TauCeti.splitEvenForm R n`. The reflection
`y ↦ y - (b_q(v, y) / q(v)) v` in a vector `v` for which `q(v)` is a unit has Dickson invariant `1`.
Nothing is assumed of `2`; in characteristic two the reflection is a transvection of determinant
`1`, and the Dickson invariant still detects it.

In the Clifford algebra, conjugation by `v` is the negative of the reflection on vectors. So it is
the automorphism of the reflection on the even Clifford algebra
(`CliffordAlgebra.equivOfIsometry_reflectionOrthogonal`), and it exchanges the two central
idempotents `z` and `1 - z`, because every vector does
(`TauCeti.ι_mul_splitEvenCentralIdempotent`).

## Main results

* `TauCeti.splitEvenDickson_reflectionOrthogonal`: reflections have Dickson invariant `1`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2, for the Dickson invariant.
-/

public section

open CliffordAlgebra

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- **A reflection has Dickson invariant `1`**: the reflection in a vector `v` with `q(v)` a unit
exchanges the central idempotents `z` and `1 - z` of the even Clifford algebra. -/
@[simp]
theorem splitEvenDickson_reflectionOrthogonal (v : SplitEvenSpace R n)
    [Invertible (splitEvenForm R n v)] :
    splitEvenDickson (QuadraticMap.reflectionOrthogonal (splitEvenForm R n) v) = 1 := by
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 0)
  apply Subtype.ext
  rw [coe_evenEquivOfIsometry_apply, equivOfIsometry_reflectionOrthogonal,
    involute_eq_of_mem_even (splitEvenCentralIdempotent R n).property, coe_unitι,
    ι_mul_splitEvenCentralIdempotent, mul_assoc, ← coe_unitι, Units.mul_inv]
  simp

end TauCeti
