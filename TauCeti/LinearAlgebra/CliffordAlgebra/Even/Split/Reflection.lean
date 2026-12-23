/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action

/-!
# The Dickson invariant of a reflection

Let `R` be a commutative ring, `n ≥ 1`, and `q = TauCeti.splitEvenForm R n`. The reflection
`y ↦ y - (b_q(v, y) / q(v)) v` in a vector `v` for which `q(v)` is a unit has Dickson invariant `1`.
Nothing is assumed of `2`; in characteristic two the reflection is a transvection of determinant
`1`, and the Dickson invariant still detects it.

In the Clifford algebra, conjugation by `v` is the negative of the reflection on vectors. So it is
the automorphism of the reflection on the even Clifford algebra, and it exchanges the two central
idempotents `z` and `1 - z`, because every vector does
(`TauCeti.ι_mul_splitEvenCentralIdempotent`).

## Main results

* `CliffordAlgebra.equivOfIsometry_reflectionOrthogonal`: the automorphism of the Clifford algebra
  of a reflection is the twisted conjugation by the vector.
* `TauCeti.splitEvenDickson_reflectionOrthogonal`: reflections have Dickson invariant `1`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2, for the Dickson invariant.
-/

public section

open CliffordAlgebra

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The automorphism of a reflection is a twisted conjugation**: the automorphism of the Clifford
algebra induced by the reflection in a vector `v` of invertible norm is
`x ↦ v (involute x) v⁻¹`. -/
theorem equivOfIsometry_reflectionOrthogonal (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]
    (x : CliffordAlgebra Q) :
    equivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv _
        (TauCeti.QuadraticMap.reflectionOrthogonal Q v)) x =
      (unitι Q v : CliffordAlgebra Q) * involute x *
        (((unitι Q v)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  | ι m =>
    rw [involute_ι, mul_neg, neg_mul, unitι_mul_ι_mul_inv_eq_neg_ι_reflection, neg_neg,
      equivOfIsometry_ι, TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
      TauCeti.QuadraticMap.coe_reflectionOrthogonal]
  | mul x y hx hy => simp only [map_mul, hx, hy, mul_assoc, Units.inv_mul_cancel_left]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

end CliffordAlgebra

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
