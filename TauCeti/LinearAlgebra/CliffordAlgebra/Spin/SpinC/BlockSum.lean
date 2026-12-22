/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Prod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Real

/-!
# The block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`

The standard form on `ℝᵐ⁺ⁿ` is the orthogonal sum of the standard forms on `ℝᵐ` and `ℝⁿ`, by
concatenation of coordinates (the inverse of `CliffordAlgebra.realCliffordSplitIsometry m n 0 0`).
Through this isometry the homomorphism `CliffordAlgebra.spinCGroupProd` into the `Spinᶜ` group of an
orthogonal sum becomes the **block sum**

`Spinᶜ(m) × Spinᶜ(n) →* Spinᶜ(m + n)`

(`TauCeti.realCliffordSpinCBlockSum`). Its rotation is the block sum
`TauCeti.realCliffordSpecialOrthogonalBlockSum` of the two rotations
(`TauCeti.toSpecialOrthogonal_realCliffordSpinCBlockSum`), so it acts on `(v, w) ∈ ℝᵐ ⊕ ℝⁿ` by the
two rotations (`TauCeti.toSpecialOrthogonal_realCliffordSpinCBlockSum_append`), its determinant character is the
product of the two determinant characters (`TauCeti.det_realCliffordSpinCBlockSum`), and it
multiplies the two central circles (`TauCeti.realCliffordSpinCBlockSum_ofCircle_ofCircle`).

## Main definitions

* `TauCeti.realCliffordSpinCBlockSum`: the block sum of `Spinᶜ` groups.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2 and Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra QuadraticMap

namespace TauCeti

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- **The block sum `Spinᶜ(m) × Spinᶜ(n) →* Spinᶜ(m + n)`**: `CliffordAlgebra.spinCGroupProd`
followed by the isomorphism induced by concatenation of coordinates. -/
def realCliffordSpinCBlockSum :
    realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n →*
      realCliffordSpinCGroupZero (m + n) :=
  ((realCliffordSplitIsometry m n 0 0).symm.toIsometry.spinCGroupMap _ _).comp
    (spinCGroupProd (realCliffordForm m 0) (realCliffordForm n 0) _ _)

/-- The block sum is `CliffordAlgebra.spinCGroupProd` followed by the map induced by concatenation
of coordinates. -/
theorem realCliffordSpinCBlockSum_apply
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) :
    realCliffordSpinCBlockSum m n x =
      (realCliffordSplitIsometry m n 0 0).symm.toIsometry.spinCGroupMap _ _
        (spinCGroupProd (realCliffordForm m 0) (realCliffordForm n 0) _ _ x) :=
  (rfl)

/-- The block sum multiplies the central circles. -/
@[simp]
theorem realCliffordSpinCBlockSum_ofCircle_ofCircle (z w : Circle) :
    realCliffordSpinCBlockSum m n (spinCGroup.ofCircle _ _ z, spinCGroup.ofCircle _ _ w) =
      spinCGroup.ofCircle _ _ (z * w) := by
  rw [realCliffordSpinCBlockSum_apply, spinCGroupProd_ofCircle_ofCircle,
    QuadraticMap.Isometry.spinCGroupMap_ofCircle]

/-- **The determinant character is multiplicative on block sums.** -/
@[simp]
theorem det_realCliffordSpinCBlockSum
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) :
    spinCGroup.det _ _ (realCliffordSpinCBlockSum m n x) =
      spinCGroup.det _ _ x.1 * spinCGroup.det _ _ x.2 := by
  rw [realCliffordSpinCBlockSum_apply, QuadraticMap.Isometry.det_spinCGroupMap,
    det_spinCGroupProd]

/-- **The rotation of a block sum** of `Spinᶜ` elements is the special-orthogonal block sum of the
rotations of the two factors. -/
@[simp]
theorem toSpecialOrthogonal_realCliffordSpinCBlockSum
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) :
    spinCGroup.toSpecialOrthogonal _ _ (realCliffordSpinCBlockSum m n x) =
      realCliffordSpecialOrthogonalBlockSum m n
        (spinCGroup.toSpecialOrthogonal _ _ x.1, spinCGroup.toSpecialOrthogonal _ _ x.2) := by
  rw [realCliffordSpinCBlockSum_apply, IsometryEquiv.toSpecialOrthogonal_spinCGroupMap,
    toSpecialOrthogonal_spinCGroupProd, realCliffordSpecialOrthogonalBlockSum_apply]

/-- The rotation of a block sum acts on `(v, w) ∈ ℝᵐ ⊕ ℝⁿ` by the rotations of the two factors. -/
theorem toSpecialOrthogonal_realCliffordSpinCBlockSum_append
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) (v : Fin m → ℝ)
    (w : Fin n → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ _ (realCliffordSpinCBlockSum m n x) :
        (Fin (m + n) → ℝ) ≃ₗ[ℝ] (Fin (m + n) → ℝ)) (Fin.append (m := m) v w) =
      Fin.append (m := m)
        ((spinCGroup.toSpecialOrthogonal _ _ x.1 : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) v)
        ((spinCGroup.toSpecialOrthogonal _ _ x.2 : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) w) := by
  rw [toSpecialOrthogonal_realCliffordSpinCBlockSum,
    realCliffordSpecialOrthogonalBlockSum_apply_append]

end TauCeti
