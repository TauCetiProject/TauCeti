/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Prod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Real

/-!
# The block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`

The standard form on `ℝᵐ⁺ⁿ` is the orthogonal sum of the standard forms on `ℝᵐ` and `ℝⁿ`, by
concatenation of coordinates (`TauCeti.realCliffordAppendIsometry`). Through this isometry the
homomorphism `CliffordAlgebra.spinCGroupProd` into the `Spinᶜ` group of an orthogonal sum becomes
the **block sum**

`Spinᶜ(m) × Spinᶜ(n) →* Spinᶜ(m + n)`

(`TauCeti.realCliffordSpinCBlockSum`). Its rotation acts on `(v, w) ∈ ℝᵐ ⊕ ℝⁿ` by the two rotations
(`TauCeti.toSpecialOrthogonal_realCliffordSpinCBlockSum_append`), its determinant character is the
product of the two determinant characters (`TauCeti.det_realCliffordSpinCBlockSum`), and it
multiplies the two central circles (`TauCeti.realCliffordSpinCBlockSum_ofCircle_ofCircle`).

## Main definitions

* `TauCeti.realCliffordAppendIsometry`: concatenation as an isometry `ℝᵐ ⊕ ℝⁿ ≃ ℝᵐ⁺ⁿ`.
* `TauCeti.realCliffordSpinCBlockSum`: the block sum of `Spinᶜ` groups.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

section Isometry

variable (m n : ℕ)

/-- **Concatenation of coordinates** as an isometry from the orthogonal sum of the standard forms
on `ℝᵐ` and `ℝⁿ` to the standard form on `ℝᵐ⁺ⁿ`. -/
def realCliffordAppendIsometry :
    ((realCliffordForm m 0).prod (realCliffordForm n 0)).IsometryEquiv
      (realCliffordForm (m + n) 0) :=
  (realCliffordSplitIsometry m n 0 0).symm

/-- `realCliffordAppendIsometry` concatenates the coordinates of its two arguments. -/
@[simp]
theorem realCliffordAppendIsometry_apply (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    realCliffordAppendIsometry m n x = Fin.append x.1 x.2 := by
  refine (realCliffordSplitIsometry m n 0 0).toLinearEquiv.symm_apply_eq.2
    (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  -- The coordinates of a block are those of `Fin (m + 0)` and `Fin (n + 0)`, all positive.
  · exact ((realCliffordSplitIsometry_fst_pos m n 0 0 _ i).trans
      (Fin.append_left x.1 x.2 i)).symm
  · exact ((realCliffordSplitIsometry_snd_pos m n 0 0 _ i).trans
      (Fin.append_right x.1 x.2 i)).symm

end Isometry

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- **The block sum `Spinᶜ(m) × Spinᶜ(n) →* Spinᶜ(m + n)`**: `CliffordAlgebra.spinCGroupProd`
followed by the isomorphism induced by concatenation of coordinates. -/
def realCliffordSpinCBlockSum :
    realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n →*
      realCliffordSpinCGroupZero (m + n) :=
  ((realCliffordAppendIsometry m n).toIsometry.spinCGroupMap _ _).comp
    (spinCGroupProd (realCliffordForm m 0) (realCliffordForm n 0) _ _)

/-- The block sum is `CliffordAlgebra.spinCGroupProd` followed by the map induced by concatenation
of coordinates. -/
theorem realCliffordSpinCBlockSum_apply
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) :
    realCliffordSpinCBlockSum m n x =
      (realCliffordAppendIsometry m n).toIsometry.spinCGroupMap _ _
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

/-- **The rotation of a block sum** acts on `(v, w) ∈ ℝᵐ ⊕ ℝⁿ` by the rotations of the two
factors. -/
@[simp]
theorem toSpecialOrthogonal_realCliffordSpinCBlockSum_append
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) (v : Fin m → ℝ)
    (w : Fin n → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ _ (realCliffordSpinCBlockSum m n x) :
        (Fin (m + n) → ℝ) ≃ₗ[ℝ] (Fin (m + n) → ℝ)) (Fin.append (m := m) v w) =
      Fin.append (m := m)
        ((spinCGroup.toSpecialOrthogonal _ _ x.1 : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) v)
        ((spinCGroup.toSpecialOrthogonal _ _ x.2 : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) w) := by
  have h := QuadraticMap.Isometry.toSpecialOrthogonal_spinCGroupMap_apply
    (realCliffordAppendIsometry m n).toIsometry
    (QuadraticMap.prod_ne_zero_left (nondegenerate_realCliffordForm m 0).ne_zero)
    (nondegenerate_realCliffordForm (m + n) 0).ne_zero
    (spinCGroupProd (realCliffordForm m 0) (realCliffordForm n 0) _ _ x) (v, w)
  rw [toSpecialOrthogonal_spinCGroupProd, QuadraticMap.specialOrthogonalGroupProd_apply] at h
  simpa [realCliffordSpinCBlockSum_apply] using h

end TauCeti
