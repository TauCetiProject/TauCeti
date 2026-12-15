/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The diagonal splitting of a doubled hermitian form

Let `R` be a commutative ring with an involution in which `2` is invertible, and `J` an invertible
hermitian matrix on `n`. The doubled form `diag(J, −J)` on `n ⊕ n` is split over the empty core:
the diagonal `k = (1; 1)` and the antidiagonal `l = ½ (J⁻¹; −J⁻¹)` are isotropic frames along `n`
with `lᴴ diag(J, −J) k = 1`.

## Main definitions

* `TauCeti.IsotropicSplitting.doubling`: the splitting of `diag(J, −J)` over an empty core with
  frames `k = (1; 1)` and `l = ½ (J⁻¹; −J⁻¹)`.

## Provenance

Ported from `New.Space.diagonalSplitting` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is stated for the sum `V ⊕ V⁻` of a
space with adelic frame and its negative; here it is stated for the Gram matrices over any
commutative ring with an involution in which `2` is invertible.
-/

public section

open Matrix

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {n n₀ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [IsEmpty n₀] {J : Matrix n n R}

/-- The **diagonal splitting** of the doubled form `diag(J, −J)` of an invertible hermitian matrix
`J`, over an empty core `A₀`: the isotropic frames are the diagonal `k = (1; 1)` and the
antidiagonal `l = ½ (J⁻¹; −J⁻¹)`. -/
noncomputable def doubling (hJ : J.IsHermitian) (hJu : IsUnit J) (A₀ : Matrix n₀ n₀ R) :
    IsotropicSplitting (fromBlocks J 0 0 (-J)) A₀ n where
  k := fromRows 1 1
  l := fromRows ((⅟2 : R) • J⁻¹) (-((⅟2 : R) • J⁻¹))
  ι := 0
  isHermitian := hJ.fromBlocks (by simp) hJ.neg
  isUnit_core := isUnit_of_subsingleton A₀
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, hJ.inv.eq]
  gram_lk := by
    have hJ' : J⁻¹ * J = 1 := nonsing_inv_mul J ((isUnit_iff_isUnit_det J).1 hJu)
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_smul, hJ.inv.eq,
      conjTranspose_neg, fromCols_mul_fromBlocks, Algebra.smul_mul_assoc, hJ', mul_zero, add_zero,
      mul_neg, neg_mul, neg_neg, zero_add, fromCols_mul_fromRows, mul_one]
    rw [← add_smul, ← star_add, invOf_two_add_invOf_two, star_one, one_smul]
  gram_ιι := Subsingleton.elim _ _
  gram_ιk := by simp
  gram_ιl := by simp
  card_eq := by simp [Fintype.card_sum, two_mul]

variable (hJ : J.IsHermitian) (hJu : IsUnit J) (A₀ : Matrix n₀ n₀ R)

/-- The frame `k` of the diagonal splitting is the diagonal `(1; 1)`. -/
@[simp]
theorem doubling_k : (doubling hJ hJu A₀).k = fromRows 1 1 :=
  (rfl)

/-- The frame `l` of the diagonal splitting is the antidiagonal `½ (J⁻¹; −J⁻¹)`. -/
@[simp]
theorem doubling_l : (doubling hJ hJu A₀).l = fromRows ((⅟2 : R) • J⁻¹) (-((⅟2 : R) • J⁻¹)) :=
  (rfl)

/-- The core embedding of the diagonal splitting is zero. -/
@[simp]
theorem doubling_ι : (doubling hJ hJu A₀).ι = 0 :=
  (rfl)

end IsotropicSplitting

end TauCeti
