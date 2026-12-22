/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Transfer

/-!
# Splittings moved by a unipotent element

Let `D = (k, l, ι)` be an isotropic splitting of a hermitian Gram matrix `A` over `A₀` along `p`,
over a commutative ring with involution in which `2` is invertible, and let `j` be a unit with
`star j = -j`. For `b : Matrix p p R` the unipotent element `n(0, b)` of `D` fixes `k` and `ι` and
sends `l` to `l - k ⅟2 (j⁻¹ (b + bᴴ))`. Pulling `D` back by `n(0, b)`
(`TauCeti.IsotropicSplitting.unipotentPullback`) gives the splitting with the frames `k` and
`n(0, b)⁻¹ l = l + k ⅟2 (j⁻¹ (b + bᴴ))` and the core embedding `ι`. Its coordinate along `k` is
`kCoord n(0, b)`, and its coordinates along `l` and the core are those of `D`. For a hermitian `b`
its frame `l` is `l + k j⁻¹ b`; exchanging its frames gives a splitting along the span of
`l + k j⁻¹ b`, which meets the span of `k` only in `0`.

## Main definitions

* `TauCeti.IsotropicSplitting.unipotentPullback`: the splitting `(k, n(0, b)⁻¹ l, ι)`.

## Main results

* `TauCeti.IsotropicSplitting.unipotentPullback_l`: its frame `l` is `l + k ⅟2 (j⁻¹ (b + bᴴ))`.
* `TauCeti.IsotropicSplitting.unipotentPullback_l_of_isHermitian`: for a hermitian `b` it is
  `l + k j⁻¹ b`.
* `TauCeti.IsotropicSplitting.unipotentPullback_kCoord`: its coordinate along `k` is
  `kCoord n(0, b)`.

## Provenance

Ported from `New.SiegelWeil.shearSplitting` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is that of the hyperbolic
plane with first frame `l + j⁻¹ a k` for `a` in the maximal real subfield, built from its frames;
here it is the pullback of any splitting by the unipotent element `n(0, b)`, for any square `b`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p) {j : Rˣ}
  (hj : star (j : R) = -j) (b : Matrix p p R)

/-- The splitting `D` **pulled back by the unipotent element** `n(0, b)`: the frames `k` and
`n(0, b)⁻¹ l = l + k ⅟2 (j⁻¹ (b + bᴴ))` and the core embedding `ι`
(`TauCeti.IsotropicSplitting.unipotentPullback_l`), with coordinate `kCoord n(0, b)` along `k`
(`TauCeti.IsotropicSplitting.unipotentPullback_kCoord`). -/
def unipotentPullback : IsotropicSplitting A A₀ p :=
  D.pullback (x := (D.unipotent hj 0 b : GL n R))
    (mem_unitaryGroupOf_iff.1 (D.unipotent hj 0 b).property) (x₀ := 1) (by simp)

/-- The coordinate along `k` of the pullback by `n(0, b)` is `kCoord n(0, b)`. -/
@[simp]
theorem unipotentPullback_kCoord :
    (D.unipotentPullback hj b).kCoord =
      D.kCoord * ((D.unipotent hj 0 b : GL n R) : Matrix n n R) :=
  pullback_kCoord ..

/-- The pullback by `n(0, b)` has the frame `k` of `D`. -/
@[simp]
theorem unipotentPullback_k : (D.unipotentPullback hj b).k = D.k := by
  have hdet := isUnits_det_units (D.unipotent hj 0 b : GL n R)
  rw [unipotentPullback, pullback_k]
  conv_lhs => rw [← D.unipotent_mul_k hj 0 b]
  exact nonsing_inv_mul_cancel_left _ _ hdet

/-- The pullback by `n(0, b)` has the core embedding `ι` of `D`. -/
@[simp]
theorem unipotentPullback_ι : (D.unipotentPullback hj b).ι = D.ι := by
  have hdet := isUnits_det_units (D.unipotent hj 0 b : GL n R)
  rw [unipotentPullback, pullback_ι, Units.val_one, Matrix.mul_one]
  conv_lhs => rw [← add_zero D.ι, ← show D.k * ((0 : Matrix n₀ p R)ᴴ * A₀) = 0 by simp,
    ← D.unipotent_mul_ι hj 0 b]
  exact nonsing_inv_mul_cancel_left _ _ hdet

/-- The frame `l` of the pullback by `n(0, b)` is `n(0, b)⁻¹ l = l + k ⅟2 (j⁻¹ (b + bᴴ))`, as
`n(0, b)⁻¹ = n(0, -b)`. -/
@[simp]
theorem unipotentPullback_l :
    (D.unipotentPullback hj b).l = D.l + D.k * ((⅟2 : R) • ((↑j⁻¹ : R) • (b + bᴴ))) := by
  have hinv : ((D.unipotent hj 0 b : GL n R) : Matrix n n R)⁻¹ =
      ((D.unipotent hj 0 (-b) : GL n R) : Matrix n n R) := by
    refine Matrix.inv_eq_right_inv ?_
    have h := congrArg (fun g : A.unitaryGroupOf ↦ ((g : GL n R) : Matrix n n R))
      (D.unipotent_mul_unipotent hj 0 0 b (-b))
    simpa using h
  rw [unipotentPullback, pullback_l, hinv, unipotent_mul_l]
  simp only [Matrix.mul_zero, sub_zero, conjTranspose_zero, Matrix.zero_mul, add_zero,
    conjTranspose_neg, ← neg_add, smul_neg, Matrix.mul_neg, sub_neg_eq_add]

/-- For a hermitian `b`, the frame `l` of the pullback by `n(0, b)` is `l + k j⁻¹ b`. -/
theorem unipotentPullback_l_of_isHermitian {b : Matrix p p R} (hb : b.IsHermitian) :
    (D.unipotentPullback hj b).l = D.l + D.k * ((↑j⁻¹ : R) • b) := by
  rw [unipotentPullback_l, hb.eq, ← two_smul R b, smul_comm (↑j⁻¹ : R) (2 : R) b, smul_smul,
    invOf_mul_self, one_smul]

/-- The pullback by `n(0, b)` has the coordinate `lCoord` of `D` along `l`. -/
@[simp]
theorem unipotentPullback_lCoord : (D.unipotentPullback hj b).lCoord = D.lCoord := by
  rw [unipotentPullback, pullback_lCoord, val_unipotent]
  simp [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc]

/-- The pullback by `n(0, b)` has the coordinate `ιCoord` of `D` along the core. -/
@[simp]
theorem unipotentPullback_ιCoord : (D.unipotentPullback hj b).ιCoord = D.ιCoord := by
  rw [unipotentPullback, pullback_ιCoord, val_unipotent]
  simp [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc]

end IsotropicSplitting

end TauCeti
