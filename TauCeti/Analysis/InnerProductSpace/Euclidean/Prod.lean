/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `𝕜ⁿ⁺ⁿ'` as the `L²` product of `𝕜ⁿ` and `𝕜ⁿ'`

Mathlib's `EuclideanSpace.finAddEquivProd` identifies `𝕜ⁿ⁺ⁿ'` with `𝕜ⁿ × 𝕜ⁿ'` as a continuous
linear equivalence onto the product with the sup norm. This file upgrades it to the linear isometry
`EuclideanSpace.finAddLinearIsometryEquivProd` onto the `L²` product `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')`,
assembled from `LinearIsometryEquiv.piLpCongrLeft` and `PiLp.sumPiLpEquivProdLpPiLp`.

## Main results

* `EuclideanSpace.finAddLinearIsometryEquivProd`: the linear isometry
  `𝕜ⁿ⁺ⁿ' ≃ WithLp 2 (𝕜ⁿ × 𝕜ⁿ')`.
* `EuclideanSpace.ofLp_finAddLinearIsometryEquivProd`: it is `EuclideanSpace.finAddEquivProd`
  followed by `WithLp.ofLp`.
* `EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd`: the square of the norm of a point of
  `𝕜ⁿ⁺ⁿ'` is the sum of the squares of the norms of its blocks.
-/

public section

open WithLp

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n n' : ℕ}

/-- The identification `𝕜ⁿ⁺ⁿ' ≃ 𝕜ⁿ × 𝕜ⁿ'` of `EuclideanSpace.finAddEquivProd`, as a linear
isometry onto the `L²` product `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')`. These are the coordinates in which the
product charts `TauCeti.prodEuclideanChartedSpace` read the two factors. -/
noncomputable def finAddLinearIsometryEquivProd :
    EuclideanSpace 𝕜 (Fin (n + n')) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

/-- `EuclideanSpace.finAddLinearIsometryEquivProd` is `EuclideanSpace.finAddEquivProd` followed by
the identification of `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')` with `𝕜ⁿ × 𝕜ⁿ'`. -/
@[simp]
theorem ofLp_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    ofLp (finAddLinearIsometryEquivProd z) = finAddEquivProd z :=
  (rfl)

/-- The first coordinate of `EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem fst_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).fst = (finAddEquivProd z).1 :=
  (rfl)

/-- The second coordinate of `EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem snd_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).snd = (finAddEquivProd z).2 :=
  (rfl)

/-- The square of the norm of a point of `𝕜ⁿ⁺ⁿ'` is the sum of the squares of the norms of its
two blocks. -/
theorem norm_sq_eq_add_norm_sq_finAddEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    ‖z‖ ^ 2 = ‖(finAddEquivProd z).1‖ ^ 2 + ‖(finAddEquivProd z).2‖ ^ 2 := by
  rw [← finAddLinearIsometryEquivProd.norm_map z, WithLp.prod_norm_sq_eq_of_L2,
    fst_finAddLinearIsometryEquivProd, snd_finAddLinearIsometryEquivProd]

/-- `EuclideanSpace.finAddEquivProd` inverts `EuclideanSpace.finAddLinearIsometryEquivProd` on
pairs: the point of `𝕜ⁿ⁺ⁿ'` with coordinates `(x, y)` in `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')` has coordinates
`(x, y)` in `𝕜ⁿ × 𝕜ⁿ'`. -/
theorem finAddEquivProd_finAddLinearIsometryEquivProd_symm_toLp
    (q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :
    finAddEquivProd (finAddLinearIsometryEquivProd.symm (toLp 2 q)) = q := by
  rw [← ofLp_finAddLinearIsometryEquivProd, LinearIsometryEquiv.apply_symm_apply, ofLp_toLp]

/-- The first `n` coordinates of the point of `𝕜ⁿ⁺ⁿ'` with blocks `(x, y)` are those of `x`. -/
theorem finAddEquivProd_symm_apply_castAdd (x : EuclideanSpace 𝕜 (Fin n))
    (y : EuclideanSpace 𝕜 (Fin n')) (i : Fin n) :
    finAddEquivProd.symm (x, y) (Fin.castAdd n' i) = x i := by
  simp [finAddEquivProd]

end EuclideanSpace
