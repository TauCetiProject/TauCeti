/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# A nondegenerate bilinear form in the coordinates of a basis and its dual basis

Let `B` be a nondegenerate bilinear form on a vector space `V` over a field, `b` a finite basis of
`V` and `c` its `B`-dual basis (`LinearMap.BilinForm.dualBasis`). Since coordinates in `b` are
pairings against `c` (`LinearMap.BilinForm.repr_apply_eq_apply_dualBasis`), `B` is the dot product
of the coordinates of its first argument in `c` with those of its second argument in `b`.

Over a commutative algebra `R` of the field, the same statement for the base change `B_R` is
`LinearMap.BilinForm.baseChange_eq_sum_dualBasis`.

## Main results

* `LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis`: `B x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the
  coordinates of `x` in the `B`-dual basis of `b` and `yᵢ` those of `y` in `b`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- **A nondegenerate form in coordinates**: for a basis `b` and its `B`-dual basis `c`,
`B x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the coordinates of `x` in `c` and `yᵢ` those of `y` in `b`. -/
theorem apply_eq_sum_equivFun_dualBasis {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (b : Basis ι K V) (x y : V) :
    B x y = ∑ i, (B.dualBasis hB b).equivFun x i * b.equivFun y i := by
  conv_lhs => rw [← (B.dualBasis hB b).sum_equivFun x]
  simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← repr_apply_eq_apply_dualBasis hB, Basis.equivFun_apply]

end LinearMap.BilinForm
