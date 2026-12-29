/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# The projector of a finite projective right module

Let `M` be a right `R`-module with vectors `v i` and linear forms `f i` such that
`x = ∑ i, v i · f i x` for all `x`. Then `x ↦ (f i x)` embeds `M` in `Rⁿ` with the retraction
`(r i) ↦ ∑ i, v i · r i`, and the corresponding projector on `Rⁿ` is the matrix `(f i (v j))`.

## Main definitions

* `TauCeti.BimoduleRightDual.projector`: the matrix `(f i (v j))`, which is idempotent by
  `TauCeti.BimoduleRightDual.isIdempotentElem_projector`.
-/

public section

open MulOpposite

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  {ι : Type*} [Fintype ι]

namespace TauCeti.BimoduleRightDual

/-- The matrix `(f i (v j))` of a family of vectors `v` and linear forms `f` of a right module. If
`x = ∑ i, v i · f i x` for all `x`, it is the projector of `Rⁿ` onto the image of the module. -/
def projector (v : ι → M) (f : ι → BimoduleRightDual R M) : Matrix ι ι R :=
  .of fun i j ↦ f i (v j)

omit [Fintype ι] in
@[simp]
theorem projector_apply (v : ι → M) (f : ι → BimoduleRightDual R M) (i j : ι) :
    projector v f i j = f i (v j) :=
  (rfl)

/-- The projector fixes the coordinates of the vectors of the module. -/
theorem sum_projector_mul {v : ι → M} {f : ι → BimoduleRightDual R M}
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (i : ι) (x : M) :
    ∑ j, projector v f i j * f j x = f i x := by
  simpa using LinearMap.congr_fun (sum_apply_smul_eq_of_sum_op_smul_eq v f h (f i)) x

/-- The matrix of a splitting of a finite projective module is idempotent. -/
theorem isIdempotentElem_projector {v : ι → M} {f : ι → BimoduleRightDual R M}
    (h : ∀ x, ∑ i, op (f i x) • v i = x) : IsIdempotentElem (projector v f) :=
  Matrix.ext fun i k ↦ sum_projector_mul h i (v k)

end TauCeti.BimoduleRightDual
