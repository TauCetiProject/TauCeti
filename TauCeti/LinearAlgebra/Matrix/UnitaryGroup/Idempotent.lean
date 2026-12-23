/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cutting unitary groups along self-adjoint idempotents

Let `R` be a commutative ring with involution and `e` an idempotent of `R` with `star e = e`. The
**cut** of `g ∈ GL_n(R)` along `e` is `e g + (1 - e) 1` (`IsIdempotentElem.cutGL`): over a
product of rings and for `e` the indicator of some factors, it is `g` on those factors and `1` on
the others. The cut of an element of the unitary group `unitaryGroupOf A` of any square matrix `A`
lies in `unitaryGroupOf A`.

## Main results

* `IsIdempotentElem.cutGL_mem_unitaryGroupOf`: the cut of an element of `unitaryGroupOf A` along a
  self-adjoint idempotent lies in `unitaryGroupOf A`.
* `IsIdempotentElem.star_cutGL_of_mem_unitarySubgroup`: for `g` in the unitary subgroup of
  `GL_n(R)`, the conjugate transpose of the cut of `g` along `e` is the inverse of the cut of `g`
  along `star e`.
-/

public section

open Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] {e : R}

/-- **Cuts preserve unitary groups.** For an idempotent `e` with `star e = e`, the cut
`e g + (1 - e) 1` of an element `g` of `unitaryGroupOf A` along `e` lies in `unitaryGroupOf A`. -/
theorem IsIdempotentElem.cutGL_mem_unitaryGroupOf (he : IsIdempotentElem e)
    (hse : Star.star e = e) {A : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    he.cutGL g ∈ unitaryGroupOf A := by
  rw [mem_unitaryGroupOf_iff] at hg ⊢
  rw [IsIdempotentElem.val_cutGL, star_add, star_smul, star_smul, hse, star_sub, star_one, hse,
    star_one]
  -- Expanding, `e² g* A g + e (1 - e) (g* A + A g) + (1 - e)² A = A` as `e² = e`.
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  linear_combination (norm := module) (e * e) • hg +
    he.eq • ((2 : R) • A - Star.star (g : Matrix n n R) * A - A * (g : Matrix n n R))

/-- For `g` in the unitary subgroup of `GL_n(R)`, the conjugate transpose of the cut of `g` along
an idempotent `e` is the inverse of the cut of `g` along the idempotent `star e`. -/
theorem IsIdempotentElem.star_cutGL_of_mem_unitarySubgroup (he : IsIdempotentElem e) {g : GL n R}
    (hg : g ∈ unitarySubgroup (GL n R)) :
    Star.star (he.cutGL g) = (he.star.cutGL g)⁻¹ := by
  rw [he.star_cutGL, ← map_inv, inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hg)]
