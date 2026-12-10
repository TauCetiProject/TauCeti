/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.Tactic.Module

/-!
# Cuts of unipotent and Levi elements along a self-adjoint idempotent

Let `R` be a commutative ring with involution and `e` an idempotent of `R` with `star e = e`. The
**cut** of `g ∈ GL_n(R)` along `e` is `e g + (1 - e) 1` (`IsIdempotentElem.cutGL`): over a
product of rings and for `e` the indicator of some factors, it is `g` on those factors and `1` on
the others, and over the finite adeles it cuts `g` along a set of places. The cut of an element
of the unitary group of a matrix `A` lies in that unitary group.

Let `D` be an isotropic splitting of a hermitian matrix `A` over `A₀`. The cuts along `e` of its
unipotent and Levi elements are again unipotent and Levi elements: `n(e c, e b)` is the cut of
`n(c, b)`, and `m(cut t, cut g₀)` is the cut of `m(t, g₀)`.

## Main results

* `IsIdempotentElem.cutGL_mem_unitaryGroupOf`: the cut of an element of `unitaryGroupOf A` along a
  self-adjoint idempotent lies in `unitaryGroupOf A`.
* `TauCeti.IsotropicSplitting.coe_unipotent_smul_smul`: `n(e c, e b)` is the cut of `n(c, b)`
  along `e`.
* `TauCeti.IsotropicSplitting.coe_levi_cutGL`: `m(cut t, cut g₀)` is the cut of `m(t, g₀)` along
  `e`.

## Attribution

`coe_unipotent_smul_smul` is adapted from `New.Exchange.closurePart_radicalElement` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), which cuts an adelic radical element along a
set of places.
-/

public section

open Matrix

section CutGL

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

end CutGL

namespace TauCeti

namespace IsotropicSplitting

variable {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {R : Type*} [CommRing R] [StarRing R] {A : Matrix n n R}
  {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p) {e : R}

/-- **Cutting a Levi element.** For an idempotent `e` with `star e = e`, the Levi element
`m(cut t, cut g₀)` of the cuts of `t` and `g₀` along `e` is the cut of `m(t, g₀)` along `e`. -/
theorem coe_levi_cutGL (he : IsIdempotentElem e) (hse : star e = e) (t : GL p R)
    (g₀ : unitaryGroupOf A₀) :
    (D.levi (he.cutGL t, ⟨he.cutGL (g₀ : GL n₀ R), he.cutGL_mem_unitaryGroupOf hse g₀.property⟩) :
      GL n R) = he.cutGL (D.levi (t, g₀) : GL n R) := by
  refine Units.ext ?_
  rw [IsIdempotentElem.val_cutGL, val_levi, val_levi]
  dsimp only
  -- `(cut t)⁻¹ = cut t⁻¹`, so `(cut t)⁻¹ᴴ = e t⁻¹ᴴ + (1 - e) 1`.
  rw [← Matrix.coe_units_inv, ← Matrix.coe_units_inv, ← map_inv]
  simp only [IsIdempotentElem.val_cutGL, conjTranspose_add, conjTranspose_smul, hse, star_sub,
    star_one, conjTranspose_one]
  -- Expand `1 = k kCoord + ι ιCoord + l lCoord` and compare the three frame terms.
  rw [← D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    smul_add]
  module

variable [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- **Scaling a unipotent element by a self-adjoint idempotent.** For an idempotent `e` with
`star e = e`, the unipotent element `n(e c, e b)` is the cut `e n(c, b) + (1 - e) 1` of `n(c, b)`
along `e` (`IsIdempotentElem.cutGL`). -/
theorem coe_unipotent_smul_smul (he : IsIdempotentElem e) (hse : star e = e)
    (c : Matrix n₀ p R) (b : Matrix p p R) :
    (D.unipotent hj (e • c) (e • b) : GL n R) = he.cutGL (D.unipotent hj c b : GL n R) := by
  refine Units.ext ?_
  rw [IsIdempotentElem.val_cutGL]
  simp only [val_unipotent, conjTranspose_smul, hse, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    he.eq, Matrix.mul_add, Matrix.add_mul, smul_add]
  module

end IsotropicSplitting

end TauCeti
