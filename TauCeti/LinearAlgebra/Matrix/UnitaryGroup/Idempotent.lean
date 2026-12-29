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

* `IsIdempotentElem.cutGL_mem_unitaryGroupOf_smul_add_smul`: the cut of an element of
  `unitaryGroupOf A` along a self-adjoint idempotent `e` preserves `e • A + (1 - e) • B` for every
  matrix `B`.
* `IsIdempotentElem.cutGL_mem_unitaryGroupOf`: the cut of an element of `unitaryGroupOf A` along a
  self-adjoint idempotent lies in `unitaryGroupOf A`.
* `IsIdempotentElem.star_cutGL_of_mem_unitarySubgroup`: for `g` in the unitary subgroup of
  `GL_n(R)`, the conjugate transpose of the cut of `g` along `e` is the inverse of the cut of `g`
  along `star e`.
* `IsIdempotentElem.star_cutGL_inv_mul_mul_cutGL_inv`: for an idempotent `e` with
  `e * star e = 0` and a hermitian invertible `H`, the cut `C` of `H⁻¹` along `e` is a congruence
  `C* H C = f • 1 + (1 - f) • H` from `H` to the form equal to `1` along `f = e + star e`.

Over a product of rings, let `e` now be the indicator of some factors, no factor being sent by the
involution to itself or to another of them (that is, `e * star e = 0`; this `e` is not
self-adjoint, unlike the one above, but `f = e + star e` is). Then `H` is congruent to a form equal
to the identity form on those factors and their conjugates, and the cuts along `f` of the unitary
elements of the identity form are unitary for that form.
-/

public section

open Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] {e : R}

/-- **Cuts preserve every form agreeing with the given one along the idempotent.** For an idempotent
`e` with `star e = e` and an element `g` of `unitaryGroupOf A`, the cut `e g + (1 - e) 1` of `g`
along `e` preserves `e • A + (1 - e) • B` for every matrix `B`. -/
theorem IsIdempotentElem.cutGL_mem_unitaryGroupOf_smul_add_smul (he : IsIdempotentElem e)
    (hse : Star.star e = e) {A : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf A)
    (B : Matrix n n R) : he.cutGL g ∈ unitaryGroupOf (e • A + (1 - e) • B) := by
  rw [mem_unitaryGroupOf_iff] at hg ⊢
  -- Blockwise along `e` and `1 - e`, the product is `g* A g = A` and `1 B 1 = B`.
  rw [IsIdempotentElem.val_cutGL, star_add, star_smul, star_smul, star_sub, star_one, star_one, hse,
    he.smul_add_smul_mul_smul_add_smul, he.smul_add_smul_mul_smul_add_smul, hg, Matrix.one_mul,
    Matrix.mul_one]

/-- **Cuts preserve unitary groups.** For an idempotent `e` with `star e = e`, the cut
`e g + (1 - e) 1` of an element `g` of `unitaryGroupOf A` along `e` lies in `unitaryGroupOf A`. -/
theorem IsIdempotentElem.cutGL_mem_unitaryGroupOf (he : IsIdempotentElem e)
    (hse : Star.star e = e) {A : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    he.cutGL g ∈ unitaryGroupOf A := by
  simpa only [← add_smul, add_sub_cancel, one_smul] using
    he.cutGL_mem_unitaryGroupOf_smul_add_smul hse hg A

/-- For `g` in the unitary subgroup of `GL_n(R)`, the conjugate transpose of the cut of `g` along
an idempotent `e` is the inverse of the cut of `g` along the idempotent `star e`. -/
theorem IsIdempotentElem.star_cutGL_of_mem_unitarySubgroup (he : IsIdempotentElem e) {g : GL n R}
    (hg : g ∈ unitarySubgroup (GL n R)) :
    Star.star (he.cutGL g) = (he.star.cutGL g)⁻¹ := by
  rw [he.star_cutGL, ← map_inv, inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hg)]

/-- **Congruence of a hermitian form to the identity along an idempotent.** For an idempotent `e`
with `e * star e = 0` and a hermitian invertible `H`, the cut `C = e • H⁻¹ + (1 - e) • 1` of `H⁻¹`
along `e` carries `H` to the form equal to `1` along `f = e + star e` and to `H` along `1 - f`:
`C* H C = f • 1 + (1 - f) • H`. -/
theorem IsIdempotentElem.star_cutGL_inv_mul_mul_cutGL_inv (he : IsIdempotentElem e)
    (h0 : e * Star.star e = 0) (H : GL n R) (hH : (H : Matrix n n R).IsHermitian) :
    Star.star (he.cutGL H⁻¹ : Matrix n n R) * H * he.cutGL H⁻¹ =
      (e + Star.star e) • (1 : Matrix n n R) + (1 - (e + Star.star e)) • (H : Matrix n n R) := by
  set M : Matrix n n R := (H : Matrix n n R)
  set Mi : Matrix n n R := ((H⁻¹ : GL n R) : Matrix n n R)
  have h₁ : Mi * M = 1 := by simp [M, Mi]
  have h₂ : M * ((H⁻¹ : GL n R) : Matrix n n R) = 1 := by simp [M]
  have hs : Star.star Mi = Mi := by
    simpa only [Mi, Matrix.coe_units_inv, Matrix.star_eq_conjTranspose] using hH.inv.eq
  rw [val_cutGL, star_add, star_smul, star_smul, star_sub, star_one, star_one, hs]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mi M Mi, h₁, Matrix.one_mul, h₂]
  -- The two sides differ by `(e * star e) • (H⁻¹ - 2 • 1 + H)`.
  linear_combination (norm := module) h0 • (Mi - (2 : R) • (1 : Matrix n n R) + M)
