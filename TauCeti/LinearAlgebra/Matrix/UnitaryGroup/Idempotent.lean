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
* `IsIdempotentElem.star_cutGL_inv_mul_mul_cutGL_inv`: for an idempotent `e` with
  `e * star e = 0` and a hermitian invertible `H`, the cut `C` of `H⁻¹` along `e` is a congruence
  `C* H C = f • 1 + (1 - f) • H` from `H` to the form equal to `1` along `f = e + star e`.
* `IsIdempotentElem.mem_unitaryGroupOf_smul_one_add_of_cutGL_eq`: an element of the unitary
  subgroup of `GL_n(R)` equal to its cut along a self-adjoint idempotent `f` preserves
  `f • 1 + (1 - f) • H` for every `H`.

Over a product of rings, with `e` the indicator of some factors, no two of them exchanged by the
involution, the two results say that `H` is congruent to the identity form on those factors and
their conjugates, and that the unitary elements of the identity form supported there are unitary for
the form congruent to `H`.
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
    have : Star.star (H⁻¹ : GL n R) = H⁻¹ := by
      rw [star_inv]
      congr 1
      ext : 1
      exact hH
    simpa [Mi] using congrArg Units.val this
  rw [val_cutGL, star_add, star_smul, star_smul, star_sub, star_one, star_one, hs]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mi M Mi, h₁, Matrix.one_mul, h₂]
  -- The two sides differ by `(e * star e) • (H⁻¹ - 2 • 1 + H)`.
  linear_combination (norm := module) h0 • (Mi - (2 : R) • (1 : Matrix n n R) + M)

/-- **Elements supported along a self-adjoint idempotent preserve every form equal to `1`
there.** If `g` lies in the unitary subgroup of `GL_n(R)` and equals its cut along an idempotent
`f` with `star f = f`, then `g` preserves `f • 1 + (1 - f) • H` for every matrix `H`. -/
theorem IsIdempotentElem.mem_unitaryGroupOf_smul_one_add_of_cutGL_eq {f : R}
    (hf : IsIdempotentElem f) (hsf : Star.star f = f) {g : GL n R}
    (hg : g ∈ unitarySubgroup (GL n R)) (hcut : hf.cutGL g = g) (H : Matrix n n R) :
    g ∈ unitaryGroupOf (f • (1 : Matrix n n R) + (1 - f) • H) := by
  rw [mem_unitaryGroupOf_iff]
  have hG : (g : Matrix n n R) = f • (g : Matrix n n R) + (1 - f) • 1 := by
    simpa using congrArg Units.val hcut.symm
  have hGs : Star.star (g : Matrix n n R) = f • Star.star (g : Matrix n n R) + (1 - f) • 1 := by
    conv_lhs => rw [hG]
    rw [star_add, star_smul, star_smul, star_sub, star_one, star_one, hsf]
  have hu : Star.star (g : Matrix n n R) * g = 1 := by
    simpa using congrArg Units.val (Unitary.star_mul_self_of_mem hg)
  -- Blockwise along `f` and `1 - f`, the product is `g* g = 1` and `1 H 1 = H`.
  rw [hGs, hG, hf.smul_add_smul_mul_smul_add_smul, hf.smul_add_smul_mul_smul_add_smul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, ← hG, hu]
