/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm.Galois

/-!
# The finite adelic norm and complex conjugation on a CM field

For a CM field `E`, the star structure on the finite adeles is the transport along complex
conjugation (`NumberField.IsCMField.finiteAdeleConj_def`), so `‖star x‖ = ‖x‖` by the invariance
of the norm under field isomorphisms (`TauCeti.GlobalNumberFields.norm_finiteAdeleEquiv`). As the
norm is multiplicative, a matrix `g` over the finite adeles of `E` and a matrix `J` satisfy
`‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖`: if `gᴴ J g = J'` with `det J` and `det J'` units, this
computes `‖det g‖`.

## Main results

* `NumberField.IsCMField.norm_star_finiteAdeleRing`: `‖star x‖ = ‖x‖` over a CM field.
* `NumberField.IsCMField.norm_det_conjTranspose_mul_mul_finiteAdeleRing`:
  `‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖` over a CM field.

## Attribution

`norm_star_finiteAdeleRing` is the finite part of `New.ideleAbs_star` in
`src/Lib/Adelic/Adeles/IdeleModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean); here it is a
case of the invariance under every isomorphism of number fields.
-/

public section

open IsDedekindDomain NumberField Matrix TauCeti.GlobalNumberFields
open scoped AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex conjugation preserves the norm on the finite adeles of a CM field. -/
@[simp]
theorem norm_star_finiteAdeleRing (x : 𝔸ᶠ[E]) : ‖star x‖ = ‖x‖ := by
  rw [← finiteAdeleConj_apply, finiteAdeleConj_def, norm_finiteAdeleEquiv]

/-- For square matrices `g` and `J` over the finite adeles of a CM field,
`‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖`. -/
theorem norm_det_conjTranspose_mul_mul_finiteAdeleRing {n : Type*} [Fintype n] [DecidableEq n]
    (g J : Matrix n n 𝔸ᶠ[E]) : ‖(gᴴ * J * g).det‖ = ‖g.det‖ ^ 2 * ‖J.det‖ := by
  rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star_finiteAdeleRing]
  ring

end NumberField.IsCMField
