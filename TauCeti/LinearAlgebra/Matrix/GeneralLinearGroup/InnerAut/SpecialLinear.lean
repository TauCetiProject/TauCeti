/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Conjugation of the special linear group by the general linear group

Conjugation by an invertible matrix `P` preserves determinants, so `A ↦ P A P⁻¹` is an automorphism
of the group `SL(n, R)`. This file bundles these automorphisms into a group homomorphism
`GL(n, R) → Aut SL(n, R)`, over every commutative ring and in every rank. On `SL(n, R)` itself it is
the usual conjugation, but in general `GL(n, R)`-conjugation has more orbits identified: over a ring
in which not every unit is an `n`-th power, two elements of `SL(n, R)` can be conjugate under
`GL(n, R)` without being conjugate under `SL(n, R)`.

## Main declarations

* `Matrix.GeneralLinearGroup.conjSL`: the homomorphism `GL(n, R) → Aut SL(n, R)`.
* `Matrix.GeneralLinearGroup.trace_conjSL`: conjugation preserves the trace.
* `Matrix.GeneralLinearGroup.map_conjSL`: conjugation commutes with a change of coefficients.
* `Matrix.GeneralLinearGroup.conjSL_eq_iff`: `P A P⁻¹ = B` exactly when `P A = B P`.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- Conjugation `A ↦ P A P⁻¹` of determinant-one matrices by an invertible matrix `P`, as a
homomorphism from `GL(n, R)` to the automorphisms of the group `SL(n, R)`. -/
noncomputable def conjSL : GL n R →* MulAut (SpecialLinearGroup n R) where
  toFun P :=
    { toFun A := ⟨innerAut P A, by rw [innerAut_apply, det_units_conj, A.det_coe]⟩
      invFun A := ⟨innerAut P⁻¹ A, by rw [innerAut_apply, det_units_conj, A.det_coe]⟩
      left_inv A := Subtype.ext (innerAut_inv_apply_innerAut P _)
      right_inv A := Subtype.ext (innerAut_apply_innerAut_inv P _)
      map_mul' A B := Subtype.ext (map_mul (innerAut P) (A : Matrix n n R) B) }
  map_one' := MulEquiv.ext fun A ↦ Subtype.ext <| by
    change innerAut 1 (A : Matrix n n R) = A
    rw [map_one, AlgEquiv.one_apply]
  map_mul' P Q := MulEquiv.ext fun A ↦ Subtype.ext <| by
    change innerAut (P * Q) (A : Matrix n n R) = innerAut P (innerAut Q A)
    rw [map_mul, AlgEquiv.mul_apply]

/-- The matrix of the conjugate of `A` by `P` is `P A P⁻¹`. -/
@[simp]
theorem coe_conjSL_apply (P : GL n R) (A : SpecialLinearGroup n R) :
    (conjSL P A : Matrix n n R) = P * A * (P⁻¹ : GL n R) :=
  innerAut_apply P A

/-- In `GL(n, R)`, the conjugate of `A` by `P` is the group-theoretic conjugate. -/
theorem toGL_conjSL (P : GL n R) (A : SpecialLinearGroup n R) :
    SpecialLinearGroup.toGL (conjSL P A) = P * SpecialLinearGroup.toGL A * P⁻¹ :=
  Units.ext (by simp)

/-- Conjugation by the image of an element of `SL(n, R)` is conjugation inside `SL(n, R)`. -/
@[simp]
theorem conjSL_toGL (P : SpecialLinearGroup n R) :
    conjSL (SpecialLinearGroup.toGL P) = MulAut.conj P := by
  ext A : 1
  apply SpecialLinearGroup.toGL_injective
  rw [toGL_conjSL, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Conjugation by an invertible matrix preserves the trace. -/
theorem trace_conjSL (P : GL n R) (A : SpecialLinearGroup n R) :
    (conjSL P A : Matrix n n R).trace = (A : Matrix n n R).trace :=
  trace_innerAut P A

/-- Conjugation by an invertible matrix commutes with a change of coefficients. -/
theorem map_conjSL (f : R →+* S) (P : GL n R) (A : SpecialLinearGroup n R) :
    SpecialLinearGroup.map f (conjSL P A) = conjSL (map f P) (SpecialLinearGroup.map f A) := by
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearGroup.toGL_map, toGL_conjSL, toGL_conjSL, SpecialLinearGroup.toGL_map,
    map_mul, map_mul, map_inv]

/-- The conjugate of `A` by `P` is `B` exactly when `P A = B P`. -/
theorem conjSL_eq_iff {P : GL n R} {A B : SpecialLinearGroup n R} :
    conjSL P A = B ↔ (P : Matrix n n R) * A = B * P := by
  rw [← SpecialLinearGroup.toGL_injective.eq_iff, toGL_conjSL, mul_inv_eq_iff_eq_mul, Units.ext_iff]
  simp

end Matrix.GeneralLinearGroup
