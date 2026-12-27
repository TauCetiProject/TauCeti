/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Action
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Projective changes of variables in binary quartics

The determinant-twisted substitution descends to an action of `PGL₂` and commutes with
base change. This is the action on binary quartics used in two-descent.

By `invariants_eq_of_smul_eq`, quartics in the same projective orbit after
an injective base change have equal quadratic and cubic invariants.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §2.6, (32).
-/

public section

open Matrix MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The determinant-twisted change of variables descends to the projective linear group. -/
instance : MulAction (PGL(2, R)) (BinaryQuartic R) :=
  letI : MulAction (GL (Fin 2) R) (BinaryQuartic R) :=
    { smul := twistedSMul, one_smul := twistedSMul_one, mul_smul := twistedSMul_mul }
  ProjGenLinGroup.mulActionOfGL twistedSMul_scalar

/-- A projective matrix acts by twisted substitution with any representative. -/
@[simp] theorem mk_smul (g : GL (Fin 2) R) (f : BinaryQuartic R) :
    ProjGenLinGroup.mk g • f = twistedSMul g f := by
  let : MulAction (GL (Fin 2) R) (BinaryQuartic R) :=
    { smul := twistedSMul, one_smul := twistedSMul_one, mul_smul := twistedSMul_mul }
  exact ProjGenLinGroup.mk_smul twistedSMul_scalar g f

/-- Over the integers every invertible matrix has determinant of square one, so its
projective class acts by ordinary substitution. -/
theorem mk_smul_eq_smul (g : GL (Fin 2) ℤ) (f : BinaryQuartic ℤ) :
    ProjGenLinGroup.mk g • f = g • f := by
  rw [mk_smul, twistedSMul_eq_smul]
  rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]

/-- The projective orbits on integral forms coincide with the ordinary matrix orbits. -/
theorem orbit_projGenLinGroup_eq (f : BinaryQuartic ℤ) :
    orbit (PGL(2, ℤ)) f = orbit (GL (Fin 2) ℤ) f := by
  ext
  simp only [mem_orbit_iff, ProjGenLinGroup.mk_surjective.exists, mk_smul_eq_smul]

/-- Integral quartics are equivalent under projective changes of variables exactly when
they are equivalent under ordinary matrix substitution. -/
theorem orbitRel_projGenLinGroup_eq :
    orbitRel (PGL(2, ℤ)) (BinaryQuartic ℤ) = orbitRel (GL (Fin 2) ℤ) (BinaryQuartic ℤ) := by
  ext f g
  rw [orbitRel_apply, orbitRel_apply, orbit_projGenLinGroup_eq]

/-- Identify each integral matrix orbit with the projective orbit of the same quartic. -/
def projectiveOrbitEquiv :
    orbitRel.Quotient (GL (Fin 2) ℤ) (BinaryQuartic ℤ) ≃
      orbitRel.Quotient (PGL(2, ℤ)) (BinaryQuartic ℤ) :=
  Quotient.congrRight fun _ _ ↦ by rw [orbitRel_projGenLinGroup_eq]

@[simp] theorem projectiveOrbitEquiv_mk (f : BinaryQuartic ℤ) :
    projectiveOrbitEquiv ⟦f⟧ = ⟦f⟧ := (rfl)

@[simp] theorem projectiveOrbitEquiv_symm_mk (f : BinaryQuartic ℤ) :
    projectiveOrbitEquiv.symm ⟦f⟧ = ⟦f⟧ := (rfl)

/-- The coefficient of `x^(4-i) y^i` under the twisted action of `diag(1,u)` is
scaled by `u^(i-2)`. Multiplying by `u²` writes the formula with natural powers. -/
theorem sq_mul_mk_diagGL_smul_apply (u : Rˣ) (f : BinaryQuartic R) (i : Fin 5) :
    (u : R) ^ 2 * (ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, u]) • f) i =
      (u : R) ^ i.val * f i := by
  rw [mk_smul, twistedSMul_def, det_diagGL, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  rw [smul_eq_subst, GeneralLinearGroup.coe_diagonal_apply, subst_def]
  fin_cases i <;> simp [eval_def, Matrix.diagonal] <;> ring

/-- The projective action preserves the quadratic invariant. -/
@[simp] theorem invI_smul_projGenLinGroup (g : PGL(2, R)) (f : BinaryQuartic R) :
    invI (g • f) = invI f := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => simp

/-- The projective action preserves the cubic invariant. -/
@[simp] theorem invJ_smul_projGenLinGroup (g : PGL(2, R)) (f : BinaryQuartic R) :
    invJ (g • f) = invJ f := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => simp

/-- The projective action preserves the discriminant. -/
@[simp] theorem disc_smul_projGenLinGroup (g : PGL(2, R)) (f : BinaryQuartic R) :
    disc (g • f) = disc f := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => simp

/-- Projective changes of variables commute with base change of coefficients. -/
@[simp] theorem projGenLinGroup_map_smul_comp (f : BinaryQuartic R) (φ : R →+* S)
    (g : PGL(2, R)) : ProjGenLinGroup.map φ g • (φ ∘ f) = φ ∘ (g • f) := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => simp

/-- Two quartics have the same invariants `I` and `J` if they become projectively equivalent
after an injective change of coefficients. -/
theorem invariants_eq_of_smul_eq {φ : R →+* S}
    (hinj : Function.Injective φ) {f f' : BinaryQuartic R} {g : PGL(2, S)}
    (h : g • (φ ∘ f) = φ ∘ f') : invI f = invI f' ∧ invJ f = invJ f' := by
  constructor
  · apply hinj
    rw [← invI_comp, ← invI_comp, ← h, invI_smul_projGenLinGroup]
  · apply hinj
    rw [← invJ_comp, ← invJ_comp, ← h, invJ_smul_projGenLinGroup]

end TauCeti.BinaryQuartic
