/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Projective
public import TauCeti.GroupTheory.GroupAction.Orbit.Mass
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card

/-!
# Stabilizer weights of integral binary quartics

Ordinary integral changes of variables and projective changes give the same orbits.
The scalar kernel `{±1}` doubles the matrix stabilizer order, so Bhargava and Shankar's
weight `1/r` for an orbit with matrix stabilizer of order `2r` is the projective weight.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015),
  §2.1, equation (8), and §2.6, equation (32).
-/

public section

open Matrix MulAction MulAction.orbitRel.Quotient
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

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

/-- The integral matrix stabilizer has twice the order of the projective stabilizer.
For infinite stabilizers both natural cardinalities are zero. -/
theorem natCard_stabilizer_eq_two_mul (f : BinaryQuartic ℤ) :
    Nat.card (stabilizer (GL (Fin 2) ℤ) f) = 2 * Nat.card (stabilizer (PGL(2, ℤ)) f) := by
  rw [card_stabilizer_eq_card_ker_mul_card_stabilizer ProjGenLinGroup.mk
    ProjGenLinGroup.mk_surjective f (fun g ↦ mk_smul_eq_smul g f), ProjGenLinGroup.card_ker_mk_int]

/-- The projective weight of an integral quartic is twice its matrix weight. -/
theorem two_mul_stabilizerWeight (f : BinaryQuartic ℤ) :
    2 * stabilizerWeight (⟦f⟧ : orbitRel.Quotient (GL (Fin 2) ℤ) (BinaryQuartic ℤ)) =
      stabilizerWeight (⟦f⟧ : orbitRel.Quotient (PGL(2, ℤ)) (BinaryQuartic ℤ)) := by
  have := Nat.finite_of_card_ne_zero
    ((ProjGenLinGroup.card_ker_mk_int (n := Fin 2)).trans_ne two_ne_zero)
  simpa only [ProjGenLinGroup.card_ker_mk_int, Nat.cast_ofNat] using
    natCard_ker_mul_stabilizerWeight ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective f
      (fun g ↦ mk_smul_eq_smul g f)

end TauCeti.BinaryQuartic
