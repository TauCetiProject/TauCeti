/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.Modular.Relations
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Integral words for a systolic witness

For `p = 3r + x`, where `x = 1` or `x = 2`, the matrix

`!![1 + x*p, 3*p; p*x*(2*r+1), 1 + 2*p^2 - x*p]`

has determinant one, belongs to the principal congruence subgroup of level `|p|`, and has
trace `2*p^2 + 2`. Its two exact factorizations in the upper and lower unipotent generators
allow one to evaluate it in deformations of the modular group. This is needed to distinguish
large-trace congruence elements that survive filling cusps from products of peripheral elements
that become trivial after filling. No claim about survival follows from the integral trace
alone.

The construction is a replacement for the peripheral word in the proof of Lemma 5 of
B. Bakker and J. Tsimerman, *p-torsion monodromy representations of elliptic curves over
geometric function fields*, Annals of Mathematics 184 (2016), 709–744. The factorizations and
matrix identities below are direct computations.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.ModularGroup

/-- The congruence matrix with trace `2*p^2 + 2`, for `p = 3*r + x` and `x ∈ {1, 2}`.
The lower-left entry is written without integer division. -/
def systolicWitness (r x : ℤ) (hx : x = 1 ∨ x = 2) : SL(2, ℤ) :=
  ⟨!![1 + x * (3 * r + x), 3 * (3 * r + x);
      (3 * r + x) * x * (2 * r + 1), 1 + 2 * (3 * r + x) ^ 2 - x * (3 * r + x)], by
    rcases hx with rfl | rfl <;> simp [Matrix.det_fin_two] <;> ring⟩

/-- The entries of the witness, with `p = 3*r + x`. -/
theorem coe_systolicWitness (r x : ℤ) (hx : x = 1 ∨ x = 2) :
    (systolicWitness r x hx : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 + x * (3 * r + x), 3 * (3 * r + x);
        (3 * r + x) * x * (2 * r + 1), 1 + 2 * (3 * r + x) ^ 2 - x * (3 * r + x)] :=
  (rfl)

/-- The integral trace of the witness. -/
@[simp]
theorem trace_systolicWitness (r x : ℤ) (hx : x = 1 ∨ x = 2) :
    (systolicWitness r x hx : Matrix (Fin 2) (Fin 2) ℤ).trace =
      2 * (3 * r + x) ^ 2 + 2 := by
  rw [coe_systolicWitness, Matrix.trace_fin_two_of]
  ring

/-- Reduction of the witness modulo `|3*r + x|` is the identity. -/
theorem systolicWitness_mem_Gamma (r x : ℤ) (hx : x = 1 ∨ x = 2) :
    systolicWitness r x hx ∈ CongruenceSubgroup.Gamma (3 * r + x).natAbs := by
  have hp : ((3 * r + x : ℤ) : ZMod (3 * r + x).natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * r + x) _).2 (by simp)
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [systolicWitness, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  generalize 3 * r + x = p at *
  simp [hp]

/-- The word for the residue class `p = 3*r + 1`. -/
theorem systolicWitness_one_eq (r : ℤ) :
    systolicWitness r 1 (Or.inl rfl) =
      -(tPrime ^ (2 * r) * _root_.ModularGroup.T ^ (3 : ℤ) * tPrime ^ (-r - 1) *
        _root_.ModularGroup.T ^ (3 : ℤ)) := by
  apply Subtype.ext
  simp only [coe_systolicWitness, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul,
    tPrime_eq_transvection, SpecialLinearGroup.transvection_zpow,
    SpecialLinearGroup.transvection_coe, _root_.ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> ring

/-- The word for the residue class `p = 3*r + 2`. -/
theorem systolicWitness_two_eq (r : ℤ) :
    systolicWitness r 2 (Or.inr rfl) =
      tPrime ^ (2 * r + 1) * _root_.ModularGroup.T ^ (-3 : ℤ) * tPrime ^ (-r - 1) *
        _root_.ModularGroup.T * tPrime * _root_.ModularGroup.T := by
  apply Subtype.ext
  simp only [coe_systolicWitness, SpecialLinearGroup.coe_mul, tPrime_eq_transvection,
    SpecialLinearGroup.transvection_zpow,
    SpecialLinearGroup.transvection_coe,
    _root_.ModularGroup.coe_T_zpow, _root_.ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> ring

end TauCeti.ModularGroup
