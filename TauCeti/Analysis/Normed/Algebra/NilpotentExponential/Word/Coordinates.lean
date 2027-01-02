/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Exponential coordinates and products of powers

The exponential and logarithm are inverse maps between the Lie algebra and the
group. In a faithful representation, a product of powers at time `n` is the
value of the word polynomial at `n`.
-/

public section

open Polynomial IsNilpotent TauCeti.ExpWord

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- Exponential coordinates for a Lie algebra of nilpotent generators. -/
structure ExpCoordinates (U R : Type*) [Group U] [TopologicalSpace U]
    [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R] where
  /-- The Lie subalgebra of infinitesimal generators. -/
  lie : LieSubalgebra ℝ R
  isNilpotent : ∀ x ∈ lie, IsNilpotent x
  norm_one_le : ‖(1 : R)‖ ≤ 1
  /-- The faithful representation in the ambient algebra. -/
  rep : U →* R
  rep_injective : Function.Injective rep
  /-- The group element at time one of the exponential path. -/
  exp : lie.toSubmodule → U
  continuous_exp : Continuous exp
  rep_exp : ∀ x : lie.toSubmodule, rep (exp x) = IsNilpotent.exp x.val
  /-- A generator whose exponential is the given group element. -/
  log : U → lie.toSubmodule
  continuous_log : Continuous log
  exp_log : ∀ u, exp (log u) = u

attribute [simp] ExpCoordinates.exp_log ExpCoordinates.rep_exp

end TauCeti

namespace TauCeti.ExpCoordinates

variable {U R : Type*} [Group U] [TopologicalSpace U]
  [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  (c : ExpCoordinates U R)

theorem exp_injective : Function.Injective c.exp := by
  intro x y h
  have he := congrArg c.rep h
  rw [c.rep_exp, c.rep_exp] at he
  exact Subtype.ext <| (IsNilpotent.log_exp (c.isNilpotent _ x.property)).symm.trans
    ((congrArg IsNilpotent.log he).trans (IsNilpotent.log_exp (c.isNilpotent _ y.property)))

@[simp] theorem log_exp (x : c.lie.toSubmodule) : c.log (c.exp x) = x :=
  c.exp_injective (c.exp_log _)

@[simp] theorem exp_zero : c.exp 0 = 1 := by
  apply c.rep_injective
  rw [c.rep_exp, map_one]
  exact IsNilpotent.exp_zero

/-- The logarithm in these coordinates agrees with the finite logarithm of the image. -/
@[simp] theorem coe_log (u : U) : (c.log u).val = IsNilpotent.log (c.rep u) := by
  have h := c.rep_exp (c.log u)
  rw [c.exp_log] at h
  rw [h, IsNilpotent.log_exp (c.isNilpotent _ (c.log u).property)]

@[simp] theorem log_one : c.log 1 = 0 := by
  rw [← c.exp_zero, c.log_exp]

/-- An exponential at a natural multiple of a generator equals the
corresponding power of the exponential. -/
theorem exp_natCast_smul (x : c.lie.toSubmodule) (n : ℕ) : c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  apply c.rep_injective
  rw [map_pow, c.rep_exp, c.rep_exp, Submodule.coe_smul_of_tower]
  exact IsNilpotent.exp_natCast_smul ℝ (c.isNilpotent _ x.property) n

/-- Evaluate each factor at time `n` and multiply in list order. -/
noncomputable def powerProduct (n : ℕ) (l : List c.lie.toSubmodule) : U :=
  (l.map fun x ↦ c.exp x ^ n).prod

theorem powerProduct_def (n : ℕ) (l : List c.lie.toSubmodule) :
    c.powerProduct n l = (l.map fun x ↦ c.exp x ^ n).prod := (rfl)

@[simp] theorem powerProduct_nil (n : ℕ) : c.powerProduct n [] = 1 := (rfl)

@[simp] theorem powerProduct_cons (n : ℕ) (x : c.lie.toSubmodule) (l : List c.lie.toSubmodule) :
    c.powerProduct n (x :: l) = c.exp x ^ n * c.powerProduct n l := (rfl)

theorem rep_powerProduct (n : ℕ) (l : List c.lie.toSubmodule) :
    c.rep (c.powerProduct n l) = evalAlgebraMapRingHom R (n : ℝ) (word l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [powerProduct_cons, word_cons, map_mul, ih, ← c.exp_natCast_smul, c.rep_exp]
    rw [map_mul,
      evalAlgebraMapRingHom_apply R (n : ℝ) (expPath (x : R)),
      eval_expPath_algebraMap (c.isNilpotent _ x.property), Submodule.coe_smul]

theorem powerProduct_eq_of_word_eq {l m : List c.lie.toSubmodule} (he : word l = word m) (n : ℕ) :
    c.powerProduct n l = c.powerProduct n m := by
  apply c.rep_injective
  rw [c.rep_powerProduct, c.rep_powerProduct, he]

@[simp] theorem powerProduct_append (n : ℕ) (l m : List c.lie.toSubmodule) :
    c.powerProduct n (l ++ m) = c.powerProduct n l * c.powerProduct n m := by
  simp [powerProduct_def]

@[simp] theorem powerProduct_reverseNeg (n : ℕ) (l : List c.lie.toSubmodule) :
    c.powerProduct n (reverseNeg l) = (c.powerProduct n l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply c.rep_injective
  rw [map_mul, c.rep_powerProduct, c.rep_powerProduct, ← map_mul,
    word_mul_reverseNeg c.isNilpotent, map_one, map_one]

end TauCeti.ExpCoordinates
