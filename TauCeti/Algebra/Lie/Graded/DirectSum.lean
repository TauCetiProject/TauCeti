/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lie rings from homogeneous brackets

Extend a biadditive pairing to a direct sum with an arbitrary rule for combining degrees.
This accommodates both addition of valuation weights and the shifted sum for the lower
p-series. The induction argument follows the lower p-series graded Lie ring construction.
-/

public section

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*}

open DirectSum

namespace TauCeti.DirectSum

variable [∀ i, AddCommMonoid (M i)]

/-- Extend a family of homogeneous brackets by additivity in each variable. -/
def bracketOfGraded (d : ι → ι → ι) (b : ∀ i j, M i →+ M j →+ M (d i j)) :
    (⨁ i, M i) →+ (⨁ i, M i) →+ ⨁ i, M i :=
  toAddMonoid fun i => (toAddMonoid fun j => ((b i j).compr₂ (of M (d i j))).flip).flip

@[simp]
theorem bracketOfGraded_of_of (d : ι → ι → ι) (b : ∀ i j, M i →+ M j →+ M (d i j))
    {i j : ι} (x : M i) (y : M j) :
    bracketOfGraded d b (of M i x) (of M j y) = of M (d i j) (b i j x y) := by
  simp [bracketOfGraded]

end TauCeti.DirectSum

namespace AddMonoidHom

section

variable [∀ i, AddCommMonoid (M i)]
  (B : (⨁ i, M i) →+ (⨁ i, M i) →+ ⨁ i, M i)
  (jac : ∀ i j k (a : M i) (b : M j) (c : M k),
    B (B (of M i a) (of M j b)) (of M k c) + B (B (of M j b) (of M k c)) (of M i a) +
      B (B (of M k c) (of M i a)) (of M j b) = 0)

include jac in
/-- To prove the Jacobi identity for a biadditive operation on a direct sum, it suffices
to check it on triples of homogeneous elements. -/
theorem jacobi_of_homogeneous (x y z : ⨁ i, M i) :
    B (B x y) z + B (B y z) x + B (B z x) y = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, _root_.zero_apply, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, _root_.add_apply] at *
    rw [add_add_add_comm (B _ _), add_add_add_comm, hx, hx', add_zero]
  | of r a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero, _root_.zero_apply, add_zero]
    | add y y' hy hy' =>
      simp only [map_add, _root_.add_apply] at *
      rw [add_add_add_comm (B _ _), add_add_add_comm, hy, hy', add_zero]
    | of s b =>
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero, _root_.zero_apply, add_zero]
      | add z z' hz hz' =>
        simp only [map_add, _root_.add_apply] at *
        rw [add_add_add_comm (B _ _), add_add_add_comm, hz, hz', add_zero]
      | of t c =>
        exact jac r s t a b c

end

variable [∀ i, AddCommGroup (M i)] (B : (⨁ i, M i) →+ (⨁ i, M i) →+ ⨁ i, M i)

/-- A skew biadditive bracket defines a Lie ring if it is alternating on each summand
and satisfies Jacobi on triples of homogeneous elements. -/
@[expose, instance_reducible]
def lieRingOfHomogeneous (flip : B.flip = -B)
    (alt : ∀ i (a : M i), B (of M i a) (of M i a) = 0)
    (hjac : ∀ i j k (a : M i) (b : M j) (c : M k),
      B (B (of M i a) (of M j b)) (of M k c) + B (B (of M j b) (of M k c)) (of M i a) +
        B (B (of M k c) (of M i a)) (of M j b) = 0) : LieRing (⨁ i, M i) where
  bracket x y := B x y
  add_lie x y z := by simp only [map_add, _root_.add_apply]
  lie_add x y z := map_add (B x) y z
  lie_self x := by
    -- Expose the new bracket as B so induction gives hypotheses about B itself.
    change B x x = 0
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of i a => exact alt i a
    | add x y hx hy =>
      simp only [map_add, _root_.add_apply, hx, hy, zero_add, add_zero]
      rw [← AddMonoidHom.flip_apply B x y, flip,
        _root_.neg_apply B, _root_.neg_apply, add_neg_cancel]
  leibniz_lie x y z := by
    have swap (a b) : B b a = -B a b := by
      rw [← AddMonoidHom.flip_apply, flip,
        _root_.neg_apply B, _root_.neg_apply]
    -- Expose both nested brackets as B so swap applies to the inner and outer operations.
    change B x (B y z) = B (B x y) z + B y (B x z)
    rw [swap (B y z) x, swap (B x z) y, swap z x,
      map_neg, _root_.neg_apply]
    linear_combination (norm := abel) -B.jacobi_of_homogeneous hjac x y z

end AddMonoidHom
