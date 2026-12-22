/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Center.Linear

/-!
# The action of the centre on Ext

In an abelian category, the scalar action of the centre on Ext can be computed by pullback
in the first variable or pushforward in the second. When a central endomorphism acts by
scalars on the two objects, their difference annihilates every extension class. This gives
vanishing when the difference is a unit, even over rings with zero divisors.

For the application to smooth representations see J. Bernstein, *Second adjointness for
representations of reductive p-adic groups* (1987), §1.8, p. 8.
-/

public section

universe w

namespace CategoryTheory.CatCenter

open Abelian

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X Y : C} {n : ℕ}

/-- Pulling back along a central endomorphism gives the action of the centre on Ext. -/
@[simp] theorem mk₀_app_comp (z : CatCenter C) (x : Ext.{w} X Y n) :
    (Ext.mk₀ (z.app X)).comp x (zero_add n) = z • x := by
  simpa only [smul_eq, Category.id_comp] using Ext.mk₀_smul_id_comp z x

/-- Pushing forward along a central endomorphism gives the same action on Ext. -/
@[simp] theorem comp_mk₀_app (z : CatCenter C) (x : Ext.{w} X Y n) :
    x.comp (Ext.mk₀ (z.app Y)) (add_zero n) = z • x := by
  simpa only [smul_eq, Category.id_comp] using (x.smul_eq_comp_mk₀ z).symm

variable {R : Type*} [Ring R] [Linear R C] {a b : R}

/-- If a central endomorphism acts by scalars on two objects, the difference of the
scalars kills all extension classes between them. -/
theorem sub_smul_ext_eq_zero (z : CatCenter C) (hX : z.app X = a • 𝟙 X)
    (hY : z.app Y = b • 𝟙 Y) (x : Ext.{w} X Y n) : (a - b) • x = 0 := by
  have h := (z.mk₀_app_comp x).trans (z.comp_mk₀_app x).symm
  rw [hX, hY, Ext.mk₀_smul_id_comp, ← Ext.smul_eq_comp_mk₀] at h
  rw [sub_smul, h, sub_self]

/-- Central scalars differing by a unit force Ext to vanish in every degree, including zero. -/
theorem subsingleton_ext_of_isUnit_sub (z : CatCenter C) (hX : z.app X = a • 𝟙 X)
    (hY : z.app Y = b • 𝟙 Y) (hab : IsUnit (a - b)) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) :=
  subsingleton_of_forall_eq 0 fun x ↦ hab.smul_eq_zero.mp (z.sub_smul_ext_eq_zero hX hY x)

end CategoryTheory.CatCenter
