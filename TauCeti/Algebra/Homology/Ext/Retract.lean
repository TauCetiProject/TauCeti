/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# `Ext` of a retract

If `X` is a retract of `Y`, then `Extⁿ(X, Z)` is a retract of `Extⁿ(Y, Z)`, so it vanishes
whenever `Extⁿ(Y, Z)` does (`CategoryTheory.Retract.subsingleton_ext`). This is the
single-degree, single-target form of the argument behind Mathlib's
`CategoryTheory.Retract.hasProjectiveDimensionLT`; it applies, for instance, to direct summands of
modules whose higher `Ext` into a given module vanishes. Covariantly, `Extⁿ(Z, X)` vanishes
whenever `Extⁿ(Z, Y)` does (`CategoryTheory.Retract.subsingleton_ext_right`).
-/

public section

open CategoryTheory Abelian

universe w v u

namespace CategoryTheory.Retract

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}

/-- `Ext` out of a retract `X` of `Y` vanishes in every degree in which `Ext` out of `Y` does,
since `Extⁿ(X, Z)` is a retract of `Extⁿ(Y, Z)`. -/
theorem subsingleton_ext (h : Retract X Y) (Z : C) (n : ℕ) [Subsingleton (Ext.{w} Y Z n)] :
    Subsingleton (Ext.{w} X Z n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.mk₀_id_comp x, ← h.retract, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero,
    Subsingleton.elim ((Ext.mk₀ h.r).comp x (zero_add n)) 0, Ext.comp_zero]

/-- `Ext` into a retract `X` of `Y` vanishes in every degree in which `Ext` into `Y` does,
the covariant counterpart of `CategoryTheory.Retract.subsingleton_ext`. -/
theorem subsingleton_ext_right (h : Retract X Y) (Z : C) (n : ℕ) [Subsingleton (Ext.{w} Z Y n)] :
    Subsingleton (Ext.{w} Z X n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx : x.comp (Ext.mk₀ h.i) (add_zero n) = 0 := Subsingleton.elim _ _
  calc
    x = (x.comp (Ext.mk₀ h.i) (add_zero n)).comp (Ext.mk₀ h.r) (add_zero n) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h.retract, Ext.comp_mk₀_id]
    _ = 0 := by rw [hx, Ext.zero_comp]

end CategoryTheory.Retract
