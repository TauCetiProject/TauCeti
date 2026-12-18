/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Center-linearity of discrete modules

The center of an algebra acts on morphisms of discrete modules by central multiplication.
On `Ext` the same scalar acts by pushforward along central multiplication on the target.
Use `attribute [local instance] TauCeti.instLinearCenterDiscreteModules` to enable this
structure without installing scalar restrictions on all modules via `ModuleCat.Algebra`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe v w

attribute [local instance] ModuleCat.Algebra.instLinear

/-- The center-linear structure on discrete modules, using the canonical center algebra. -/
noncomputable local instance instLinearCenterDiscreteModules
    {R : Type*} [CommSemiring R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A] :
    Linear (Subalgebra.center R A) (discreteModules.{v} A).FullSubcategory :=
  Linear.fullSubcategory _

/-- A central scalar times the identity is the endomorphism given by central multiplication. -/
theorem center_smul_id_eq_homMk_smulLeft
    {R : Type*} [CommSemiring R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A]
    (z : Subalgebra.center R A) (M : (discreteModules.{v} A).FullSubcategory) :
    z • 𝟙 M = ObjectProperty.homMk
      (ModuleCat.ofHom (Module.End.smulLeft (z : A) z.property)) := by
  apply ObjectProperty.hom_ext
  ext m
  -- The restricted ModuleCat action uses the center's structure map, namely inclusion into A.
  change (z : A) • m = Module.End.smulLeft (z : A) z.property m
  exact (Module.End.smulLeft_apply (z : A) z.property m).symm

/-- Central scaling on Ext is pushforward along central multiplication on the target. -/
theorem center_smul_ext_eq_comp_mk₀
    {R : Type*} [CommSemiring R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A]
    [HasExt.{w} (discreteModules.{v} A).FullSubcategory] (z : Subalgebra.center R A)
    {M N : (discreteModules.{v} A).FullSubcategory} {n : ℕ} (e : Ext.{w} M N n) :
    z • e = e.comp (Ext.mk₀ (ObjectProperty.homMk
      (ModuleCat.ofHom (Module.End.smulLeft (z : A) z.property)))) (add_zero n) := by
  rw [Ext.smul_eq_comp_mk₀, center_smul_id_eq_homMk_smulLeft]

end TauCeti
