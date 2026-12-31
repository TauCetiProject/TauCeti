/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic

/-!
# Extensions of finite-length modules

Additivity of length in short exact sequences makes `ModuleCat.isFiniteLength`
closed under extensions. In particular, a finite flag of finite-length modules
has finite length.
-/

public section

namespace ModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

instance : (isFiniteLength.{u} R).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [isFiniteLength_iff, ← Module.length_ne_top_iff] at h₁ h₃ ⊢
    rw [Module.length_eq_add_of_exact S.f.hom S.g.hom hS.moduleCat_injective_f
      hS.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)]
    exact WithTop.add_ne_top.mpr ⟨h₁, h₃⟩

end ModuleCat
