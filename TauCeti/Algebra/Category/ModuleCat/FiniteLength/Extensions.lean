/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.RingTheory.Length

/-!
# Finite-length modules form a Serre class

Finite length passes to submodules and quotients. The length bound for an exact
pair gives closure under extensions. In particular, a finite flag
of finite-length modules has finite length.
-/

public section

namespace ModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

instance : (isFiniteLength.{u} R).IsSerreClass where
  prop_of_epi p hp h := by
    rw [isFiniteLength_iff] at h ⊢
    exact h.of_surjective ((ModuleCat.epi_iff_surjective p).mp hp)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [isFiniteLength_iff, ← Module.length_ne_top_iff] at h₁ h₃ ⊢
    exact TauCeti.length_ne_top_of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) h₁ h₃

end ModuleCat
