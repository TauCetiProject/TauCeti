/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Modules with a finite projective resolution are perfect

A module `M` over a ring `A` with a finite resolution `0 → P_m → ⋯ → P₀ → M → 0` by finitely
generated projective modules, that is, with `TauCeti.Module.IsFPD A M m`, is perfect as a complex
concentrated in one degree. This links the module-theoretic condition with perfectness in the
derived category.

## Main results

* `TauCeti.Module.IsFPD.isPerfect_singleFunctor_obj`: an `m`-fpd module, placed in any degree, is
  a perfect complex.

## References

* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
-/

public section

open CategoryTheory DerivedCategory TauCeti.DerivedDeRham

universe w u

namespace TauCeti.Module

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **Modules of finite projective dimension are perfect.** A module with a resolution of length
at most `m` by finitely generated projective modules, placed in any degree `n`, is a perfect
complex. -/
theorem IsFPD.isPerfect_singleFunctor_obj {M : Type u} [AddCommGroup M] [Module A M] {m : ℕ}
    (h : IsFPD A M m) (n : ℤ) :
    IsPerfect A ((singleFunctor (ModuleCat.{u} A) n).obj (ModuleCat.of A M)) := by
  -- It suffices to treat degree zero.
  suffices h₀ : IsPerfect A ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) from
    (isPerfect_shift_iff _ n).mp <|
      h₀.of_iso (((singleFunctors _).shiftIso n 0 n (add_zero n)).app _).symm
  induction m generalizing M with
  | zero =>
    obtain ⟨_, _⟩ := zero_iff.mp h
    exact ModuleCat.isPerfect_single (ModuleCat.of A M) 0
  | succ m ih =>
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ (IsPerfect A) _
      (LinearMap.shortExact_shortComplexKer hf).singleTriangle_distinguished
      (ih ((succ_iff_ker hf).mp h)) (ModuleCat.isPerfect_single (ModuleCat.of A (Fin k → A)) 0)

end TauCeti.Module
