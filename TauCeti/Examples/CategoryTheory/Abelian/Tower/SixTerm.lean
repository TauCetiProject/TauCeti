/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm

/-!
# The six-term sequence of `lim` and `lim¹` for modules

Countable products of modules are exact (`TauCeti.IsReplete.countableAB4Star`, through the
repleteness of `ModuleCat`), so the six-term exact sequence of
`TauCeti.CategoryTheory.Abelian.Tower.SixTerm` applies to every short exact sequence of towers of
modules. We record the instances and two of its consequences there.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace TowerSixTermExamples

universe v u

variable {R : Type u} [Ring R] {S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R)} (hS : S.ShortExact)
include hS

/-- Countable products of modules are exact, so the six-term sequence applies. -/
example : CountableAB4Star (ModuleCat.{v} R) :=
  inferInstance

/-- The six-term sequence of a short exact sequence of towers of modules is exact. -/
example :
    (ComposableArrows.mk₅ (Functor.towerLimMap S.f) (Functor.towerLimMap S.g)
      (Functor.towerLimδ hS) (Functor.towerLimOneMap S.f) (Functor.towerLimOneMap S.g)).Exact :=
  Functor.towerLim_sixTerm_exact hS

/-- `lim` of towers of modules is left exact. -/
example : Mono (Functor.towerLimMap S.f) :=
  Functor.mono_towerLimMap hS

/-- If the first tower has `lim¹ = 0`, then `lim` preserves the epimorphism onto the last one. -/
example (h : IsZero S.X₁.towerLimOne) : Epi (Functor.towerLimMap S.g) :=
  Functor.epi_towerLimMap_of_isZero hS h

end TowerSixTermExamples

end TauCeti
