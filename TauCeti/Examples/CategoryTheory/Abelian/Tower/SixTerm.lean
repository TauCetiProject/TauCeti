/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Tower.SixTerm

/-!
# The six-term sequence of `lim` and `lim¹` for modules

Countable products of modules are exact (`TauCeti.IsReplete.countableAB4Star`, through the
repleteness of `ModuleCat`), so the six-term exact sequence of
`TauCeti.CategoryTheory.Abelian.Tower.SixTerm` applies to every short exact sequence of towers of
modules. We record the instance, the sequence, and the identification of its connecting morphism
with the concrete connecting map `TauCeti.ModuleTower.connecting` here.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace TowerSixTermExamples

universe v u

variable {R : Type u} [Ring R] {S : ShortComplex (ModuleTower.{v} R)} (hS : S.ShortExact)
include hS

/-- Countable products of modules are exact, so the six-term sequence applies. -/
example : CountableAB4Star (ModuleCat.{v} R) :=
  inferInstance

/-- The six-term sequence of a short exact sequence of towers of modules is exact. -/
example :
    (ComposableArrows.mk₅ (Functor.towerLimMap S.f) (Functor.towerLimMap S.g) hS.towerLimδ
      (Functor.towerLimOneMap S.f) (Functor.towerLimOneMap S.g)).Exact :=
  hS.towerLim_sixTerm_exact

/-- The categorical connecting morphism `lim F₃ ⟶ lim¹ F₁` is the concrete connecting map
`ModuleTower.connecting`, through `ModuleTower.towerLimIso` and `ModuleTower.towerLimOneIso`. -/
example (hf : ∀ n, Function.Injective (S.f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (S.f.app (op n)).hom (S.g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (S.g.app (op n)).hom) :
    hS.towerLimδ ≫ S.X₁.towerLimOneIso.hom =
      S.X₃.towerLimIso.hom ≫ ModuleCat.ofHom (ModuleTower.connecting S.f S.g hf hfg hg) :=
  ModuleTower.towerLimδ_comp_towerLimOneIso_hom hS hf hfg hg

end TowerSixTermExamples

end TauCeti
