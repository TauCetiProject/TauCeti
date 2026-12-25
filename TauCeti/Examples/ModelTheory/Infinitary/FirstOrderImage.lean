/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.FirstOrderImage
import TauCeti.Examples.ModelTheory.ModelExistence.FragmentType
import TauCeti.Examples.ModelTheory.RelationalConfiguration.AnalyticPC

/-!
# Regression examples: the first-order image fragment

These examples exercise the first-order image `Fragment.firstOrder L`, the images of finitary
formulas in `L_{ω₁ω}`, from a downstream module, through public statements only:

* it contains every atomic formula and `⊥` at every arity, but not the countable disjunction
  `⋁ₖ ⊥`, which is the image of no finitary formula although its only component `⊥` belongs;
* membership is syntactic: for a unary relation symbol `R`, the countable conjunction `⋀ₖ R(x₀)`
  has the same realization as `R(x₀)`, which belongs, but is not itself a member;
* over a language with uncountably many relation symbols the first-order image is uncountable, so
  the countable language assumed by `Fragment.firstOrder_countable` cannot be dropped. The
  language `AnalyticPCExample.realPredicates`, with a unary relation symbol for every real
  number, is an instance.
-/

universe u v w

open FirstOrder FirstOrder.Language

namespace TauCeti.FirstOrderImageExample

open Fragment BoundedFormulaInf UniversalRelationExample

variable {L : Language.{u, v}} {n : ℕ}

/-! ### Atomic formulas, `⊥` and `⋁ₖ ⊥` -/

-- Every atomic formula belongs to the first-order image.
example {φ : L.BoundedFormulaω Empty n} (hφ : φ.IsAtomic) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ firstOrder L :=
  formationClosed_firstOrder.atomic_mem hφ

-- `⊥` belongs to the first-order image at every arity, but `⋁ₖ ⊥`, all of whose components are
-- `⊥`, does not.
example : (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ firstOrder L ∧
    (⟨n, .iSup fun _ => ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∉ firstOrder L :=
  ⟨formationClosed_firstOrder.bot_mem n, iSup_notMem_firstOrder _⟩

/-! ### Membership is syntactic -/

variable (R : L.Relations 1)

-- The countable conjunction `⋀ₖ R(x₀)` holds of a tuple exactly when `R(x₀)` does.
example {M : Type w} [L.Structure M] (a : Fin 1 → M) :
    (iInf fun _ : ℕ => relAtom R : L.BoundedFormulaω Empty 1).Realize Empty.elim a ↔
      (relAtom R).Realize Empty.elim a := by
  rw [realize_iInf, forall_const]

-- `R(x₀)` belongs to the first-order image, and `⋀ₖ R(x₀)` does not.
example :
    (⟨1, relAtom R⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ firstOrder L ∧
      (⟨1, iInf fun _ => relAtom R⟩ : Σ n, L.BoundedFormulaω Empty n) ∉ firstOrder L :=
  ⟨formationClosed_firstOrder.atomic_mem (isAtomic_relAtom R), iInf_notMem_firstOrder _⟩

/-! ### Uncountably many relation symbols -/

-- Over a language with uncountably many relation symbols the first-order image is uncountable:
-- it is a formation-closed fragment, which contains an atomic formula for each relation symbol.
example [Uncountable (Σ l, L.Relations l)] :
    ¬(firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)).Countable :=
  fun h => not_countable (α := Σ l, L.Relations l)
    (formationClosed_firstOrder.countable_relations h)

-- The language `AnalyticPCExample.realPredicates`, with a unary relation symbol for every real
-- number, is an instance.
example : ¬(firstOrder AnalyticPCExample.realPredicates :
    Set (Σ n, AnalyticPCExample.realPredicates.BoundedFormulaω Empty n)).Countable :=
  fun h => AnalyticPCExample.not_countable_relations
    (formationClosed_firstOrder.countable_relations h)

end TauCeti.FirstOrderImageExample
