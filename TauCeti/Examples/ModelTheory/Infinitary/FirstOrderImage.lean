/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.FirstOrderImage
import Mathlib.Analysis.Real.Cardinality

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
  language with a unary relation symbol for every real number is an instance.
-/

universe u v w

open FirstOrder FirstOrder.Language

namespace TauCeti.FirstOrderImageExample

open Fragment BoundedFormulaInf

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
    (iInf fun _ : ℕ => rel R ![Term.var (Sum.inr 0)] : L.BoundedFormulaω Empty 1).Realize
        Empty.elim a ↔
      (rel R ![Term.var (Sum.inr 0)] : L.BoundedFormulaω Empty 1).Realize Empty.elim a := by
  rw [realize_iInf, forall_const]

-- `R(x₀)` belongs to the first-order image, and `⋀ₖ R(x₀)` does not.
example :
    (⟨1, rel R ![Term.var (Sum.inr 0)]⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ firstOrder L ∧
      (⟨1, iInf fun _ => rel R ![Term.var (Sum.inr 0)]⟩ : Σ n, L.BoundedFormulaω Empty n) ∉
        firstOrder L :=
  ⟨formationClosed_firstOrder.atomic_mem (.rel _ _), iInf_notMem_firstOrder _⟩

/-! ### Uncountably many relation symbols -/

-- Over a language with uncountably many relation symbols the first-order image is uncountable:
-- it is a formation-closed fragment, which contains an atomic formula for each relation symbol.
example [Uncountable (Σ l, L.Relations l)] :
    ¬(firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)).Countable :=
  fun h => not_countable (α := Σ l, L.Relations l)
    (formationClosed_firstOrder.countable_relations h)

-- The language with a unary relation symbol for every real number is an instance.
example :
    let L : Language := ⟨fun _ => Empty, fun _ => ℝ⟩
    ¬(firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)).Countable := by
  intro L h
  have := formationClosed_firstOrder.countable_relations h
  exact not_countable (α := ℝ) (sigma_mk_injective (β := L.Relations) (i := 1)).countable

end TauCeti.FirstOrderImageExample
