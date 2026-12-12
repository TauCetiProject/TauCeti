/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Ultraproducts

/-!
# Łoś's theorem at chosen representatives

Mathlib's `FirstOrder.Language.Ultraproduct.realize_formula_cast` reads a formula in an
ultraproduct on an assignment given by families. This file reads it on an assignment that mixes
elements of the ultraproduct, read at their chosen representatives `Quotient.out`, with
families: the formula holds when it holds at almost every index
(`FirstOrder.Language.Ultraproduct.realize_sum_elim_iff`). This is the form used to keep the
parameters of a type fixed while its variables vary over families.
-/

public section

open Filter

namespace FirstOrder.Language.Ultraproduct

variable {L : Language} {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
  {U : Ultrafilter ι}

/-- Łoś's theorem for a formula whose parameters `a` are given in the ultraproduct and whose
variables are given by families: it holds when it holds at almost every index, at the chosen
representatives of the parameters. -/
theorem realize_sum_elim_iff [∀ i, Nonempty (M i)] {α β : Type*}
    (a : α → (U : Filter ι).Product M) (ψ : L.Formula (α ⊕ β)) (y : β → ∀ i, M i) :
    ψ.Realize (Sum.elim a fun b => (y b : (U : Filter ι).Product M)) ↔
      ∀ᶠ i in (U : Filter ι), ψ.Realize (Sum.elim (fun j => (a j).out i) fun b => y b i) := by
  refine Iff.trans (iff_of_eq ?_) ((realize_formula_cast ψ (Sum.elim (fun j => (a j).out) y)).trans
    (Filter.eventually_congr (Eventually.of_forall fun i => iff_of_eq ?_)))
  · congr 1
    funext j
    rcases j with j | j
    · exact (Quotient.out_eq (a j)).symm
    · rfl
  · congr 1
    funext j
    rcases j with j | j <;> rfl

end FirstOrder.Language.Ultraproduct
