/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.ModelTheory.Saturation.Order

/-!
# Regression examples: saturation of linear orders

`(ℕ, ≤)` is not `ℵ₀`-saturated, while a finite order is saturated at every cardinal. Over the
countable set `ℕ`, the type `{n < x : n ∈ ℕ}` is not realized in `ℚ` or `ℝ`, so neither is
`ℵ₁`-saturated.
-/

open Cardinal FirstOrder FirstOrder.Language

example : letI := orderStructure ℕ; ¬ Language.order.IsSaturated (ℵ₀ : Cardinal.{0}) ℕ :=
  not_isSaturated_aleph0_nat

example (κ : Cardinal.{0}) : letI := orderStructure (Fin 3); Language.order.IsSaturated κ (Fin 3) :=
  letI := orderStructure (Fin 3)
  isSaturated_of_finite

example : letI := orderStructure ℚ; ¬ Language.order.IsSaturated (aleph.{0} 1) ℚ :=
  not_isSaturated_aleph_one_of_isCofinal_of_countable (S := Set.range ((↑) : ℕ → ℚ))
    (fun y => let ⟨n, hn⟩ := exists_nat_ge y; ⟨n, ⟨n, rfl⟩, hn⟩) (Set.countable_range _)

example : letI := orderStructure ℝ; ¬ Language.order.IsSaturated (aleph.{0} 1) ℝ :=
  not_isSaturated_aleph_one_of_isCofinal_of_countable (S := Set.range ((↑) : ℕ → ℝ))
    (fun y => let ⟨n, hn⟩ := exists_nat_ge y; ⟨n, ⟨n, rfl⟩, hn⟩) (Set.countable_range _)
