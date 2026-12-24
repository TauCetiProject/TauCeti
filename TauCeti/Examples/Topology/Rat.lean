/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Instances.Rat.Copies

/-!
# Regression examples: copies of the rationals

These examples check that the recognition theorems for copies of `ℚ` apply to concrete spaces:

* the square `ℚ × ℚ`;
* the rationals in the unit interval, `ℚ ∩ [0, 1]`, which is the closure in `ℚ` of an open interval;
* the countable dense subset `ℚ ∪ {√2}` of `ℝ`, through a strictly monotone homeomorphism;
* the natural numbers embed in `ℚ`;
* without a perfect factor the conclusion fails: `ℕ × ℕ` is not a copy of `ℚ`.
-/

open Set

-- The square of `ℚ` is a copy of `ℚ`.
example : Nonempty (ℚ × ℚ ≃ₜ ℚ) :=
  TauCeti.nonempty_homeomorph_rat_prod_iff.2 (Or.inl inferInstance)

-- The rationals in the unit interval form a copy of `ℚ`.
example : Nonempty (Icc (0 : ℚ) 1 ≃ₜ ℚ) := by
  refine (TauCeti.nonempty_homeomorph_rat_iff_of_metrizableSpace _).2
    ⟨⟨0, by simp⟩, (Icc (0 : ℚ) 1).to_countable, ?_⟩
  rw [← closure_Ioo zero_ne_one]
  exact isOpen_Ioo.perfect_closure.preperfect

-- Adding `√2` to the rationals in `ℝ` gives an ordered copy of `ℚ`.
example : ∃ e : (insert √2 (range ((↑) : ℚ → ℝ)) : Set ℝ) ≃ₜ ℚ, StrictMono e :=
  (Rat.denseRange_cast.mono (subset_insert _ _)).exists_strictMono_homeomorph_rat
    ((countable_range _).insert _)

-- The natural numbers embed in `ℚ`.
example : ∃ f : ℕ → ℚ, Topology.IsEmbedding f :=
  (TauCeti.exists_isEmbedding_rat_iff ℕ).2 ⟨inferInstance, inferInstance⟩

-- Without a perfect factor it fails: `ℕ × ℕ` is discrete.
example : IsEmpty (ℕ × ℕ ≃ₜ ℚ) := by
  rw [← not_nonempty_iff, TauCeti.nonempty_homeomorph_rat_prod_iff]
  rintro (h | h) <;>
    exact (PerfectSpace.not_isolated 0).ne
      ((isOpen_singleton_iff_punctured_nhds (0 : ℕ)).1 (isOpen_discrete _))
