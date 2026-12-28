/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import TauCeti.SetTheory.Descriptive.EZero

/-!
# Examples of countable Borel equivalence relations

On Cantor space, equality and `E₀` are countable Borel equivalence relations, and only `E₀` is
aperiodic. The universal relation has measurable graph and is aperiodic, but its single class is
uncountable, so it is not a countable Borel equivalence relation. On the real line, the orbits of
translation by the integers form a countable Borel equivalence relation.
-/

open Set TauCeti

example : (⊥ : Setoid (ℕ → Bool)).IsCBER ∧ ¬ (⊥ : Setoid (ℕ → Bool)).IsAperiodic :=
  ⟨Setoid.isCBER_bot, Setoid.not_isAperiodic_bot⟩

example : eZero.IsCBER ∧ eZero.IsAperiodic :=
  ⟨isCBER_eZero, isAperiodic_eZero⟩

-- The graph of the universal relation on Cantor space is measurable and its class is infinite;
-- only countability of the class fails.
example : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | (⊤ : Setoid (ℕ → Bool)) p.1 p.2} ∧
    (⊤ : Setoid (ℕ → Bool)).IsAperiodic ∧ ¬ (⊤ : Setoid (ℕ → Bool)).IsCBER := by
  refine ⟨by simp [Setoid.top_def], Setoid.isAperiodic_iff.2 fun x => ?_, ?_⟩
  · simpa [Setoid.top_def] using infinite_univ
  · rw [Setoid.isCBER_top_iff, ← Cardinal.mk_le_aleph0_iff, not_le]
    simpa using Cardinal.aleph0_lt_continuum

-- Translation of the real line by the integers.
example : (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) ℝ).IsCBER :=
  AddAction.isCBER_orbitRel fun g => measurable_const_add (g : ℝ)
