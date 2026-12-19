/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.SetTheory.Descriptive.InvariantSeparation

/-!
# Regression examples: invariant independent supersets

For `E = F` the relation `F ∖ E` is empty, so every set is independent for it, and `univ` is an
`E`-invariant Borel superset of any set. With `E` equality and `F` the full relation on `ℝ`, the
sets independent for `F ∖ E` are the subsingletons, and the theorem puts `{0}` inside a Borel
subsingleton.
-/

open MeasureTheory

-- For `E = F`, `univ` is an invariant Borel set independent for the empty relation `F ∖ E`.
example {X : Type*} [MeasurableSpace X] (E : Setoid X) (A : Set X) :
    MeasurableSet (Set.univ : Set X) ∧
      Quotient.mk E ⁻¹' (Quotient.mk E '' Set.univ) = Set.univ ∧ A ⊆ Set.univ ∧
      SetRel.IsIndependent {p : X × X | E p.1 p.2 ∧ ¬ E p.1 p.2} Set.univ :=
  ⟨MeasurableSet.univ, by rw [Set.image_univ_of_surjective Quotient.mk_surjective,
    Set.preimage_univ], Set.subset_univ A,
    SetRel.isIndependent_iff.2 fun _ _ _ _ h => h.2 h.1⟩

-- With `E` equality and `F` the full relation on `ℝ`, independent sets are subsingletons: the
-- theorem puts `{0}` inside a Borel subsingleton.
example : ∃ B : Set ℝ, MeasurableSet B ∧ (0 : ℝ) ∈ B ∧ B.Subsingleton := by
  have hdiag : {p : ℝ × ℝ | (⊥ : Setoid ℝ) p.1 p.2} = Set.diagonal ℝ := by
    ext
    simp [Set.mem_diagonal_iff]
  have hE : AnalyticSet {p : ℝ × ℝ | (⊥ : Setoid ℝ) p.1 p.2} := by
    rw [hdiag]
    exact isClosed_diagonal.analyticSet
  have hEc : AnalyticSet {p : ℝ × ℝ | ¬ (⊥ : Setoid ℝ) p.1 p.2} := by
    have : {p : ℝ × ℝ | ¬ (⊥ : Setoid ℝ) p.1 p.2} = (Set.diagonal ℝ)ᶜ := by
      rw [← hdiag]
      rfl
    rw [this]
    exact isClosed_diagonal.isOpen_compl.measurableSet.analyticSet
  have hF : AnalyticSet {p : ℝ × ℝ | (⊤ : Setoid ℝ) p.1 p.2} := by
    simpa [Setoid.top_def] using isClosed_univ.analyticSet
  obtain ⟨B, hB, -, h0, hind⟩ := Setoid.exists_invariant_measurableSet_isIndependent_superset
    hE hEc hF bot_le (isClosed_singleton (x := (0 : ℝ))).analyticSet
    (SetRel.isIndependent_iff.2 fun x hx y hy h => h.2 (by simp_all))
  refine ⟨B, hB, h0 rfl, fun x hx y hy => by_contra fun hxy => ?_⟩
  exact SetRel.isIndependent_iff.1 hind hx hy ⟨by simp [Setoid.top_def], by simpa [Setoid.bot_def]⟩
