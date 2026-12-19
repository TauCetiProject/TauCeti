/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Descriptive.InvariantSeparation

/-!
# Regression examples: invariant independent supersets

For `E = F` the relation `F ∖ E` is empty, so every set is independent for it, and `univ` is an
`E`-invariant Borel superset of any set.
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
