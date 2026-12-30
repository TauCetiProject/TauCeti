/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Exact pairings of orthogonal biproducts

The dagger of the evaluation of the pairing of orthogonal limit bicones is expressed using
the inclusions and the daggers of the summand evaluations.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  [DaggerPreadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [DaggerMonoidalCategory C] {ι : Type*} [Fintype ι] {X Y : ι → C}
  {c : Bicone X} {c' : Bicone Y}

/-- For orthogonal limit bicones, the dagger of the evaluation of the pairing of the bicone points
is the sum of the daggers of the evaluations of the summands, followed by the inclusions. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.dagger_evaluation_exactPairing
    [∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) (hc' : c'.IsBilimit)
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) :
    dagger (@ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc')) =
      ∑ i, dagger (ε_ (X i) (Y i)) ≫ (c'.ι i ⊗ₘ c.ι i) := by
  simp [hc.exactPairing_evaluation, dagger_sum, ho.dagger_π, ho'.dagger_π]
