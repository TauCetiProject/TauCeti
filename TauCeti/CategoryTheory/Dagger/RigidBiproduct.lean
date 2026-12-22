/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Exact pairings of orthogonal biproducts

Orthogonality removes the cross terms in closed loops through tensor products of inclusions.
Consequently the closed loops of the pairing of orthogonal limit bicones are the sums of the
closed loops of the summand pairings.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  [DaggerPreadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [DaggerMonoidalCategory C] {ι : Type*} [Fintype ι] {X Y : ι → C}
  {c : Bicone X} {c' : Bicone Y}

/-- Orthogonality kills the cross terms of a closed loop through orthogonal sums: for morphisms
`f i : W ⟶ X i ⊗ Y i`, the sum of the `f i` followed by the tensor products of the inclusions,
composed with its dagger, is the sum of the closed loops `f i ≫ dagger (f i)`. -/
theorem CategoryTheory.Limits.Bicone.IsOrthogonal.sum_comp_tensorHom_comp_dagger_sum
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) {W : C} (f : ∀ i, W ⟶ X i ⊗ Y i) :
    (∑ i, f i ≫ (c.ι i ⊗ₘ c'.ι i)) ≫ dagger (∑ i, f i ≫ (c.ι i ⊗ₘ c'.ι i)) =
      ∑ i, f i ≫ dagger (f i) := by
  rw [dagger_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp [ho.ι_comp_dagger_ι, ho'.ι_comp_dagger_ι]
  · intro j _ hj
    simp [ho.ι_comp_dagger_ι_of_ne (Ne.symm hj)]
  · simp

/-- For orthogonal limit bicones, the closed loop `η ≫ dagger η` of the pairing of the bicone
points is the sum of the closed loops of the summands. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.coevaluation_exactPairing_comp_dagger
    [∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) (hc' : c'.IsBilimit)
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) :
    @ExactPairing.coevaluation C _ _ _ _ (hc.exactPairing hc') ≫
        dagger (@ExactPairing.coevaluation C _ _ _ _ (hc.exactPairing hc')) =
      ∑ i, η_ (X i) (Y i) ≫ dagger (η_ (X i) (Y i)) := by
  rw [hc.exactPairing_coevaluation, ho.sum_comp_tensorHom_comp_dagger_sum ho']

/-- For orthogonal limit bicones, the dagger of the evaluation of the pairing of the bicone points
is the sum of the daggers of the evaluations of the summands, followed by the inclusions. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.dagger_evaluation_exactPairing
    [∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) (hc' : c'.IsBilimit)
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) :
    dagger (@ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc')) =
      ∑ i, dagger (ε_ (X i) (Y i)) ≫ (c'.ι i ⊗ₘ c.ι i) := by
  simp [hc.exactPairing_evaluation, dagger_sum, ho.dagger_π, ho'.dagger_π]

/-- For orthogonal limit bicones, the closed loop `dagger ε ≫ ε` of the pairing of the bicone
points is the sum of the closed loops of the summands. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.dagger_comp_evaluation_exactPairing
    [∀ i, ExactPairing (X i) (Y i)] (hc : c.IsBilimit) (hc' : c'.IsBilimit)
    (ho : c.IsOrthogonal) (ho' : c'.IsOrthogonal) :
    dagger (@ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc')) ≫
        @ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc') =
      ∑ i, dagger (ε_ (X i) (Y i)) ≫ ε_ (X i) (Y i) := by
  have h := ho'.sum_comp_tensorHom_comp_dagger_sum ho fun i ↦ dagger (ε_ (X i) (Y i))
  rw [← hc.dagger_evaluation_exactPairing hc' ho ho'] at h
  simpa using h

