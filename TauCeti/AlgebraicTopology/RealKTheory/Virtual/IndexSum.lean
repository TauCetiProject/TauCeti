/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Index
public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Sum

/-!
# Index of orthogonal sums

The index respects finite orthogonal sums. In particular any grouping of labels
acts on indices by summing along the fibres.
-/

@[expose] public section

noncomputable section

open Module

namespace TauCeti.RealKTheory.Virtual

variable {I : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Rank of an orthogonal sum is the sum of ranks. -/
theorem finrank_sum {p : I → E →L[ℝ] E} (s : Finset I)
    (hp : (s : Set I).Pairwise fun i j ↦ p i * p j = 0)
    (h : ∀ i ∈ s, IsStarProjection (p i))
    (f : ∀ i ∈ s, FiniteDimensional ℝ (p i).toLinearMap.range) :
    finrank ℝ (∑ i ∈ s, p i).toLinearMap.range = ∑ i ∈ s, finrank ℝ (p i).toLinearMap.range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change finrank ℝ (LinearMap.range (0 : E →ₗ[ℝ] E)) = 0
    rw [LinearMap.range_zero, finrank_bot]
  | @insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs : (s : Set I) ⊆ ↑(insert i s : Finset I) := Finset.subset_insert i s
    have hz : p i * (∑ j ∈ s, p j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj ↦ hp hm (hs hj) (fun he ↦ hi (he.symm ▸ hj))
    have hj := fun j (hj : j ∈ s) ↦ h j (hs hj)
    have fj := fun j (hj : j ∈ s) ↦ f j (hs hj)
    have ht := IsStarProjection.sum hj
      (starOrtho_of_mul_eq_zero (fun j hj' ↦ (hj j hj').isSelfAdjoint) (hp.mono hs))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      finrank_add_of_mul_eq_zero (h i hm) ht (f i hm) (finiteDimensional_sum s fj) hz,
      ih (hp.mono hs) hj fj]

/-- The index of an orthogonal sum of pairs is the sum of their indices. -/
theorem Fam.index_sum {n : ℕ} (X : Fam E n) (s : Finset (Fin n)) :
    (X.sum s).index = ∑ i ∈ s, (X.x i).index := by
  unfold Pair.index Fam.sum
  rw [finrank_sum s (X.orthP s) (fun i _ ↦ (X.x i).hp) (fun i _ ↦ (X.x i).fp),
    finrank_sum s (X.orthQ s) (fun i _ ↦ (X.x i).hq) (fun i _ ↦ (X.x i).fq),
    Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib]

end TauCeti.RealKTheory.Virtual

end

end
