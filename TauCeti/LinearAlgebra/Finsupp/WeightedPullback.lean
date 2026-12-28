/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite

/-!
# Weighted pullback along a map with finite fibres

The pullback sends a basis element to the sum of its fibre with prescribed weights.
If every fibre has weight sum `n`, pushing forward after pulling back multiplies by `n`.
Thus pullback preserves degree zero. When positive natural multiples
are injective on the coefficients, positive fibre sums suffice for injectivity.

For the global inflation map of Kottwitz the weights are local degrees.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §8.3.
-/

public section

namespace Filter.TendstoCofinite

variable (R : Type*) [Semiring R] {α β : Type*} (f : α → β) [TendstoCofinite f] (d : α → ℕ)

/-- Weighted pullback of finitely supported semiring coefficients along a map with finite fibres. -/
noncomputable def weightedPullback : (β →₀ R) →ₗ[R] α →₀ R :=
  Finsupp.linearCombination R (mapDomain f fun a ↦ Finsupp.single a (d a : R))

/-- Pulling back one basis vector gives its weighted fibre. -/
@[simp]
theorem weightedPullback_single (b : β) :
    weightedPullback R f d (Finsupp.single b 1) =
      ∑ a ∈ (finite_preimage_singleton f b).toFinset, Finsupp.single a (d a : R) := by
  rw [weightedPullback, Finsupp.linearCombination_single, one_smul, mapDomain_apply]

/-- The coefficient above a point is multiplied by its local weight. -/
@[simp]
theorem weightedPullback_apply (x : β →₀ R) (a : α) :
    weightedPullback R f d x a = (d a : R) * x (f a) := by
  rw [weightedPullback, linearCombination_mapDomain,
    Finsupp.linearCombination_single_apply_eq_mul, lcomapDomain_apply, Nat.cast_comm]

/-- At each point, pushforward after weighted pullback scales by the sum on that fibre. -/
theorem mapDomain_weightedPullback_apply (x : β →₀ R) (c : β) :
    Finsupp.mapDomain f (weightedPullback R f d x) c = mapDomain f d c • x c := by
  have fibre : (Finsupp.lmapDomain R R f) ∘
      (mapDomain f fun a ↦ Finsupp.single a (d a : R)) =
      fun b ↦ Finsupp.single b (↑(mapDomain f d b : ℕ) : R) := by
    funext b
    rw [Function.comp_apply, Finsupp.lmapDomain_apply, mapDomain_apply,
      Finsupp.mapDomain_finsetSum]
    conv_rhs => rw [mapDomain_apply, Nat.cast_sum, Finsupp.single_finsetSum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha
    rw [Finsupp.mapDomain_single, ha]
  rw [← Finsupp.lmapDomain_apply R R, weightedPullback, Finsupp.apply_linearCombination, fibre]
  rw [Finsupp.linearCombination_single_apply_eq_mul, nsmul_eq_mul, Nat.cast_comm]

/-- Pushing forward the weighted pullback multiplies by the common fibre sum. -/
theorem mapDomain_weightedPullback {n : ℕ} (hn : ∀ b, mapDomain f d b = n)
    (x : β →₀ R) : Finsupp.mapDomain f (weightedPullback R f d x) = n • x := by
  ext b
  rw [mapDomain_weightedPullback_apply, hn, smul_apply]

/-- The weighted pullback scales the sum of coefficients by the common fibre sum. -/
theorem sum_weightedPullback {n : ℕ} (hn : ∀ b, mapDomain f d b = n) (x : β →₀ R) :
    (weightedPullback R f d x).sum (fun _ z ↦ z) = (n : R) * x.sum (fun _ z ↦ z) := by
  have h := congrArg Finsupp.degree (mapDomain_weightedPullback R f d hn x)
  rw [Finsupp.degree_mapDomain, map_nsmul, nsmul_eq_mul] at h
  simpa only [Finsupp.degree_apply, Finsupp.sum] using h

/-- Positive fibre sums make weighted pullback injective, even when they vary. -/
theorem weightedPullback_injective [HasUniqueDiv R] (hn : ∀ b, 0 < mapDomain f d b) :
    Function.Injective (weightedPullback R f d) := by
  intro x y he
  ext b
  have h := DFunLike.congr_fun (congrArg (Finsupp.mapDomain f) he) b
  rw [mapDomain_weightedPullback_apply, mapDomain_weightedPullback_apply] at h
  exact nsmul_right_injective (hn b).ne' h

end Filter.TendstoCofinite
