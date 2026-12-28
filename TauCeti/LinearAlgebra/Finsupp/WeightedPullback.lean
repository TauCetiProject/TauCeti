/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite

/-!
# Weighted pullback along a map with finite fibres

The pullback sends a basis element to the sum of its fibre with prescribed weights.
If every fibre has weight sum `n`, pushing forward after pulling back multiplies by `n`.
Thus pullback preserves degree zero and is injective when `n` is positive.

For the global inflation map of Kottwitz the weights are local degrees.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §8.3.
-/

public section

namespace Filter.TendstoCofinite

variable {α β : Type*} (f : α → β) [TendstoCofinite f] (d : α → ℕ)

/-- Weighted pullback of finitely supported integer coefficients along a map with finite fibres. -/
noncomputable def weightedPullback : (β →₀ ℤ) →ₗ[ℤ] α →₀ ℤ :=
  Finsupp.linearCombination ℤ (mapDomain f fun a ↦ Finsupp.single a (d a : ℤ))

/-- Pulling back one basis vector gives its weighted fibre. -/
@[simp]
theorem weightedPullback_single (b : β) :
    weightedPullback f d (Finsupp.single b 1) =
      ∑ a ∈ (finite_preimage_singleton f b).toFinset, Finsupp.single a (d a : ℤ) := by
  rw [weightedPullback, Finsupp.linearCombination_single, one_smul, mapDomain_apply]

/-- Pushing forward the weighted pullback multiplies by the common fibre sum. -/
theorem mapDomain_weightedPullback {n : ℕ} (hn : ∀ b, mapDomain f d b = n)
    (x : β →₀ ℤ) : Finsupp.mapDomain f (weightedPullback f d x) = n • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapDomain_add, hx, hy, smul_add]
  | single b z =>
    rw [weightedPullback, Finsupp.linearCombination_single, mapDomain_apply,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    have fibre : (∑ a ∈ (finite_preimage_singleton f b).toFinset,
        Finsupp.mapDomain f (Finsupp.single a (d a : ℤ))) = Finsupp.single b (n : ℤ) := by
      conv_rhs => rw [← hn b, mapDomain_apply, Nat.cast_sum, Finsupp.single_finsetSum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha
      rw [Finsupp.mapDomain_single, ha]
    rw [fibre, Finsupp.smul_single, Finsupp.smul_single]
    rw [smul_eq_mul, nsmul_eq_mul, mul_comm]

/-- The weighted pullback scales the sum of coefficients by the common fibre sum. -/
theorem sum_weightedPullback {n : ℕ} (hn : ∀ b, mapDomain f d b = n) (x : β →₀ ℤ) :
    (weightedPullback f d x).sum (fun _ z ↦ z) = (n : ℤ) * x.sum (fun _ z ↦ z) := by
  have h := congrArg (fun y : β →₀ ℤ ↦ y.sum (fun _ z ↦ z))
    (mapDomain_weightedPullback f d hn x)
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    ← Nat.cast_smul_eq_nsmul ℤ, Finsupp.sum_smul_index (fun _ ↦ rfl)] at h
  simpa only [Finsupp.sum, Finset.mul_sum] using h

/-- Positive common fibre sum makes weighted pullback injective. -/
theorem weightedPullback_injective {n : ℕ} (hn : ∀ b, mapDomain f d b = n)
    (hn₀ : 0 < n) : Function.Injective (weightedPullback f d) := by
  intro x y he
  have h := congrArg (Finsupp.mapDomain f) he
  rw [mapDomain_weightedPullback f d hn, mapDomain_weightedPullback f d hn] at h
  ext b
  have hb := DFunLike.congr_fun h b
  simp only [smul_apply, nsmul_eq_mul] at hb
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn₀.ne') hb

end Filter.TendstoCofinite
