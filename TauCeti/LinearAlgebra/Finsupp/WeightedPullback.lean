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
are injective on the coefficients, positive fibre sums suffice for injectivity
and for reflection of support along preimages.

For the global inflation map of Kottwitz the weights are local degrees.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §8.3.
-/

public section

namespace Filter.TendstoCofinite

variable (R : Type*) [Semiring R] {α β : Type*} (f : α → β) [TendstoCofinite f] (d : α → ℕ)

/-- The linear map that sends `x` to the finitely supported family with coefficient
`(d a : R) * x (f a)` at each `a`. Finite fibres of `f` ensure finite support. -/
noncomputable def weightedPullback : (β →₀ R) →ₗ[R] α →₀ R :=
  Finsupp.linearCombination R (mapDomain f fun a ↦ Finsupp.single a (d a : R))

/-- Pulling back one basis vector gives its weighted fibre. -/
theorem weightedPullback_single_one (b : β) :
    weightedPullback R f d (Finsupp.single b 1) =
      ∑ a ∈ (finite_preimage_singleton f b).toFinset, Finsupp.single a (d a : R) := by
  rw [weightedPullback, Finsupp.linearCombination_single, one_smul, mapDomain_apply]

/-- The coefficient above a point is multiplied by its local weight. -/
@[simp]
theorem weightedPullback_apply (x : β →₀ R) (a : α) :
    weightedPullback R f d x a = (d a : R) * x (f a) := by
  rw [weightedPullback, linearCombination_mapDomain,
    Finsupp.linearCombination_single_apply_eq_mul, lcomapDomain_apply, Nat.cast_comm]

/-- Along a tower of finite-fibre maps the two local weights multiply. -/
theorem weightedPullback_comp {γ : Type*} (g : β → γ) [TendstoCofinite g] (e : β → ℕ) :
    weightedPullback R (g ∘ f) (fun a ↦ d a * e (f a)) =
      weightedPullback R f d ∘ₗ weightedPullback R g e := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, weightedPullback_apply, Function.comp_apply,
    Nat.cast_mul, mul_assoc]

/-- Pullback along the identity with unit weights is the identity linear map. -/
@[simp] theorem weightedPullback_id :
    weightedPullback R (_root_.id : α → α) (fun _ ↦ 1) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun a ↦ ?_
  simp only [weightedPullback_apply, id_eq, Nat.cast_one, one_mul, LinearMap.id_apply]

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

/-- If multiplication by each positive natural number is injective on `R`, then positive
fibre sums make weighted pullback injective. The sums can vary with the fibre. -/
theorem weightedPullback_injective [HasUniqueDiv R] (hn : ∀ b, 0 < mapDomain f d b) :
    Function.Injective (weightedPullback R f d) := by
  intro x y he
  ext b
  have h := DFunLike.congr_fun (congrArg (Finsupp.mapDomain f) he) b
  rw [mapDomain_weightedPullback_apply, mapDomain_weightedPullback_apply] at h
  exact nsmul_right_injective (hn b).ne' h

/-- With positive fibre sums and injective positive natural multiples, weighted pullback
is supported on the preimage of a set exactly when the original family is supported there. -/
theorem weightedPullback_mem_supported_iff [HasUniqueDiv R] (hn : ∀ b, 0 < mapDomain f d b)
    (x : β →₀ R) (U : Set β) :
    weightedPullback R f d x ∈ Finsupp.supported R R (f ⁻¹' U) ↔ x ∈ Finsupp.supported R R U := by
  constructor
  · intro h
    have hm : Finsupp.mapDomain f (weightedPullback R f d x) ∈ Finsupp.supported R R U :=
      Finsupp.supported_comap_lmapDomain R R f U h
    rw [Finsupp.mem_supported'] at hm ⊢
    intro b hb
    have hb' := hm b hb
    rw [mapDomain_weightedPullback_apply] at hb'
    exact nsmul_right_injective (hn b).ne' (hb'.trans (smul_zero _).symm)
  · simp only [Finsupp.mem_supported', Set.mem_preimage]
    intro h a ha
    rw [weightedPullback_apply, h _ ha, mul_zero]

end Filter.TendstoCofinite
