/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Exchanging a subalgebra with an adjoined subalgebra

Let `T` be a subalgebra of an `R`-algebra `A` and `G` a subset of `A`. If every `t ∈ T` can be
moved past every generator `g ∈ G` at the cost of replacing `t` by another element of `T`, that is
`t g = g t'`, then `T · R[G] ⊆ R[G] · T` as products of submodules. The mirrored statement holds for
`g t = t' g`. These are the exchange steps of a triangular decomposition.

## Main results

* `Subalgebra.toSubmodule_mul_adjoin_le`: from `t g = g t'`, `T · R[G] ≤ R[G] · T`.
* `Subalgebra.toSubmodule_adjoin_mul_le`: from `g t = t' g`, `R[G] · T ≤ T · R[G]`.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If every element of `T` moves to the right of every `g ∈ G`, staying in `T`, then
`T · R[G] ≤ R[G] · T`. -/
theorem toSubmodule_mul_adjoin_le (T : Subalgebra R A) {G : Set A}
    (h : ∀ g ∈ G, ∀ t ∈ T, ∃ t' ∈ T, t * g = g * t') :
    toSubmodule T * toSubmodule (Algebra.adjoin R G) ≤
      toSubmodule (Algebra.adjoin R G) * toSubmodule T := by
  set N := toSubmodule (Algebra.adjoin R G)
  rw [Submodule.mul_le]
  intro t ht n hn
  induction hn using Algebra.adjoin_induction generalizing t with
  | mem g hg =>
    obtain ⟨t', ht', e⟩ := h g hg t ht
    rw [e]
    exact Submodule.mul_mem_mul (Algebra.subset_adjoin hg) ht'
  | algebraMap r =>
    rw [← Algebra.commutes]
    exact Submodule.mul_mem_mul (Subalgebra.algebraMap_mem _ r) ht
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem (hx t ht) (hy t ht)
  | mul x y _ _ hx hy =>
    rw [← mul_assoc]
    have key : ∀ z ∈ N * toSubmodule T, z * y ∈ N * toSubmodule T := by
      intro z hz
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem n hn t' ht' =>
        rw [mul_assoc]
        have hm := Submodule.mul_mem_mul hn (hy t' ht')
        rw [← mul_assoc, (isIdempotentElem_toSubmodule _).eq] at hm
        exact hm
      | add z₁ _ z₂ _ h₁ h₂ =>
        rw [add_mul]
        exact add_mem h₁ h₂
    exact key _ (hx t ht)

/-- If every element of `T` moves to the left of every `g ∈ G`, staying in `T`, then
`R[G] · T ≤ T · R[G]`. -/
theorem toSubmodule_adjoin_mul_le (T : Subalgebra R A) {G : Set A}
    (h : ∀ g ∈ G, ∀ t ∈ T, ∃ t' ∈ T, g * t = t' * g) :
    toSubmodule (Algebra.adjoin R G) * toSubmodule T ≤
      toSubmodule T * toSubmodule (Algebra.adjoin R G) := by
  set N := toSubmodule (Algebra.adjoin R G)
  rw [Submodule.mul_le]
  intro n hn t ht
  induction hn using Algebra.adjoin_induction generalizing t with
  | mem g hg =>
    obtain ⟨t', ht', e⟩ := h g hg t ht
    rw [e]
    exact Submodule.mul_mem_mul ht' (Algebra.subset_adjoin hg)
  | algebraMap r =>
    rw [Algebra.commutes]
    exact Submodule.mul_mem_mul ht (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem (hx t ht) (hy t ht)
  | mul x y _ _ hx hy =>
    rw [mul_assoc]
    have key : ∀ z ∈ toSubmodule T * N, x * z ∈ toSubmodule T * N := by
      intro z hz
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem t' ht' n hn =>
        rw [← mul_assoc]
        have hm := Submodule.mul_mem_mul (hx t' ht') hn
        rw [mul_assoc, (isIdempotentElem_toSubmodule _).eq] at hm
        exact hm
      | add z₁ _ z₂ _ h₁ h₂ =>
        rw [mul_add]
        exact add_mem h₁ h₂
    exact key _ (hy t ht)

end Subalgebra
