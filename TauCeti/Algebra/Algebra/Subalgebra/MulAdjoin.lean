/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise

import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# Exchanging a submodule with an adjoined subalgebra

Let `T` be a submodule of an `R`-algebra `A`, `G` a subset of `A` and `N = R[G]` the subalgebra it
generates, viewed as a submodule. If `t g ∈ N · T` for every `t ∈ T` and `g ∈ G`, then
`T · N ≤ N · T` as products of submodules. The mirrored statement holds when `g t ∈ T · N`. These
are the exchange steps of a triangular decomposition; the typical hypothesis is a single exchange
`t g = g t'` with `t' ∈ T`, which gives `t g ∈ N · T` by `Submodule.mul_mem_mul`.

## Main results

* `Subalgebra.toSubmodule_mul_mul_mul_le`, `Subalgebra.toSubmodule_mul_mul_mul_le_of_mul_le`: the
  product `N · T · P` is stable under left multiplication by the subalgebra `N`, and by the
  subalgebra `T` if `T · N ≤ N · T`.
* `Subalgebra.mul_mul_le_toSubmodule`: a product of three submodules of a subalgebra is contained in
  the subalgebra.
* `Submodule.mul_toSubmodule_adjoin_le`: from `t g ∈ N · T`, `T · N ≤ N · T`.
* `Submodule.toSubmodule_adjoin_mul_le`: from `g t ∈ T · N`, `N · T ≤ T · N`, by transporting the
  first statement through the opposite algebra.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- For a subalgebra `N` and submodules `T` and `P`, the product `N · T · P` is stable under left
multiplication by `N`. -/
theorem toSubmodule_mul_mul_mul_le (N : Subalgebra R A) (T P : Submodule R A) :
    toSubmodule N * (toSubmodule N * T * P) ≤ toSubmodule N * T * P := by
  rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_toSubmodule N).eq]

/-- If a subalgebra `T` satisfies `T · N ≤ N · T`, then the product `N · T · P` is stable under left
multiplication by `T`. -/
theorem toSubmodule_mul_mul_mul_le_of_mul_le {T : Subalgebra R A} {N : Submodule R A}
    (h : toSubmodule T * N ≤ N * toSubmodule T) (P : Submodule R A) :
    toSubmodule T * (N * toSubmodule T * P) ≤ N * toSubmodule T * P := calc
  _ = toSubmodule T * N * toSubmodule T * P := by simp only [mul_assoc]
  _ ≤ N * toSubmodule T * toSubmodule T * P := by gcongr
  _ = N * toSubmodule T * P := by rw [mul_assoc N, (isIdempotentElem_toSubmodule T).eq]

/-- A product of three submodules of a subalgebra is contained in the subalgebra. -/
theorem mul_mul_le_toSubmodule {S : Subalgebra R A} {N T P : Submodule R A}
    (hN : N ≤ toSubmodule S) (hT : T ≤ toSubmodule S) (hP : P ≤ toSubmodule S) :
    N * T * P ≤ toSubmodule S := calc
  _ ≤ toSubmodule S * toSubmodule S * toSubmodule S := by gcongr
  _ = toSubmodule S := by simp only [(isIdempotentElem_toSubmodule S).eq]

end Subalgebra

namespace Submodule

open Subalgebra (toSubmodule)

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If `t g ∈ R[G] · T` for every `t ∈ T` and every generator `g ∈ G`, then
`T · R[G] ≤ R[G] · T`. -/
theorem mul_toSubmodule_adjoin_le (T : Submodule R A) {G : Set A}
    (h : ∀ g ∈ G, ∀ t ∈ T, t * g ∈ toSubmodule (Algebra.adjoin R G) * T) :
    T * toSubmodule (Algebra.adjoin R G) ≤ toSubmodule (Algebra.adjoin R G) * T := by
  set N := toSubmodule (Algebra.adjoin R G)
  rw [mul_le]
  intro t ht n hn
  induction hn using Algebra.adjoin_induction generalizing t with
  | mem g hg => exact h g hg t ht
  | algebraMap r =>
    rw [← Algebra.commutes]
    exact mul_mem_mul (Subalgebra.algebraMap_mem _ r) ht
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem (hx t ht) (hy t ht)
  | mul x y _ _ hx hy =>
    rw [← mul_assoc]
    have key : ∀ z ∈ N * T, z * y ∈ N * T := by
      intro z hz
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem n hn t' ht' =>
        rw [mul_assoc]
        have hm := mul_mem_mul hn (hy t' ht')
        rwa [← mul_assoc, (Subalgebra.isIdempotentElem_toSubmodule _).eq] at hm
      | add z₁ _ z₂ _ h₁ h₂ =>
        rw [add_mul]
        exact add_mem h₁ h₂
    exact key _ (hx t ht)

/-- If `g t ∈ T · R[G]` for every `t ∈ T` and every generator `g ∈ G`, then
`R[G] · T ≤ T · R[G]`. -/
theorem toSubmodule_adjoin_mul_le (T : Submodule R A) {G : Set A}
    (h : ∀ g ∈ G, ∀ t ∈ T, g * t ∈ T * toSubmodule (Algebra.adjoin R G)) :
    toSubmodule (Algebra.adjoin R G) * T ≤ T * toSubmodule (Algebra.adjoin R G) := by
  let e : A ≃ₗ[R] Aᵐᵒᵖ := MulOpposite.opLinearEquiv R
  have hN : toSubmodule (Algebra.adjoin R (MulOpposite.unop ⁻¹' G)) =
      (toSubmodule (Algebra.adjoin R G)).map (e : A →ₗ[R] Aᵐᵒᵖ) := by
    rw [← Subalgebra.op_adjoin]
    ext x
    simp [e, Subalgebra.mem_op, mem_map_equiv]
  have key := mul_toSubmodule_adjoin_le (T.map (e : A →ₗ[R] Aᵐᵒᵖ))
    (G := MulOpposite.unop ⁻¹' G) fun g hg t ht => by
      rw [hN, ← map_op_mul]
      obtain ⟨t₀, ht₀, rfl⟩ := mem_map.1 ht
      exact mem_map.2 ⟨g.unop * t₀, h _ hg t₀ ht₀, by simp [e]⟩
  rw [hN, ← map_op_mul, ← map_op_mul] at key
  exact (map_le_map_iff_of_injective e.injective _ _).1 key

end Submodule
