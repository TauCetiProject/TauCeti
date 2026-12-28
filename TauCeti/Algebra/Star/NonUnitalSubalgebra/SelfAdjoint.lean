/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra

/-!
# Self-adjoint subalgebras

Mathlib defines the pointwise `star` of a subalgebra of a `⋆`-algebra, in the unital and the
nonunital case. This file characterises the subalgebras that are self-adjoint for it.

## Main statements

* `NonUnitalSubalgebra.isSelfAdjoint_iff`: a nonunital subalgebra is self-adjoint exactly when it
  is closed under `star`.
* `NonUnitalSubalgebra.isSelfAdjoint_map_iff`: the image of a nonunital subalgebra under an
  injective `⋆`-homomorphism is self-adjoint exactly when the subalgebra is.
* `Subalgebra.isSelfAdjoint_toNonUnitalSubalgebra_iff`: a unital subalgebra is self-adjoint exactly
  when it is self-adjoint as a nonunital subalgebra.
-/

public section

/-- A nonunital subalgebra is self-adjoint exactly when it is closed under `star`. -/
theorem NonUnitalSubalgebra.isSelfAdjoint_iff {R A : Type*} [CommSemiring R] [StarRing R]
    [NonUnitalSemiring A] [StarRing A] [Module R A] [StarModule R A]
    {S : NonUnitalSubalgebra R A} : IsSelfAdjoint S ↔ ∀ x ∈ S, star x ∈ S := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ NonUnitalSubalgebra.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rwa [← mem_star_iff, h.star_eq]
  · simpa using h _ ((mem_star_iff S x).1 hx)
  · exact (mem_star_iff S x).2 (h x hx)

/-- The image of a nonunital subalgebra under an injective `⋆`-homomorphism is self-adjoint exactly
when the subalgebra is. -/
theorem NonUnitalSubalgebra.isSelfAdjoint_map_iff {R A B : Type*} [CommSemiring R] [StarRing R]
    [NonUnitalSemiring A] [StarRing A] [Module R A] [StarModule R A]
    [NonUnitalSemiring B] [StarRing B] [Module R B] [StarModule R B]
    {f : A →⋆ₙₐ[R] B} (hf : Function.Injective f) {S : NonUnitalSubalgebra R A} :
    IsSelfAdjoint (S.map (f : A →ₙₐ[R] B)) ↔ IsSelfAdjoint S := by
  have mem_map {y : B} : y ∈ S.map (f : A →ₙₐ[R] B) ↔ ∃ x ∈ S, f x = y :=
    NonUnitalSubalgebra.mem_map
  simp only [NonUnitalSubalgebra.isSelfAdjoint_iff, mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ← map_star, hf.eq_iff, exists_eq_right]

/-- A unital subalgebra is self-adjoint exactly when it is self-adjoint as a nonunital
subalgebra. -/
@[simp]
theorem Subalgebra.isSelfAdjoint_toNonUnitalSubalgebra_iff {R A : Type*} [CommSemiring R]
    [StarRing R] [Semiring A] [Algebra R A] [StarRing A] [StarModule R A] {S : Subalgebra R A} :
    IsSelfAdjoint S.toNonUnitalSubalgebra ↔ IsSelfAdjoint S := by
  simp only [isSelfAdjoint_iff, SetLike.ext_iff, NonUnitalSubalgebra.mem_star_iff,
    Subalgebra.mem_star_iff, Subalgebra.mem_toNonUnitalSubalgebra]
