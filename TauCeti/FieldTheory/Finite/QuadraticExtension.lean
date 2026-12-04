/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Fixed elements of quadratic extensions of finite fields are norms

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, the norm
`E → F`, `z ↦ σ z * z`, is surjective (Mathlib's `FiniteField.norm_surjective`), and the elements
of `E` fixed by `σ` are those of `F`. So every element fixed by `σ` is a norm `σ z * z`
(`Algebra.IsQuadraticExtension.exists_apply_mul_eq_of_finite`).
-/

public section

/-- **Fixed elements are norms over finite fields.** For a quadratic extension `E/F` with `E`
finite and its nontrivial automorphism `σ`, every element fixed by `σ` is a norm `σ z * z`. -/
theorem Algebra.IsQuadraticExtension.exists_apply_mul_eq_of_finite {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
    (hσ : σ ≠ 1) {a : E} (ha : σ a = a) : ∃ z, σ z * z = a := by
  obtain ⟨c, rfl⟩ := (mem_range_algebraMap_iff_apply_eq_self F E hσ).2 ha
  obtain ⟨z, rfl⟩ := FiniteField.norm_surjective F E c
  exact ⟨z, by rw [algebraMap_norm_eq_mul F E hσ, mul_comm]⟩
