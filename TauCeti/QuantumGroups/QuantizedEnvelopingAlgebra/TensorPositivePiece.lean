/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading

/-!
# The subspaces `U ⊗ U⁺_ν`

Let `U = QuantizedEnvelopingAlgebra D q` over a field, for any `q`, and let `U⁺_ν` be the image of
the elements of degree `ν` of the half algebra in the positive half of `U`. This file defines the
subspace `U ⊗ U⁺_ν` of `U ⊗ U` and proves its basic properties: products add the degrees, and
`1 ⊗ Fᵢ` commutes with `U ⊗ U⁺_ν` if `αᵢ` does not occur in `ν`.

The components of the quasi-R-matrix in degree `ν` lie in this subspace.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece`: the subspace `U ⊗ U⁺_ν` of `U ⊗ U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mem_tensorPositivePiece_iff`: the members are the images of
  the tensors in `U ⊗ f_ν`, where `f_ν` is the piece of degree `ν` of the half algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece_eq_span`: generators.
* `TauCeti.QuantizedEnvelopingAlgebra.mul_mem_tensorPositivePiece`: products.
* `TauCeti.QuantizedEnvelopingAlgebra.commute_one_tmul_f_of_mem_tensorPositivePiece`: the
  commutation with `1 ⊗ Fᵢ`.
-/

public section

open TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable (D q) in
/-- The subspace `U ⊗ U⁺_ν` of `U ⊗ U`: the image of `U ⊗ f_ν`, where `f_ν` is the piece of degree
`ν` of the half algebra. -/
noncomputable def tensorPositivePiece (ν : ι →₀ ℕ) : Submodule K (U ⊗[K] U) :=
  LinearMap.range (((positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype).lTensor U)

/-- An element lies in `U ⊗ U⁺_ν` if and only if it is the image of a tensor in `U ⊗ f_ν`, where
`f_ν` is the piece of degree `ν` of the half algebra. -/
theorem mem_tensorPositivePiece_iff {ν : ι →₀ ℕ} {x : U ⊗[K] U} :
    x ∈ tensorPositivePiece D q ν ↔
      ∃ t : U ⊗[K] ℋ ν, ((positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype).lTensor U t = x := by
  rw [tensorPositivePiece, LinearMap.mem_range]

/-- `U ⊗ U⁺_ν` is spanned by the `u ⊗ y⁺` for `y` of degree `ν` in the half algebra. -/
theorem tensorPositivePiece_eq_span (ν : ι →₀ ℕ) : tensorPositivePiece D q ν =
    Submodule.span K {x | ∃ u : U, ∃ y ∈ ℋ ν, u ⊗ₜ[K] positiveHalf D q y = x} := by
  rw [tensorPositivePiece, LinearMap.lTensor_def, TensorProduct.range_map_eq_span_tmul]
  congr 1
  ext x
  simp

/-- `u ⊗ y⁺ ∈ U ⊗ U⁺_ν` for `y` of degree `ν` in the half algebra. -/
theorem tmul_positiveHalf_mem_tensorPositivePiece (u : U) {ν : ι →₀ ℕ}
    {y : Half (cartanBraiding D q) (cartanBraiding_symm D q)} (hy : y ∈ ℋ ν) :
    u ⊗ₜ[K] positiveHalf D q y ∈ tensorPositivePiece D q ν := by
  rw [tensorPositivePiece_eq_span]
  exact Submodule.subset_span ⟨u, y, hy, rfl⟩

/-- `1 ∈ U ⊗ U⁺_0`. -/
theorem one_mem_tensorPositivePiece : (1 : U ⊗[K] U) ∈ tensorPositivePiece D q 0 := by
  have h := tmul_positiveHalf_mem_tensorPositivePiece (1 : U) (SetLike.one_mem_graded ℋ)
  rwa [map_one, ← Algebra.TensorProduct.one_def] at h

/-- `(U ⊗ U⁺_α) (U ⊗ U⁺_β) ⊆ U ⊗ U⁺_(α + β)`. -/
theorem mul_mem_tensorPositivePiece {α β : ι →₀ ℕ} {x y : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q α) (hy : y ∈ tensorPositivePiece D q β) :
    x * y ∈ tensorPositivePiece D q (α + β) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [tensorPositivePiece_eq_span, tensorPositivePiece_eq_span, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨u, a, ha, rfl⟩, _, ⟨u', b, hb, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
  exact tmul_positiveHalf_mem_tensorPositivePiece _ (SetLike.mul_mem_graded ha hb)

/-- `1 ⊗ Fᵢ` commutes with `U ⊗ U⁺_ν` if `αᵢ` does not occur in `ν`. -/
theorem commute_one_tmul_f_of_mem_tensorPositivePiece {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0)
    {x : U ⊗[K] U} (hx : x ∈ tensorPositivePiece D q ν) : Commute (1 ⊗ₜ[K] f D q i) x := by
  rw [tensorPositivePiece_eq_span] at hx
  refine Commute.span_right ?_ x hx
  rintro _ ⟨u, y, hy, rfl⟩
  have h := positiveHalf_mul_f_sub_f_mul_positiveHalf (D := D) (q := q) i y
  rw [halfRemove_eq_zero_of_mem_halfGradedPiece hν hy,
    halfRemoveRight_eq_zero_of_mem_halfGradedPiece hν hy, map_zero, zero_mul, mul_zero, sub_zero,
    smul_zero, sub_eq_zero] at h
  simp [Commute, SemiconjBy, h]

end TauCeti.QuantizedEnvelopingAlgebra
