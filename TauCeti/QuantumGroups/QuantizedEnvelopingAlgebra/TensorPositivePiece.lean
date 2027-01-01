/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# The subspaces `U ⊗ U⁺_ν` and `U⁻_(-ν) ⊗ U⁺_ν`

Let `U = QuantizedEnvelopingAlgebra D q` over a field, for any `q`, and let `U⁺_ν` be the image of
the elements of degree `ν` of the half algebra in the positive half of `U`, and let `U⁻_(-ν)` be
their image in the negative half. This file defines the subspaces `U ⊗ U⁺_ν` and `U⁻_(-ν) ⊗ U⁺_ν` of
`U ⊗ U` and proves their basic properties: products add the degrees, and `1 ⊗ Fᵢ` commutes with
`U ⊗ U⁺_ν` if `αᵢ` does not occur in `ν`.

The components of the quasi-R-matrix in degree `ν` lie in the smaller subspace `U⁻_(-ν) ⊗ U⁺_ν`. The
larger one is enough for their uniqueness.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece`: the subspace `U ⊗ U⁺_ν` of `U ⊗ U`.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorHalfPiece`: the subspace `U⁻_(-ν) ⊗ U⁺_ν` of `U ⊗ U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mem_tensorPositivePiece_iff`: the members are the images of
  the tensors in `U ⊗ f_ν`, where `f_ν` is the piece of degree `ν` of the half algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece_eq_map₂`: it is the tensor product of
  the submodules `U` and `U⁺_ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece_eq_span`: generators.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_tensorPositivePiece_of_mem_range`: it contains `S ⊗ U⁺_ν`
  for every subspace `S` of `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.one_mem_tensorPositivePiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.mul_mem_tensorPositivePiece`: the unit and products. The
  subspaces `U ⊗ U⁺_ν` form a `SetLike.GradedMonoid`.
* `TauCeti.QuantizedEnvelopingAlgebra.commute_one_tmul_f_of_mem_tensorPositivePiece`: the
  commutation with `1 ⊗ Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_tensorHalfPiece_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorHalfPiece_eq_map₂`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorHalfPiece_eq_span`,
  `TauCeti.QuantizedEnvelopingAlgebra.one_mem_tensorHalfPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.mul_mem_tensorHalfPiece`: the members of `U⁻_(-ν) ⊗ U⁺_ν`,
  its descriptions as a tensor product of submodules and by generators, the unit and products. These
  subspaces also form a `SetLike.GradedMonoid`.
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

variable (D q) in
/-- `U ⊗ U⁺_ν` is the tensor product of the submodules `U` and `U⁺_ν` of `U`. -/
theorem tensorPositivePiece_eq_map₂ (ν : ι →₀ ℕ) : tensorPositivePiece D q ν =
    Submodule.map₂ (TensorProduct.mk K U U) ⊤ ((ℋ ν).map (positiveHalf D q).toLinearMap) := by
  rw [tensorPositivePiece, LinearMap.lTensor_def, TensorProduct.range_map, LinearMap.range_id,
    LinearMap.range_comp, Submodule.range_subtype]

/-- `S ⊗ U⁺_ν ⊆ U ⊗ U⁺_ν` for every subspace `S` of `U`. -/
theorem mem_tensorPositivePiece_of_mem_range {ν : ι →₀ ℕ} {S : Submodule K U} {x : U ⊗[K] U}
    (hx : x ∈ LinearMap.range (TensorProduct.map S.subtype
      ((ℋ ν).map (positiveHalf D q).toLinearMap).subtype)) : x ∈ tensorPositivePiece D q ν := by
  rw [← TensorProduct.mapIncl, TensorProduct.range_mapIncl] at hx
  rw [tensorPositivePiece_eq_map₂]
  exact Submodule.map₂_le_map₂_left le_top hx

variable (D q) in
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
  rw [tensorPositivePiece_eq_map₂, tensorPositivePiece_eq_map₂, Submodule.map₂_mk_mul_map₂_mk,
    ← Submodule.map_mul] at h
  rw [tensorPositivePiece_eq_map₂]
  exact Submodule.map₂_le_map₂ le_top
    (Submodule.map_mono (Submodule.mul_le.2 fun _ ha _ hb => SetLike.mul_mem_graded ha hb)) h

instance : SetLike.GradedMonoid (tensorPositivePiece D q) where
  one_mem := one_mem_tensorPositivePiece
  mul_mem _ _ _ _ := mul_mem_tensorPositivePiece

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
  exact (Commute.one_left u).tmul h.symm

/-! ### The subspaces `U⁻_(-ν) ⊗ U⁺_ν` -/

variable (D q) in
/-- The subspace `U⁻_(-ν) ⊗ U⁺_ν` of `U ⊗ U`: the image of `f_ν ⊗ f_ν`, where `f_ν` is the piece of
degree `ν` of the half algebra. -/
noncomputable def tensorHalfPiece (ν : ι →₀ ℕ) : Submodule K (U ⊗[K] U) :=
  LinearMap.range (TensorProduct.map ((negativeHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype)
    ((positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype))

/-- An element lies in `U⁻_(-ν) ⊗ U⁺_ν` if and only if it is the image of a tensor in `f_ν ⊗ f_ν`,
where `f_ν` is the piece of degree `ν` of the half algebra. -/
theorem mem_tensorHalfPiece_iff {ν : ι →₀ ℕ} {x : U ⊗[K] U} :
    x ∈ tensorHalfPiece D q ν ↔ ∃ t : ℋ ν ⊗[K] ℋ ν,
      TensorProduct.map ((negativeHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype)
        ((positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype) t = x := by
  rw [tensorHalfPiece, LinearMap.mem_range]

variable (D q) in
/-- `U⁻_(-ν) ⊗ U⁺_ν` is the tensor product of the submodules `U⁻_(-ν)` and `U⁺_ν` of `U`. -/
theorem tensorHalfPiece_eq_map₂ (ν : ι →₀ ℕ) : tensorHalfPiece D q ν =
    Submodule.map₂ (TensorProduct.mk K U U) ((ℋ ν).map (negativeHalf D q).toLinearMap)
      ((ℋ ν).map (positiveHalf D q).toLinearMap) := by
  rw [tensorHalfPiece, TensorProduct.range_map, LinearMap.range_comp, LinearMap.range_comp,
    Submodule.range_subtype]

variable (D q) in
/-- `U⁻_(-ν) ⊗ U⁺_ν` is spanned by the `x⁻ ⊗ y⁺` for `x` and `y` of degree `ν` in the half
algebra. -/
theorem tensorHalfPiece_eq_span (ν : ι →₀ ℕ) : tensorHalfPiece D q ν =
    Submodule.span K
      {t | ∃ x ∈ ℋ ν, ∃ y ∈ ℋ ν, negativeHalf D q x ⊗ₜ[K] positiveHalf D q y = t} := by
  rw [tensorHalfPiece_eq_map₂, Submodule.map₂_eq_span_image2]
  congr 1
  ext t
  simp [Set.mem_image2]

/-- `x⁻ ⊗ y⁺ ∈ U⁻_(-ν) ⊗ U⁺_ν` for `x` and `y` of degree `ν` in the half algebra. -/
theorem tmul_mem_tensorHalfPiece {ν : ι →₀ ℕ}
    {x y : Half (cartanBraiding D q) (cartanBraiding_symm D q)} (hx : x ∈ ℋ ν) (hy : y ∈ ℋ ν) :
    negativeHalf D q x ⊗ₜ[K] positiveHalf D q y ∈ tensorHalfPiece D q ν := by
  rw [tensorHalfPiece_eq_span]
  exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- `1 ∈ U⁻_0 ⊗ U⁺_0`. -/
theorem one_mem_tensorHalfPiece : (1 : U ⊗[K] U) ∈ tensorHalfPiece D q 0 := by
  have h := tmul_mem_tensorHalfPiece (D := D) (q := q) (SetLike.one_mem_graded ℋ)
    (SetLike.one_mem_graded ℋ)
  rwa [map_one, map_one, ← Algebra.TensorProduct.one_def] at h

/-- `(U⁻_(-α) ⊗ U⁺_α) (U⁻_(-β) ⊗ U⁺_β) ⊆ U⁻_(-(α + β)) ⊗ U⁺_(α + β)`. -/
theorem mul_mem_tensorHalfPiece {α β : ι →₀ ℕ} {s t : U ⊗[K] U}
    (hs : s ∈ tensorHalfPiece D q α) (ht : t ∈ tensorHalfPiece D q β) :
    s * t ∈ tensorHalfPiece D q (α + β) := by
  have h := Submodule.mul_mem_mul hs ht
  rw [tensorHalfPiece_eq_map₂, tensorHalfPiece_eq_map₂, Submodule.map₂_mk_mul_map₂_mk,
    ← Submodule.map_mul, ← Submodule.map_mul] at h
  rw [tensorHalfPiece_eq_map₂]
  have hℋ : ℋ α * ℋ β ≤ ℋ (α + β) :=
    Submodule.mul_le.2 fun _ ha _ hb => SetLike.mul_mem_graded ha hb
  exact Submodule.map₂_le_map₂ (Submodule.map_mono hℋ) (Submodule.map_mono hℋ) h

instance : SetLike.GradedMonoid (tensorHalfPiece D q) where
  one_mem := one_mem_tensorHalfPiece
  mul_mem _ _ _ _ := mul_mem_tensorHalfPiece

end TauCeti.QuantizedEnvelopingAlgebra
