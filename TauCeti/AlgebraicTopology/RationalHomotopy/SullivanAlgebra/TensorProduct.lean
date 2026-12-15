/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.AlgebraicTopology.RationalHomotopy.SullivanAlgebra
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative.TensorProduct

/-!
# Tensor products of Sullivan algebras

The Koszul-signed tensor product `(ΛV ⊗ ΛW, d_A ⊗ 1 ± 1 ⊗ d_B)` of two Sullivan algebras is a
Sullivan algebra on the generators `x i ᵍ⊗ₜ 1` and `1 ᵍ⊗ₜ y j`, ordered with the generators of
the first factor first, and the tensor product of two minimal Sullivan algebras is minimal. For
spaces this is the model of a product: the minimal model of `S² × S³` is the tensor product
`Λ(x₂, y₃) ⊗ Λ(z₃)`, `dy = x²`, `dz = 0`, of the minimal models of the factors.

## Main results

* `TauCeti.IsSullivanAlgebra.gradedTensorProduct`: the tensor product of Sullivan algebras is a
  Sullivan algebra.
* `TauCeti.IsMinimalSullivanAlgebra.gradedTensorProduct`: the tensor product of minimal Sullivan
  algebras is minimal.

## References

* Y. Félix, S. Halperin, J.-C. Thomas, *Rational homotopy theory*, Graduate Texts in Mathematics
  205, Springer, 2001, §12, Example 2.
-/

public section

namespace TauCeti

variable {K A B : Type*} [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
  {ι κ : Type*} [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ]
  {x : ι → A} {y : κ → B} {degx : ι → ℕ} {degy : κ → ℕ}

/-- The tensor product of two Sullivan algebras `(A, d_A)` and `(B, d_B)`, with the differential
`TauCeti.dgTensorDifferential` of their tensor product, is a Sullivan algebra on the generators
`x i ᵍ⊗ₜ 1` and `1 ᵍ⊗ₜ y j`, ordered with those of `A` first. -/
theorem IsSullivanAlgebra.gradedTensorProduct (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (hx : IsSullivanAlgebra 𝒜 dA x degx) (hy : IsSullivanAlgebra ℬ dB y degy) :
    IsSullivanAlgebra (gradedTensorGrading 𝒜 ℬ) (dgTensorDifferential 𝒜 ℬ dA dB)
      (Sum.elim (fun i ↦ x i ᵍ⊗ₜ[K] (1 : B)) (fun j ↦ (1 : A) ᵍ⊗ₜ[K] y j) ∘ ofLex)
      (Sum.elim degx degy ∘ ofLex) where
  toIsFreeGradedCommutative :=
    hx.toIsFreeGradedCommutative.gradedTensorProduct hy.toIsFreeGradedCommutative
  deg_pos a := by
    obtain ⟨i | j, rfl⟩ := toLex.surjective a
    exacts [hx.deg_pos i, hy.deg_pos j]
  d_mem_adjoin a := by
    obtain ⟨i | j, rfl⟩ := toLex.surjective a
    · -- `d (x i ᵍ⊗ₜ 1)` is the image of `d (x i)` under the inclusion of the left factor.
      have hd := (dgTensorIncludeLeft hA hB).map_d (x i)
      rw [dgTensorIncludeLeft_apply, dgTensorIncludeLeft_apply] at hd
      rw [Function.comp_apply, ofLex_toLex, Sum.elim_inl, hd,
        ← GradedTensorProduct.includeLeft_apply]
      refine Algebra.adjoin_mono ?_ (AlgHom.map_adjoin (GradedTensorProduct.includeLeft 𝒜 ℬ)
        (x '' Set.Iio i) ▸ Subalgebra.mem_map.2 ⟨_, hx.d_mem_adjoin i, rfl⟩)
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨toLex (Sum.inl j), Sum.Lex.inl_lt_inl_iff.2 hj, rfl⟩
    · -- `d (1 ᵍ⊗ₜ y j)` is the image of `d (y j)` under the inclusion of the right factor.
      have hd := (dgTensorIncludeRight hA hB).map_d (y j)
      rw [dgTensorIncludeRight_apply, dgTensorIncludeRight_apply] at hd
      rw [Function.comp_apply, ofLex_toLex, Sum.elim_inr, hd,
        ← GradedTensorProduct.includeRight_apply]
      refine Algebra.adjoin_mono ?_ (AlgHom.map_adjoin (GradedTensorProduct.includeRight 𝒜 ℬ)
        (y '' Set.Iio j) ▸ Subalgebra.mem_map.2 ⟨_, hy.d_mem_adjoin j, rfl⟩)
      rintro _ ⟨_, ⟨j', hj', rfl⟩, rfl⟩
      exact ⟨toLex (Sum.inr j'), Sum.Lex.inr_lt_inr_iff.2 hj', rfl⟩

/-- The tensor product of two minimal Sullivan algebras is a minimal Sullivan algebra on the
generators `x i ᵍ⊗ₜ 1` and `1 ᵍ⊗ₜ y j`, ordered with those of `A` first. -/
theorem IsMinimalSullivanAlgebra.gradedTensorProduct (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) (hx : IsMinimalSullivanAlgebra 𝒜 dA x degx)
    (hy : IsMinimalSullivanAlgebra ℬ dB y degy) :
    IsMinimalSullivanAlgebra (gradedTensorGrading 𝒜 ℬ) (dgTensorDifferential 𝒜 ℬ dA dB)
      (Sum.elim (fun i ↦ x i ᵍ⊗ₜ[K] (1 : B)) (fun j ↦ (1 : A) ᵍ⊗ₜ[K] y j) ∘ ofLex)
      (Sum.elim degx degy ∘ ofLex) where
  toIsSullivanAlgebra := hx.toIsSullivanAlgebra.gradedTensorProduct hA hB hy.toIsSullivanAlgebra
  d_mem_mul a := by
    obtain ⟨i | j, rfl⟩ := toLex.surjective a
    · have hd := (dgTensorIncludeLeft hA hB).map_d (x i)
      rw [dgTensorIncludeLeft_apply, dgTensorIncludeLeft_apply] at hd
      rw [Function.comp_apply, ofLex_toLex, Sum.elim_inl, hd,
        ← gradedTensorIncludeLeft_apply 𝒜 ℬ]
      exact (gradedTensorIncludeLeft 𝒜 ℬ).map_positivePart_mul_positivePart_le
        ⟨_, hx.d_mem_mul i, rfl⟩
    · have hd := (dgTensorIncludeRight hA hB).map_d (y j)
      rw [dgTensorIncludeRight_apply, dgTensorIncludeRight_apply] at hd
      rw [Function.comp_apply, ofLex_toLex, Sum.elim_inr, hd,
        ← gradedTensorIncludeRight_apply 𝒜 ℬ]
      exact (gradedTensorIncludeRight 𝒜 ℬ).map_positivePart_mul_positivePart_le
        ⟨_, hy.d_mem_mul j, rfl⟩

end TauCeti
