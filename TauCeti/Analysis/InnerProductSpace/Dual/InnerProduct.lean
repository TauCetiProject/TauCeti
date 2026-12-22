/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dual Hilbert space

The strong dual of a Hilbert space `E` is a Hilbert space for the operator norm. Its inner product
is transported along the Riesz isomorphism `InnerProductSpace.toDual 𝕜 E`, which is
conjugate-linear, so the two arguments are exchanged: `⟪⟪x, ·⟫, ⟪y, ·⟫⟫ = ⟪y, x⟫`. The functionals
`⟪bᵢ, ·⟫` of an orthonormal basis `b` of `E` form the dual orthonormal basis.

The adjoint of the transpose `φ ↦ φ ∘ T` of a bounded operator `T` is the transpose of the adjoint
of `T`.

## Main declarations

* `InnerProductSpace.instStrongDual`: the inner product on `StrongDual 𝕜 E`, for the operator norm,
  with `InnerProductSpace.inner_strongDual_eq` and `InnerProductSpace.inner_toDual_toDual`.
* `OrthonormalBasis.strongDual`: the dual orthonormal basis.
* `ContinuousLinearMap.adjoint_precomp`: transposes commute with adjoints.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The strong dual of a Hilbert space is a Hilbert space for the operator norm, with the inner
product transported along the conjugate-linear Riesz isomorphism. -/
instance instStrongDual : InnerProductSpace 𝕜 (StrongDual 𝕜 E) where
  inner φ ψ := ⟪(toDual 𝕜 E).symm ψ, (toDual 𝕜 E).symm φ⟫_𝕜
  norm_sq_eq_re_inner φ := by
    rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map]
  conj_inner_symm φ ψ := inner_conj_symm _ _
  add_left φ ψ χ := by rw [map_add, inner_add_right]
  smul_left φ ψ r := by rw [map_smulₛₗ, inner_smul_right]

/-- The inner product of two functionals is that of their Riesz representatives, in the opposite
order. -/
theorem inner_strongDual_eq (φ ψ : StrongDual 𝕜 E) :
    ⟪φ, ψ⟫_𝕜 = ⟪(toDual 𝕜 E).symm ψ, (toDual 𝕜 E).symm φ⟫_𝕜 := (rfl)

/-- The inner product with the functional `⟪x, ·⟫` in the first argument is evaluation at `x`. -/
@[simp] theorem inner_innerSL_left (x : E) (φ : StrongDual 𝕜 E) :
    ⟪innerSL 𝕜 x, φ⟫_𝕜 = φ x := by
  have h : (toDual 𝕜 E).symm (innerSL 𝕜 x) = x := (toDual 𝕜 E).symm_apply_apply x
  rw [inner_strongDual_eq, h, toDual_symm_apply]

/-- The inner product with the functional `⟪x, ·⟫` in the second argument is the conjugate of
evaluation at `x`. -/
@[simp] theorem inner_innerSL_right (x : E) (φ : StrongDual 𝕜 E) :
    ⟪φ, innerSL 𝕜 x⟫_𝕜 = starRingEnd 𝕜 (φ x) := by
  rw [← inner_conj_symm, inner_innerSL_left]

/-- The Riesz isomorphism exchanges the arguments of the inner product. -/
theorem inner_toDual_toDual (x y : E) : ⟪toDual 𝕜 E x, toDual 𝕜 E y⟫_𝕜 = ⟪y, x⟫_𝕜 := by
  rw [inner_strongDual_eq, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

end InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

open InnerProductSpace

/-- The dual orthonormal basis of the strong dual, consisting of the functionals `⟪bᵢ, ·⟫`. -/
protected def strongDual (b : OrthonormalBasis ι 𝕜 E) : OrthonormalBasis ι 𝕜 (StrongDual 𝕜 E) :=
  OrthonormalBasis.mk (v := fun i ↦ innerSL 𝕜 (b i))
    (by classical simp [orthonormal_iff_ite, inner_eq_ite])
    fun φ _ ↦ by
      have h : φ = ∑ i, φ (b i) • innerSL 𝕜 (b i) := by
        ext x
        conv_lhs => rw [← b.sum_repr' x]
        simp [mul_comm]
      rw [h]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The members of the dual orthonormal basis are the functionals `⟪bᵢ, ·⟫`. -/
@[simp] theorem strongDual_apply (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.strongDual i = innerSL 𝕜 (b i) := by
  simp [OrthonormalBasis.strongDual]

/-- The coordinates of a functional in the dual orthonormal basis are its values on the basis. -/
@[simp] theorem strongDual_repr_apply (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E) (i : ι) :
    b.strongDual.repr φ i = φ (b i) := by
  rw [OrthonormalBasis.repr_apply_apply, strongDual_apply, inner_innerSL_left]

/-- A functional is the combination of the dual orthonormal basis with its values as
coefficients. -/
theorem sum_apply_smul_innerSL (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E) :
    ∑ i, φ (b i) • innerSL 𝕜 (b i) = φ := by
  simpa using b.strongDual.sum_repr φ

end OrthonormalBasis

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The adjoint of the transpose of a bounded operator between Hilbert spaces is the transpose of
its adjoint. -/
@[simp] theorem adjoint_precomp (T : E →L[𝕜] F) :
    adjoint (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = precomp 𝕜 (adjoint T) := by
  refine ((eq_adjoint_iff _ _).2 fun φ ψ ↦ ?_).symm
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual 𝕜 E).surjective φ
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual 𝕜 F).surjective ψ
  have h₁ : precomp 𝕜 (adjoint T) (InnerProductSpace.toDual 𝕜 E x) =
      InnerProductSpace.toDual 𝕜 F (T x) := by
    ext z; simp [adjoint_inner_right]
  have h₂ : precomp 𝕜 T (InnerProductSpace.toDual 𝕜 F y) =
      InnerProductSpace.toDual 𝕜 E (adjoint T y) := by
    ext z; simp [adjoint_inner_left]
  rw [h₁, h₂, InnerProductSpace.inner_toDual_toDual, InnerProductSpace.inner_toDual_toDual,
    adjoint_inner_left]

end ContinuousLinearMap
