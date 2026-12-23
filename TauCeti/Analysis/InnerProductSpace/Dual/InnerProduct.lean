/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Conjugation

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
  with `StrongDual.inner_eq` and `InnerProductSpace.inner_toDual_toDual`.
* `OrthonormalBasis.strongDual`: the dual orthonormal basis, with the expansion
  `OrthonormalBasis.sum_apply_smul_innerSL` of a functional.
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
theorem _root_.StrongDual.inner_eq (φ ψ : StrongDual 𝕜 E) :
    ⟪φ, ψ⟫_𝕜 = ⟪(toDual 𝕜 E).symm ψ, (toDual 𝕜 E).symm φ⟫_𝕜 := (rfl)

/-- The inner product with the functional `⟪x, ·⟫` in the first argument is evaluation at `x`. -/
@[simp] theorem inner_innerSL_left (x : E) (φ : StrongDual 𝕜 E) :
    ⟪innerSL 𝕜 x, φ⟫_𝕜 = φ x := by
  have h : (toDual 𝕜 E).symm (innerSL 𝕜 x) = x := (toDual 𝕜 E).symm_apply_apply x
  rw [StrongDual.inner_eq, h, toDual_symm_apply]

/-- The inner product with the functional `⟪x, ·⟫` in the second argument is the conjugate of
evaluation at `x`. -/
@[simp] theorem inner_innerSL_right (x : E) (φ : StrongDual 𝕜 E) :
    ⟪φ, innerSL 𝕜 x⟫_𝕜 = starRingEnd 𝕜 (φ x) := by
  rw [← inner_conj_symm, inner_innerSL_left]

/-- The Riesz isomorphism exchanges the arguments of the inner product. -/
theorem inner_toDual_toDual (x y : E) : ⟪toDual 𝕜 E x, toDual 𝕜 E y⟫_𝕜 = ⟪y, x⟫_𝕜 := by
  rw [StrongDual.inner_eq, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

end InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

open InnerProductSpace

omit [CompleteSpace E] in
/-- A functional is the combination of the functionals `⟪bᵢ, ·⟫` with its values on the basis as
coefficients. -/
theorem sum_apply_smul_innerSL (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E) :
    ∑ i, φ (b i) • innerSL 𝕜 (b i) = φ := by
  ext x
  conv_rhs => rw [← b.sum_repr' x]
  simp [mul_comm]

/-- The dual orthonormal basis of the strong dual, consisting of the functionals `⟪bᵢ, ·⟫`: the
image of `b` under the Riesz isomorphism, made linear by the conjugation of `b`, which fixes `b`. -/
protected def strongDual (b : OrthonormalBasis ι 𝕜 E) : OrthonormalBasis ι 𝕜 (StrongDual 𝕜 E) :=
  b.map (b.conjugation.trans (toDual 𝕜 E))

/-- The members of the dual orthonormal basis are the functionals `⟪bᵢ, ·⟫`. -/
@[simp] theorem strongDual_apply (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.strongDual i = innerSL 𝕜 (b i) := by
  rw [OrthonormalBasis.strongDual, OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
    conjugation_basis]
  ext x
  simp

/-- The coordinates of a functional in the dual orthonormal basis are its values on the basis. -/
@[simp] theorem strongDual_repr_apply (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E) (i : ι) :
    b.strongDual.repr φ i = φ (b i) := by
  rw [OrthonormalBasis.repr_apply_apply, strongDual_apply, inner_innerSL_left]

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
    have h := innerSL_apply_comp x (adjoint T)
    rw [adjoint_adjoint] at h
    exact h
  have h₂ : precomp 𝕜 T (InnerProductSpace.toDual 𝕜 F y) =
      InnerProductSpace.toDual 𝕜 E (adjoint T y) :=
    innerSL_apply_comp y T
  rw [h₁, h₂, InnerProductSpace.inner_toDual_toDual, InnerProductSpace.inner_toDual_toDual,
    adjoint_inner_left]

end ContinuousLinearMap
