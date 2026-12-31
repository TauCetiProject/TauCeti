/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.InnerProductSpace.Conjugation
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# The dual Hilbert space

The strong dual of an inner product space `E` is a Hilbert space for the operator norm, whether or
not `E` is complete. Its inner product is transported along the Riesz isomorphism of the completion
of `E`, which is conjugate-linear, so the two arguments are exchanged: `⟪⟪x, ·⟫, ⟪y, ·⟫⟫ = ⟪y, x⟫`.
If `E` is complete, this is the inner product transported along `InnerProductSpace.toDual 𝕜 E`. The
functionals `⟪bᵢ, ·⟫` of a finite orthonormal basis `b` of `E` form the dual orthonormal basis.

The adjoint of the transpose `φ ↦ φ ∘ T` of a bounded operator `T` between Hilbert spaces is the
transpose of the adjoint of `T`.

## Main declarations

* `InnerProductSpace.instStrongDual`: the inner product on `StrongDual 𝕜 E`, for the operator norm,
  with `StrongDual.inner_def`, `InnerProductSpace.inner_innerSL_left` and, on a Hilbert space,
  `StrongDual.inner_eq_inner_toDual_symm`.
* `OrthonormalBasis.strongDualBasis`: the dual orthonormal basis, with the expansion
  `OrthonormalBasis.sum_apply_smul_innerSL` of a functional.
* `ContinuousLinearMap.adjoint_precomp`: for operators between Hilbert spaces, transposes
  commute with adjoints.
-/

public section

noncomputable section

open UniformSpace
open scoped InnerProductSpace

namespace InnerProductSpace

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The vector of the completion of `E` that represents a functional on `E` is determined by its
inner products with the vectors of `E`. -/
private theorem toDual_symm_fromCompletion_eq {φ : StrongDual 𝕜 E} {v : Completion E}
    (h : ∀ x : E, φ x = ⟪v, (x : Completion E)⟫_𝕜) :
    (toDual 𝕜 (Completion E)).symm φ.fromCompletion = v := by
  rw [LinearIsometryEquiv.symm_apply_eq, toDual_eq_innerSL]
  exact φ.fromCompletion_unique _ fun x ↦ by rw [innerSL_apply_apply, h]

/-- The vector of the completion of `E` that represents `φ` has inner product `φ x` with `x : E`. -/
private theorem inner_toDual_symm_fromCompletion (φ : StrongDual 𝕜 E) (x : E) :
    ⟪(toDual 𝕜 (Completion E)).symm φ.fromCompletion, (x : Completion E)⟫_𝕜 = φ x := by
  rw [toDual_symm_apply, ContinuousLinearMap.fromCompletion_apply_coe]

/-- The strong dual of an inner product space is a Hilbert space for the operator norm. The inner
product of two functionals is that of the vectors representing them in the completion of the space,
in the opposite order. -/
instance instStrongDual : InnerProductSpace 𝕜 (StrongDual 𝕜 E) where
  inner φ ψ := ⟪(toDual 𝕜 (Completion E)).symm ψ.fromCompletion,
    (toDual 𝕜 (Completion E)).symm φ.fromCompletion⟫_𝕜
  norm_sq_eq_re_inner φ := by
    rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map,
      ContinuousLinearMap.norm_fromCompletion]
  conj_inner_symm φ ψ := inner_conj_symm _ _
  add_left φ ψ χ := by
    rw [← inner_add_right, toDual_symm_fromCompletion_eq (φ := φ + ψ) fun x ↦ ?_]
    rw [inner_add_left, inner_toDual_symm_fromCompletion, inner_toDual_symm_fromCompletion,
      add_apply]
  smul_left φ ψ r := by
    rw [← inner_smul_right, toDual_symm_fromCompletion_eq (φ := r • φ) fun x ↦ ?_]
    rw [inner_smul_left, inner_toDual_symm_fromCompletion, RCLike.conj_conj, smul_apply,
      smul_eq_mul]

/-- The inner product of two functionals is that of the vectors representing them in the completion,
in the opposite order. On a Hilbert space the completion is not needed, by
`StrongDual.inner_eq_inner_toDual_symm`. -/
theorem _root_.StrongDual.inner_def (φ ψ : StrongDual 𝕜 E) :
    ⟪φ, ψ⟫_𝕜 = ⟪(toDual 𝕜 (Completion E)).symm ψ.fromCompletion,
      (toDual 𝕜 (Completion E)).symm φ.fromCompletion⟫_𝕜 := (rfl)

/-- The inner product with the functional `⟪x, ·⟫` in the first argument is evaluation at `x`. -/
@[simp] theorem inner_innerSL_left (x : E) (φ : StrongDual 𝕜 E) :
    ⟪innerSL 𝕜 x, φ⟫_𝕜 = φ x := by
  have h : (toDual 𝕜 (Completion E)).symm (innerSL 𝕜 x).fromCompletion = (x : Completion E) :=
    toDual_symm_fromCompletion_eq fun y ↦ by rw [innerSL_apply_apply, Completion.inner_coe]
  rw [StrongDual.inner_def, h, inner_toDual_symm_fromCompletion]

/-- The inner product with the functional `⟪x, ·⟫` in the second argument is the conjugate of
evaluation at `x`. -/
@[simp] theorem inner_innerSL_right (x : E) (φ : StrongDual 𝕜 E) :
    ⟪φ, innerSL 𝕜 x⟫_𝕜 = starRingEnd 𝕜 (φ x) := by
  rw [← inner_conj_symm, inner_innerSL_left]

end Seminormed

/-- The strong dual of a normed inner product space is an inner product space, for the seminormed
group underlying the normed group `ContinuousLinearMap.toNormedAddCommGroup`. This is the instance
`InnerProductSpace.instStrongDual`. Found through that instance, it needs a nested search inside a
unification problem, for the seminormed group and the inner product of `E`. The search for the inner
product or the topology of a tensor product with `StrongDual 𝕜 E` as a factor already solves a
pending instance, so it exceeds the default `maxSynthPendingDepth` and fails without this
shortcut. -/
instance instStrongDualOfNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    @InnerProductSpace 𝕜 (StrongDual 𝕜 E) _
      ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

section TensorProduct

open scoped TensorProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The tensor product `E ⊗ StrongDual 𝕜 F` is a normed group, a shortcut like
`InnerProductSpace.instStrongDualOfNormedAddCommGroup`. With
`InnerProductSpace.instTensorProductStrongDual` it makes the norm and the inner product available
on tensor products with `E ⊗ StrongDual 𝕜 F` as a factor. -/
instance instNormedAddCommGroupTensorProductStrongDual :
    NormedAddCommGroup (E ⊗[𝕜] StrongDual 𝕜 F) :=
  inferInstance

/-- The tensor product `E ⊗ StrongDual 𝕜 F` is an inner product space, a shortcut like
`InnerProductSpace.instStrongDualOfNormedAddCommGroup`. -/
instance instTensorProductStrongDual : InnerProductSpace 𝕜 (E ⊗[𝕜] StrongDual 𝕜 F) :=
  inferInstance

end TensorProduct

/-- On a Hilbert space, the inner product of two functionals is that of their Riesz
representatives, in the opposite order. -/
theorem _root_.StrongDual.inner_eq_inner_toDual_symm {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (φ ψ : StrongDual 𝕜 E) :
    ⟪φ, ψ⟫_𝕜 = ⟪(toDual 𝕜 E).symm ψ, (toDual 𝕜 E).symm φ⟫_𝕜 := by
  rw [toDual_symm_apply, ← inner_innerSL_left, innerSL_toDual_symm]

end InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

open InnerProductSpace

/-- For a finite orthonormal basis `b`, a functional is the combination of the functionals `⟪bᵢ, ·⟫`
with its values on the basis as coefficients. -/
theorem sum_apply_smul_innerSL (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E) :
    ∑ i, φ (b i) • innerSL 𝕜 (b i) = φ := by
  ext x
  conv_rhs => rw [← b.sum_repr' x]
  simp [mul_comm]

/-- The dual orthonormal basis of the strong dual, consisting of the functionals `⟪bᵢ, ·⟫`: the
image of `b` under the Riesz isomorphism, made linear by the conjugation of `b`, which fixes `b`. -/
protected def strongDualBasis (b : OrthonormalBasis ι 𝕜 E) :
    OrthonormalBasis ι 𝕜 (StrongDual 𝕜 E) :=
  haveI := b.toBasis.finiteDimensional_of_finite
  haveI := FiniteDimensional.completeSpace 𝕜 E
  b.map (b.conjugation.trans (toDual 𝕜 E))

/-- The members of the dual orthonormal basis are the functionals `⟪bᵢ, ·⟫`. -/
@[simp] theorem strongDualBasis_apply (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.strongDualBasis i = innerSL 𝕜 (b i) := by
  have := b.toBasis.finiteDimensional_of_finite
  have := FiniteDimensional.completeSpace 𝕜 E
  rw [OrthonormalBasis.strongDualBasis, OrthonormalBasis.map_apply,
    LinearIsometryEquiv.trans_apply, conjugation_basis, toDual_eq_innerSL]

/-- The coordinates of a functional in the dual orthonormal basis are its values on the basis. -/
@[simp] theorem strongDualBasis_repr_apply (b : OrthonormalBasis ι 𝕜 E) (φ : StrongDual 𝕜 E)
    (i : ι) :
    b.strongDualBasis.repr φ i = φ (b i) := by
  rw [OrthonormalBasis.repr_apply_apply, strongDualBasis_apply, inner_innerSL_left]

end OrthonormalBasis

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The adjoint of the transpose of a bounded operator between Hilbert spaces is the transpose of
its adjoint. -/
@[simp] theorem adjoint_precomp (T : E →L[𝕜] F) :
    adjoint (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = precomp 𝕜 (adjoint T) := by
  refine ((eq_adjoint_iff _ _).2 fun φ ψ ↦ ?_).symm
  obtain ⟨x, rfl⟩ : ∃ x, innerSL 𝕜 x = φ := ⟨_, InnerProductSpace.innerSL_toDual_symm φ⟩
  obtain ⟨y, rfl⟩ : ∃ y, innerSL 𝕜 y = ψ := ⟨_, InnerProductSpace.innerSL_toDual_symm ψ⟩
  rw [precomp_apply, precomp_apply, innerSL_apply_comp, innerSL_apply_comp,
    adjoint_adjoint, InnerProductSpace.inner_innerSL_left, InnerProductSpace.inner_innerSL_left,
    innerSL_apply_apply, innerSL_apply_apply, adjoint_inner_left]

end ContinuousLinearMap
