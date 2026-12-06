/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

/-!
# Eigenspaces of an operator diagonal in a Hilbert basis

Let `b` be a Hilbert basis of an inner product space `E` and let `T` be a bounded operator on `E`
that is diagonal in it, `T bᵢ = aᵢ • bᵢ` for every `i`. Then `T` multiplies the `i`-th coordinate
of every vector by `aᵢ` (`HilbertBasis.inner_apply_of_apply_eq_smul`), so a vector is an
eigenvector of `T` for `μ` exactly when its coordinates vanish at the indices with `aᵢ ≠ μ`
(`HilbertBasis.mem_eigenspace_iff_forall_inner_eq_zero`). Hence the `μ`-eigenspace of `T` is the
closed span of the basis vectors of eigenvalue `μ`
(`HilbertBasis.eigenspace_eq_topologicalClosure_span_image`), and their span when only finitely
many basis vectors have eigenvalue `μ` (`HilbertBasis.eigenspace_eq_span_image`). In particular the
**multiplicity** of `μ`, the dimension of its eigenspace, is the number of basis vectors of
eigenvalue `μ` (`HilbertBasis.finrank_eigenspace_eq_ncard`); when there are infinitely many, both
sides are `0`.

Neither symmetry of `T` nor distinctness of the `aᵢ` is assumed. This is the Hilbert-space form of
`Module.Basis.eigenspace_eq_span_image` and `Module.Basis.finrank_eigenspace_eq_card` for an
algebraic basis. It applies to the orthonormal eigenbases of compact self-adjoint operators, in
which the multiplicities of the eigenvalues can be read off the listing of the eigenvalues.
-/

public section

open Module Module.End
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] E} {a : ι → 𝕜}

/-- **An operator diagonal in a Hilbert basis scales the coordinates**: if `T bᵢ = aᵢ • bᵢ` for
every `i`, then the `i`-th coordinate of `T x` is `aᵢ` times that of `x`. -/
theorem inner_apply_of_apply_eq_smul (hT : ∀ i, T (b i) = a i • b i) (x : E) (i : ι) :
    ⟪b i, T x⟫_𝕜 = a i * ⟪b i, x⟫_𝕜 := by
  have h := (b.hasSum_inner_smul_apply T x).mapL (innerSL 𝕜 (b i))
  refine h.unique (hasSum_single i fun j hj ↦ ?_) |>.trans ?_
  · simp [hT, b.orthonormal.inner_eq_zero (Ne.symm hj)]
  · simp [hT, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one, mul_comm]

/-- **The eigenvectors of an operator diagonal in a Hilbert basis**: if `T bᵢ = aᵢ • bᵢ` for every
`i`, then `x` is an eigenvector of `T` for `μ` (or zero) exactly when its coordinates vanish at
every index with `aᵢ ≠ μ`. -/
theorem mem_eigenspace_iff_forall_inner_eq_zero (hT : ∀ i, T (b i) = a i • b i) {μ : 𝕜}
    {x : E} :
    x ∈ eigenspace (T : E →ₗ[𝕜] E) μ ↔ ∀ i, a i ≠ μ → ⟪b i, x⟫_𝕜 = 0 := by
  rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx i hi
    have h := b.inner_apply_of_apply_eq_smul hT x i
    rw [hx, inner_smul_right] at h
    exact (mul_eq_mul_right_iff.1 h).resolve_left (Ne.symm hi)
  · intro hx
    rw [← sub_eq_zero]
    refine b.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    rw [← inner_conj_symm, inner_sub_right, inner_smul_right,
      b.inner_apply_of_apply_eq_smul hT, ← sub_mul]
    rcases eq_or_ne (a i) μ with h | h
    · rw [h, sub_self, zero_mul, map_zero]
    · rw [hx i h, mul_zero, map_zero]

/-- **The eigenspaces of an operator diagonal in a Hilbert basis**: if `T bᵢ = aᵢ • bᵢ` for every
`i`, then the `μ`-eigenspace of `T` is the closed span of the basis vectors `bᵢ` with
`aᵢ = μ`. -/
theorem eigenspace_eq_topologicalClosure_span_image (hT : ∀ i, T (b i) = a i • b i) (μ : 𝕜) :
    eigenspace (T : E →ₗ[𝕜] E) μ = (Submodule.span 𝕜 (b '' {i | a i = μ})).topologicalClosure := by
  have hc : {i | a i = μ} = {i | a i ≠ μ}ᶜ := by
    ext i
    simp
  rw [hc, ← b.orthogonal_span_image]
  ext x
  rw [b.mem_eigenspace_iff_forall_inner_eq_zero hT, Submodule.mem_orthogonal]
  constructor
  · intro hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact hx i hi
    | zero => exact inner_zero_left x
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
  · exact fun hx i hi ↦ hx _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- **The eigenspaces of an operator diagonal in a Hilbert basis, finite case**: if
`T bᵢ = aᵢ • bᵢ` for every `i` and only finitely many `aᵢ` equal `μ`, then the `μ`-eigenspace of
`T` is the span of the basis vectors `bᵢ` with `aᵢ = μ`. -/
theorem eigenspace_eq_span_image (hT : ∀ i, T (b i) = a i • b i) {μ : 𝕜}
    (hμ : {i | a i = μ}.Finite) :
    eigenspace (T : E →ₗ[𝕜] E) μ = Submodule.span 𝕜 (b '' {i | a i = μ}) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (b '' {i | a i = μ})) :=
    FiniteDimensional.span_of_finite 𝕜 (hμ.image b)
  rw [b.eigenspace_eq_topologicalClosure_span_image hT,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- **The multiplicities of an operator diagonal in a Hilbert basis**: if `T bᵢ = aᵢ • bᵢ` for every
`i`, then the dimension of the `μ`-eigenspace of `T` is the number of indices `i` with `aᵢ = μ`.
When there are infinitely many such indices, the eigenspace is infinite-dimensional and both sides
are `0`. -/
theorem finrank_eigenspace_eq_ncard (hT : ∀ i, T (b i) = a i • b i) (μ : 𝕜) :
    finrank 𝕜 (eigenspace (T : E →ₗ[𝕜] E) μ) = {i | a i = μ}.ncard := by
  by_cases hμ : {i | a i = μ}.Finite
  · rw [b.eigenspace_eq_span_image hT hμ, b.finrank_span_image]
  rw [Set.Infinite.ncard hμ]
  refine finrank_of_not_finite fun hfin ↦ hμ ?_
  -- The basis vectors of eigenvalue `μ` form an infinite linearly independent family in the
  -- eigenspace.
  have hmem (i : {i | a i = μ}) : b i ∈ eigenspace (T : E →ₗ[𝕜] E) μ := by
    rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, hT, i.property]
  have hli : LinearIndependent 𝕜 fun i : {i | a i = μ} ↦
      (⟨b i, hmem i⟩ : eigenspace (T : E →ₗ[𝕜] E) μ) :=
    LinearIndependent.of_comp (eigenspace (T : E →ₗ[𝕜] E) μ).subtype
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  exact Set.finite_coe_iff.1 hli.finite

end HilbertBasis
