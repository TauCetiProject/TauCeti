/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Exponentials of symmetric operators

Let `A` be a symmetric operator on a finite-dimensional real inner product space `E`. In an
orthonormal eigenbasis of `A`, with eigenvalues `λᵢ` and coordinates `cᵢ` of `v`, one has
`‖exp A v‖² = ∑ᵢ e^{2λᵢ} cᵢ²`, `⟪A v, v⟫ = ∑ᵢ λᵢ cᵢ²` and `‖v‖² = ∑ᵢ cᵢ²`. The scalar
inequality `1 + 2λ ≤ e^{2λ}` therefore gives `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`: the convex
function `t ↦ ‖exp (t A) v‖²` lies above its tangent line at `t = 0`. In particular, if
`⟪A v, v⟫ = 0` then `exp A` does not decrease the norm of `v`.

This is the estimate behind the characterization of minimal vectors of a real reductive linear
group as the vectors of least norm in their orbit (Böhm–Lafuente, Lemma 5.1).

For a subspace `𝔱` of pairwise commuting self-adjoint operators, a common orthonormal eigenbasis
`b` diagonalizes every `exp A`, `A ∈ 𝔱`: the `i`-th coordinate is multiplied by `exp (α A i)`, where
the eigenvalue `α A i` of `A` at `b i` depends linearly on `A`. These weights describe the action of
the split torus `exp 𝔱`.

## Main results

* `LinearMap.IsSymmetric.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq`:
  `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²` for a symmetric `A`.
* `LinearMap.IsSymmetric.norm_le_norm_exp_apply_of_inner_eq_zero`: `‖v‖ ≤ ‖exp A v‖` when
  `⟪A v, v⟫ = 0`.
* `Submodule.exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute`: `exp 𝔱` acts
  diagonally, by exponentials of linear weights, in a common orthonormal eigenbasis of a commuting
  subspace `𝔱` of self-adjoint operators.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Lemma 5.1.
-/

public section

open NormedSpace
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E}

/-- **The exponential of a symmetric operator lies above its tangent line.** For a symmetric
operator `A` on a finite-dimensional real inner product space,
`‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`. -/
theorem norm_sq_add_two_mul_inner_le_norm_exp_apply_sq (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (v : E) : ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ ≤ ‖exp A v‖ ^ 2 := by
  set b := hA.eigenvectorBasis rfl
  set μ := hA.eigenvalues rfl
  have hAb (i : Fin (Module.finrank ℝ E)) : A (b i) = μ i • b i := by
    rw [← ContinuousLinearMap.coe_coe, hA.apply_eigenvectorBasis rfl i, RCLike.ofReal_real_eq_id,
      id_eq]
  have hexp : ((exp A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    hA.isSelfAdjoint.exp.isSymmetric
  -- the coordinates of `A v` and `exp A v` in the eigenbasis
  have hcA (i : Fin (Module.finrank ℝ E)) : ⟪b i, A v⟫_ℝ = μ i * ⟪b i, v⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, ← hA, ContinuousLinearMap.coe_coe, hAb,
      real_inner_smul_left]
  have hcexp (i : Fin (Module.finrank ℝ E)) :
      ⟪b i, exp A v⟫_ℝ = Real.exp (μ i) * ⟪b i, v⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, ← hexp, ContinuousLinearMap.coe_coe,
      A.exp_apply_of_apply_eq_smul (hAb i), ← Real.exp_eq_exp_ℝ, real_inner_smul_left]
  have hinner : ⟪A v, v⟫_ℝ = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hcA]; ring
  rw [← b.sum_sq_inner_right v, ← b.sum_sq_inner_right (exp A v), hinner, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hcexp, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * μ i)) (sq_nonneg ⟪b i, v⟫_ℝ)]

/-- If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a finite-dimensional real inner product
space, then `exp A` does not decrease the norm of `v`. -/
theorem norm_le_norm_exp_apply_of_inner_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) : ‖v‖ ≤ ‖exp A v‖ := by
  have h := hA.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq v
  rw [hv, mul_zero, add_zero] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end LinearMap.IsSymmetric

namespace Submodule

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype κ]

/-- **Simultaneous diagonalization of exponentials.** Let `𝔱` be a subspace of pairwise commuting
self-adjoint operators on a finite-dimensional real inner product space. There are an orthonormal
basis `b` and a linear map `α` from operators to weights such that every `A ∈ 𝔱` has eigenvector
`b i` with eigenvalue `α A i`, and `exp A` multiplies the `i`-th coordinate in `b` by
`Real.exp (α A i)`. -/
theorem exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute
    {𝔱 : Submodule ℝ (E →L[ℝ] E)} (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (E →L[ℝ] E)).Pairwise Commute) (hκ : Fintype.card κ = Module.finrank ℝ E) :
    ∃ (b : OrthonormalBasis κ ℝ E) (α : (E →L[ℝ] E) →ₗ[ℝ] κ → ℝ),
      (∀ A ∈ 𝔱, ∀ i, A (b i) = α A i • b i) ∧
        ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i := by
  obtain ⟨b, μ, hμ⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (T := fun A : 𝔱 ↦ (A.val : E →ₗ[ℝ] E)) (fun A ↦ (hs A A.property).isSymmetric)
      (fun A B hAB ↦ ContinuousLinearMap.coe_injective.eq_iff.2
        (hC A.property B.property (Subtype.coe_injective.ne hAB))) hκ
  -- The weights are `α A i = ⟪b i, A (b i)⟫`, which is linear in `A`.
  obtain ⟨α, hα⟩ : ∃ α : (E →L[ℝ] E) →ₗ[ℝ] κ → ℝ, ∀ A ∈ 𝔱, ∀ i, A (b i) = α A i • b i := by
    refine ⟨LinearMap.pi fun i ↦ (innerSL ℝ (b i)).toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℝ E (b i)).toLinearMap, fun A hA i ↦ ?_⟩
    have hAi : A (b i) = μ ⟨A, hA⟩ i • b i := hμ ⟨A, hA⟩ i
    simp [hAi, real_inner_smul_right]
  refine ⟨b, α, hα, fun A hA v i ↦ ?_⟩
  have hsymm := (hs A hA).exp.isSymmetric (b i) v
  rw [ContinuousLinearMap.coe_coe, A.exp_apply_of_apply_eq_smul (hα A hA i)] at hsymm
  simp [b.repr_apply_apply, ← hsymm, real_inner_smul_left, Real.exp_eq_exp_ℝ]

end Submodule
