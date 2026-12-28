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
  `⟪A v, v⟫ = 0`; `LinearMap.IsSymmetric.norm_exp_smul_apply_le_of_inner_eq_zero`: then
  `‖exp (t A) v‖` is nondecreasing for `0 ≤ t`.
* `LinearMap.IsSymmetric.apply_eq_zero_of_norm_exp_apply_le`,
  `LinearMap.IsSymmetric.apply_eq_zero_of_forall_norm_exp_smul_apply_le`: if `⟪A v, v⟫ = 0` and
  either `‖exp A v‖ ≤ ‖v‖` or `‖exp (t A) v‖` is bounded for `0 ≤ t`, then `A v = 0`.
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

/-- In an orthonormal eigenbasis of `A` with eigenvalues `μ i`, the excess of `‖exp A v‖²` over its
tangent line at `0` is `∑ i, (exp (2 * μ i) - 1 - 2 * μ i) * ⟪b i, v⟫²`. -/
private theorem exists_norm_exp_apply_sq_eq (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (v : E) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (μ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, ⟪b i, A v⟫_ℝ = μ i * ⟪b i, v⟫_ℝ) ∧
      ‖exp A v‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ +
        ∑ i, (Real.exp (2 * μ i) - 1 - 2 * μ i) * ⟪b i, v⟫_ℝ ^ 2 := by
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
  refine ⟨b, μ, hcA, ?_⟩
  rw [← b.sum_sq_inner_right v, ← b.sum_sq_inner_right (exp A v), hinner, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcexp, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  ring

private theorem exp_sub_one_sub_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

/-- **The exponential of a symmetric operator lies above its tangent line.** For a symmetric
operator `A` on a finite-dimensional real inner product space,
`‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`. -/
theorem norm_sq_add_two_mul_inner_le_norm_exp_apply_sq (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (v : E) : ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ ≤ ‖exp A v‖ ^ 2 := by
  obtain ⟨b, μ, -, h⟩ := hA.exists_norm_exp_apply_sq_eq v
  rw [h]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ ↦
    mul_nonneg (exp_sub_one_sub_nonneg _) (sq_nonneg _)

/-- If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a finite-dimensional real inner product
space, then `exp A` does not decrease the norm of `v`. -/
theorem norm_le_norm_exp_apply_of_inner_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) : ‖v‖ ≤ ‖exp A v‖ := by
  have h := hA.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq v
  rw [hv, mul_zero, add_zero] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a finite-dimensional real inner product
space, then `exp A` increases the norm of `v` unless `A v = 0`. -/
theorem apply_eq_zero_of_norm_exp_apply_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) (h : ‖exp A v‖ ≤ ‖v‖) : A v = 0 := by
  obtain ⟨b, μ, hμ, he⟩ := hA.exists_norm_exp_apply_sq_eq v
  have hnonneg (i) (_ : i ∈ Finset.univ) :
      0 ≤ (Real.exp (2 * μ i) - 1 - 2 * μ i) * ⟪b i, v⟫_ℝ ^ 2 :=
    mul_nonneg (exp_sub_one_sub_nonneg _) (sq_nonneg _)
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 (le_antisymm
    (by linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]) (Finset.sum_nonneg hnonneg))
  refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) b.toBasis fun i ↦ ?_
  rw [b.coe_toBasis, inner_zero_right, hμ, mul_eq_zero]
  refine (mul_eq_zero.1 (hsum i (Finset.mem_univ i))).imp (fun h0 ↦ ?_)
    (pow_eq_zero_iff two_ne_zero).1
  by_contra hne
  linarith [Real.add_one_lt_exp (mul_ne_zero two_ne_zero hne)]

private theorem exp_neg_smul_apply_exp_smul_apply (A : E →L[ℝ] E) (s : ℝ) (v : E) :
    exp ((-s) • A) (exp (s • A) v) = v := by
  rw [← A.exp_add_smul_apply, neg_add_cancel, zero_smul, exp_zero, one_apply_eq_self]

/-- **Monotonicity along the exponential line.** If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a
finite-dimensional real inner product space, then `‖exp (t A) v‖` is nondecreasing for `0 ≤ t`. -/
theorem norm_exp_smul_apply_le_of_inner_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖exp (s • A) v‖ ≤ ‖exp (t • A) v‖ := by
  have hsmul (c : ℝ) : ((c • A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    ((IsSelfAdjoint.all c).smul hA.isSelfAdjoint).isSymmetric
  have hin (c : ℝ) (w : E) : ⟪(c • A) w, w⟫_ℝ = c * ⟪A w, w⟫_ℝ := by
    rw [smul_apply, real_inner_smul_left]
  rcases hs.eq_or_lt with rfl | hs
  · simpa using (hsmul t).norm_le_norm_exp_apply_of_inner_eq_zero (by rw [hin, hv, mul_zero])
  -- `⟪A w, w⟫` is nonnegative at `w = exp (s A) v`: otherwise the norm would decrease before `s`.
  set w := exp (s • A) v
  have h1 := (hsmul s).norm_le_norm_exp_apply_of_inner_eq_zero (v := v) (by rw [hin, hv, mul_zero])
  have h2 := (hsmul (-s)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, exp_neg_smul_apply_exp_smul_apply] at h2
  have h3 : 0 ≤ ⟪A w, w⟫_ℝ := by
    refine nonneg_of_mul_nonneg_right (a := s) ?_ hs
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have h4 := (hsmul (t - s)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, ← A.exp_add_smul_apply, sub_add_cancel] at h4
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h4)
  exact le_add_of_nonneg_right (by positivity [mul_nonneg (sub_nonneg.2 hst) h3])

/-- If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a finite-dimensional real inner product space
and `‖exp (t A) v‖` is bounded for `0 ≤ t`, then `A v = 0`. -/
theorem apply_eq_zero_of_forall_norm_exp_smul_apply_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ C) : A v = 0 := by
  have hsmul (c : ℝ) : ((c • A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    ((IsSelfAdjoint.all c).smul hA.isSelfAdjoint).isSymmetric
  have hin (c : ℝ) (w : E) : ⟪(c • A) w, w⟫_ℝ = c * ⟪A w, w⟫_ℝ := by
    rw [smul_apply, real_inner_smul_left]
  -- At `w = exp A v` the tangent line is bounded above for `0 ≤ t`, so its slope is at most `0`.
  set w := exp A v with hw
  have hw1 : w = exp ((1 : ℝ) • A) v := by rw [one_smul]
  have hslope : ⟪A w, w⟫_ℝ ≤ 0 := by
    by_contra! hpos
    set t := C ^ 2 / ⟪A w, w⟫_ℝ
    have ht : 0 ≤ t := by positivity
    have h := (hsmul t).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
    rw [hin, hw1, ← A.exp_add_smul_apply, ← hw1, div_mul_cancel₀ _ hpos.ne'] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hC (t + 1) (by positivity)) 2
    have hw0 : 0 < ‖w‖ ^ 2 := by
      have : w ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      positivity
    nlinarith [sq_nonneg C]
  refine hA.apply_eq_zero_of_norm_exp_apply_le hv ?_
  have h := (hsmul (-1)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, hw1, exp_neg_smul_apply_exp_smul_apply, ← hw1] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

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
