/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Exponentials of symmetric operators

Let `A` be a bounded symmetric operator on a real Hilbert space `E`, and let `w t = exp (t A) v`.
The function `t ↦ ‖w t‖²` has derivative `2 ⟪A (w t), w t⟫`, and `t ↦ ⟪A (w t), w t⟫` has derivative
`2 ‖A (w t)‖² ≥ 0`. So `t ↦ ‖exp (t A) v‖²` is convex and lies above its tangent line at `t = 0`,
which gives `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`. In particular, if `0 ≤ ⟪A v, v⟫` then `exp A` does not
decrease the norm of `v`.

This is the estimate behind the characterization of minimal vectors of a real reductive linear
group as the vectors of least norm in their orbit (Böhm–Lafuente, Lemma 5.1).

For a subspace `𝔱` of pairwise commuting self-adjoint operators on a finite-dimensional space, a
common orthonormal eigenbasis `b` diagonalizes every `exp A`, `A ∈ 𝔱`: the `i`-th coordinate is
multiplied by `exp (α A i)`, where the eigenvalue `α A i` of `A` at `b i` depends linearly on `A`.
These weights describe the action of the split torus `exp 𝔱`.

## Main results

* `LinearMap.IsSymmetric.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq`:
  `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²` for a symmetric `A`.
* `LinearMap.IsSymmetric.norm_le_norm_exp_apply_of_inner_nonneg`: `‖v‖ ≤ ‖exp A v‖` when
  `0 ≤ ⟪A v, v⟫`; `LinearMap.IsSymmetric.norm_exp_smul_apply_le_of_inner_nonneg`: then
  `‖exp (t A) v‖` is nondecreasing for `0 ≤ t`.
* `LinearMap.IsSymmetric.apply_eq_zero_of_norm_exp_apply_le`,
  `LinearMap.IsSymmetric.apply_eq_zero_of_forall_norm_exp_smul_apply_le`: if `0 ≤ ⟪A v, v⟫` and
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E}

/-- The derivative of `t ↦ ‖exp (t A) v‖²`. -/
private theorem hasDerivAt_norm_exp_smul_apply_sq (A : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖exp (t • A) v‖ ^ 2)
      (2 * ⟪exp (t • A) (A v), exp (t • A) v⟫_ℝ) t := by
  simpa only [real_inner_comm] using (A.hasDerivAt_exp_smul_apply t v).norm_sq

/-- The derivative of `t ↦ ⟪A w, w⟫` for `w = exp (t A) v`, where `A w = exp (t A) (A v)`. -/
private theorem hasDerivAt_inner_exp_smul_apply (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (v : E)
    (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ⟪exp (t • A) (A v), exp (t • A) v⟫_ℝ)
      (2 * ‖exp (t • A) (A v)‖ ^ 2) t := by
  have h := (A.hasDerivAt_exp_smul_apply t (A v)).inner ℝ (A.hasDerivAt_exp_smul_apply t v)
  have hsymm : ⟪exp (t • A) (A (A v)), exp (t • A) v⟫_ℝ = ‖exp (t • A) (A v)‖ ^ 2 := by
    rw [← A.apply_exp_smul_apply, ← real_inner_self_eq_norm_sq]
    exact (hA _ _).trans (by rw [ContinuousLinearMap.coe_coe, A.apply_exp_smul_apply])
  rwa [hsymm, real_inner_self_eq_norm_sq, ← two_mul] at h

/-- The second order expansion of `t ↦ ‖exp (t A) v‖²` between `0` and `1`, by the mean value
theorem for this function and for its derivative. -/
private theorem exists_norm_exp_apply_sq_eq (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (v : E) :
    ∃ c > 0, ∃ t : ℝ,
      ‖exp A v‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ + c * ‖exp (t • A) (A v)‖ ^ 2 := by
  have h₁ := hasDerivAt_norm_exp_smul_apply_sq A v
  have h₂ := hA.hasDerivAt_inner_exp_smul_apply v
  obtain ⟨c, ⟨hc, -⟩, hc'⟩ := exists_hasDerivAt_eq_slope _ _ one_pos
    (HasDerivAt.continuousOn fun t _ ↦ h₁ t) fun t _ ↦ h₁ t
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope _ _ hc
    (HasDerivAt.continuousOn fun t _ ↦ h₂ t) fun t _ ↦ h₂ t
  simp only [zero_smul, one_smul, exp_zero, one_apply_eq_self, sub_zero, div_one] at hc' ht
  rw [eq_div_iff hc.ne'] at ht
  exact ⟨4 * c, by positivity, t, by linarith⟩

/-- **The exponential of a symmetric operator lies above its tangent line.** For a bounded symmetric
operator `A` on a real Hilbert space, `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`. -/
theorem norm_sq_add_two_mul_inner_le_norm_exp_apply_sq (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (v : E) : ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ ≤ ‖exp A v‖ ^ 2 := by
  obtain ⟨c, hc, t, h⟩ := hA.exists_norm_exp_apply_sq_eq v
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

/-- If `0 ≤ ⟪A v, v⟫` for a bounded symmetric operator `A` on a real Hilbert space, then `exp A`
does not decrease the norm of `v`. -/
theorem norm_le_norm_exp_apply_of_inner_nonneg (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : 0 ≤ ⟪A v, v⟫_ℝ) : ‖v‖ ≤ ‖exp A v‖ := by
  have h := hA.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- If `0 ≤ ⟪A v, v⟫` for a bounded symmetric operator `A` on a real Hilbert space, then `exp A`
increases the norm of `v` unless `A v = 0`. -/
theorem apply_eq_zero_of_norm_exp_apply_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : 0 ≤ ⟪A v, v⟫_ℝ) (h : ‖exp A v‖ ≤ ‖v‖) : A v = 0 := by
  obtain ⟨c, hc, t, he⟩ := hA.exists_norm_exp_apply_sq_eq v
  have h0 : c * ‖exp (t • A) (A v)‖ ^ 2 ≤ 0 := by linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hz : exp (t • A) (A v) = 0 := by
    simpa using pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right h0 hc)
      (sq_nonneg ‖exp (t • A) (A v)‖))
  rw [← (t • A).exp_neg_apply_exp_apply (A v), hz, map_zero]

/-- **Monotonicity along the exponential line.** If `0 ≤ ⟪A v, v⟫` for a bounded symmetric operator
`A` on a real Hilbert space, then `‖exp (t A) v‖` is nondecreasing for `0 ≤ t`. -/
theorem norm_exp_smul_apply_le_of_inner_nonneg (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : 0 ≤ ⟪A v, v⟫_ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖exp (s • A) v‖ ≤ ‖exp (t • A) v‖ := by
  have hsmul (c : ℝ) : ((c • A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    ((IsSelfAdjoint.all c).smul hA.isSelfAdjoint).isSymmetric
  have hin (c : ℝ) (w : E) : ⟪(c • A) w, w⟫_ℝ = c * ⟪A w, w⟫_ℝ := by
    rw [smul_apply, real_inner_smul_left]
  rcases hs.eq_or_lt with rfl | hs
  · simpa using (hsmul t).norm_le_norm_exp_apply_of_inner_nonneg
      (by rw [hin]; exact mul_nonneg hst hv)
  -- `⟪A w, w⟫` is nonnegative at `w = exp (s A) v`: otherwise the norm would decrease before `s`.
  set w := exp (s • A) v
  have h1 := (hsmul s).norm_le_norm_exp_apply_of_inner_nonneg (v := v)
    (by rw [hin]; exact mul_nonneg hs.le hv)
  have h2 := (hsmul (-s)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, neg_smul, ContinuousLinearMap.exp_neg_apply_exp_apply] at h2
  have h3 : 0 ≤ ⟪A w, w⟫_ℝ := by
    refine nonneg_of_mul_nonneg_right (a := s) ?_ hs
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have h4 := (hsmul (t - s)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, ← A.exp_add_smul_apply, sub_add_cancel] at h4
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h4)
  exact le_add_of_nonneg_right (by positivity [mul_nonneg (sub_nonneg.2 hst) h3])

/-- If `0 ≤ ⟪A v, v⟫` for a bounded symmetric operator `A` on a real Hilbert space and
`‖exp (t A) v‖` is bounded for `0 ≤ t`, then `A v = 0`. -/
theorem apply_eq_zero_of_forall_norm_exp_smul_apply_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : 0 ≤ ⟪A v, v⟫_ℝ) {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ C) : A v = 0 := by
  have hsmul (c : ℝ) : ((c • A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    ((IsSelfAdjoint.all c).smul hA.isSelfAdjoint).isSymmetric
  have hin (c : ℝ) (w : E) : ⟪(c • A) w, w⟫_ℝ = c * ⟪A w, w⟫_ℝ := by
    rw [smul_apply, real_inner_smul_left]
  -- At `w = exp A v` the tangent line is bounded above for `0 ≤ t`, so its slope is at most `0`.
  set w := exp A v
  have hw1 : w = exp ((1 : ℝ) • A) v := by rw [one_smul]
  have hslope : ⟪A w, w⟫_ℝ ≤ 0 := by
    by_contra! hpos
    set t := C ^ 2 / ⟪A w, w⟫_ℝ
    have : 0 ≤ t := by positivity
    have h := (hsmul t).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
    rw [hin, hw1, ← A.exp_add_smul_apply, ← hw1, div_mul_cancel₀ _ hpos.ne'] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hC (t + 1) (by positivity)) 2
    have hw0 : 0 < ‖w‖ ^ 2 := by
      have : w ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      positivity
    nlinarith [sq_nonneg C]
  refine hA.apply_eq_zero_of_norm_exp_apply_le hv ?_
  have h := (hsmul (-1)).norm_sq_add_two_mul_inner_le_norm_exp_apply_sq w
  rw [hin, neg_one_smul, ContinuousLinearMap.exp_neg_apply_exp_apply] at h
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
