/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Ky Fan's minimum principle orthogonal to a bottom eigenvector

Let `T` be a symmetric operator on an `n`-dimensional inner product space, with eigenvalues
`λ₀ ≥ ⋯ ≥ λₙ₋₁`, and let `e ≠ 0` be an eigenvector of `T` for an eigenvalue `μ ≤ λₙ₋₁`, so that
`μ = λₙ₋₁`. For `k + 1 ≤ n`, the least value of `∑ᵢ re ⟪T wᵢ, wᵢ⟫` over orthonormal families
`w₀, …, wₖ₋₁` orthogonal to `e` is `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`, the sum of the `k` smallest eigenvalues
after the one belonging to `e`. For a positive operator and a kernel vector `e` this applies
with `μ = 0`.

The lower bound is Ky Fan's minimum principle
(`LinearMap.IsSymmetric.sum_eigenvalues_rev_le_sum_re_inner_apply_self`) for the orthonormal
family `e/‖e‖, w₀, …, wₖ₋₁`, in which `e/‖e‖` contributes `μ`. The least value is attained by an
orthonormal family of `k` vectors in the part orthogonal to `e` of the span of the eigenvectors
of `λₙ₋₁₋ₖ, …, λₙ₋₁` (a subspace of dimension at least `k`): each of these `k + 1` eigenvalues
enters the sum with a weight in `[0, 1]`, the weights add up to `k`, and the others enter with
weight `0`.

## Main results

* `LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq`: the least value is
  `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, Theorem 3.2.1, p. 32.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, Theorem 13.4.1,
  p. 287.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- The sum of the `k + 1` smallest eigenvalues is `λₙ₋₁ + (λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ)`. -/
private theorem sum_eigenvalues_castLE_rev (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {k : ℕ}
    (hk : k + 1 ≤ n) :
    ∑ i : Fin (k + 1), hT.eigenvalues hn (Fin.castLE hk i).rev =
      hT.eigenvalues hn ⟨n - 1, by omega⟩ +
        ∑ i : Fin k, hT.eigenvalues hn ⟨n - 2 - i, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  have h₀ : (Fin.castLE hk (0 : Fin (k + 1))).rev = ⟨n - 1, by omega⟩ := by
    ext
    simp
  rw [h₀]
  refine congrArg _ (sum_congr rfl fun i _ ↦ congrArg _ (Fin.ext ?_))
  simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]
  omega

/-- Ky Fan's minimum principle for the family `e, w₀, …, wₖ₋₁`: if `T e = μ e` for a unit vector
`e` and `(wᵢ)` is an orthonormal family of `k` vectors orthogonal to `e`, then the sum of the
`k + 1` smallest eigenvalues of `T` is at most `μ + ∑ᵢ re ⟪T wᵢ, wᵢ⟫`. -/
private theorem sum_eigenvalues_castLE_rev_le (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {e : E} (he : ‖e‖ = 1) {μ : ℝ} (hTe : T e = (μ : 𝕜) • e) {k : ℕ} (hk : k + 1 ≤ n)
    {w : Fin k → E} (hw : Orthonormal 𝕜 w) (he0 : ∀ i, ⟪e, w i⟫_𝕜 = 0) :
    ∑ i : Fin (k + 1), hT.eigenvalues hn (Fin.castLE hk i).rev ≤
      μ + ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 := by
  have hcons : Orthonormal 𝕜 (Fin.cons e w : Fin (k + 1) → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases (Fin.cases ?_ fun j ↦ ?_) (fun i ↦ Fin.cases ?_ fun j ↦ ?_) i j
    · simp [inner_self_eq_norm_sq_to_K, he]
    · simp [he0, (Fin.succ_ne_zero j).symm]
    · simp [inner_eq_zero_symm.1 (he0 i), Fin.succ_ne_zero]
    · simpa using (orthonormal_iff_ite.1 hw) i j
  have h := hT.sum_eigenvalues_rev_le_sum_re_inner_apply_self hn hcons
  have hsum : ∑ i : Fin (k + 1),
      RCLike.re ⟪T ((Fin.cons e w : Fin (k + 1) → E) i), (Fin.cons e w : Fin (k + 1) → E) i⟫_𝕜 =
      μ + ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 := by
    simp [Fin.sum_univ_succ, hTe, inner_smul_left, inner_self_eq_norm_sq_to_K, he]
  rwa [Fintype.card_fin, ← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk, hsum] at h

/-- For a vector `e` and `k + 1 ≤ n`, some orthonormal family of `k` vectors orthogonal to `e` has
`∑ᵢ re ⟪T wᵢ, wᵢ⟫` at most the sum of the `k + 1` smallest eigenvalues of `T` minus the smallest
one: take an orthonormal family in the part orthogonal to `e` of the span of their
eigenvectors. -/
private theorem exists_orthonormal_sum_le_sum_eigenvalues_castLE_rev_sub (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (e : E) {k : ℕ} (hk : k + 1 ≤ n) :
    ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ (∀ i, ⟪e, w i⟫_𝕜 = 0) ∧
      ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 ≤
        ∑ i : Fin (k + 1), hT.eigenvalues hn (Fin.castLE hk i).rev -
          hT.eigenvalues hn ⟨n - 1, by omega⟩ := by
  set b := hT.eigenvectorBasis hn
  set lam := hT.eigenvalues hn
  have hinj : Function.Injective fun i : Fin (k + 1) ↦ (Fin.castLE hk i).rev :=
    Fin.rev_injective.comp (Fin.castLE_injective hk)
  set J : Finset (Fin n) := univ.image fun i : Fin (k + 1) ↦ (Fin.castLE hk i).rev
  have hJ : #J = k + 1 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  -- `W = span {bⱼ : j ∈ J} ⊓ eᗮ` has dimension at least `k`
  have hW : k ≤ finrank 𝕜 ↥(b.spanIndices ↑J ⊓ (𝕜 ∙ e)ᗮ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (b.spanIndices ↑J) (𝕜 ∙ e)ᗮ
    have h2 := (𝕜 ∙ e).finrank_add_finrank_orthogonal
    have h3 := finrank_span_le_card (R := 𝕜) ({e} : Set E)
    have h4 := Submodule.finrank_le (b.spanIndices ↑J ⊔ (𝕜 ∙ e)ᗮ)
    rw [b.finrank_spanIndices, hJ] at h1
    simp only [Set.toFinset_singleton, card_singleton] at h3
    omega
  set W := b.spanIndices ↑J ⊓ (𝕜 ∙ e)ᗮ
  set v := stdOrthonormalBasis 𝕜 W
  have hv : Orthonormal 𝕜 fun i : Fin k ↦ (v (Fin.castLE hW i) : E) :=
    (v.orthonormal.comp _ (Fin.castLE_injective hW)).comp_linearIsometry W.subtypeₗᵢ
  refine ⟨fun i ↦ (v (Fin.castLE hW i) : E), hv,
    fun i ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (Submodule.mem_inf.1 (v _).property).2, ?_⟩
  -- the weight `cⱼ` of the eigenvalue `λⱼ` is in `[0, 1]`, `0` off `J`, and the weights add to `k`
  set c : Fin n → ℝ := fun j ↦ ∑ i, ‖b.repr (v (Fin.castLE hW i) : E) j‖ ^ 2
  have hc1 : ∀ j, c j ≤ 1 := fun j ↦ by
    simpa [c, b.repr_apply_apply] using hv.sum_sq_norm_inner_left_le_one (b.orthonormal.1 j)
  have hc0 : ∀ j ∉ J, c j = 0 := fun j hj ↦ sum_eq_zero fun i _ ↦ by
    rw [b.repr_eq_zero_of_mem_spanIndices (Submodule.mem_inf.1 (v _).property).1
      (by simpa using hj), norm_zero, zero_pow two_ne_zero]
  have hcJ : ∑ j ∈ J, c j = k := by
    rw [sum_subset (subset_univ J) fun j _ hj ↦ hc0 j hj]
    simpa [c, b.repr_apply_apply] using hv.sum_sum_sq_norm_inner_eq_card b
  -- `∑_J λⱼ cⱼ - (∑_J λⱼ - λₙ₋₁) = ∑_J (λⱼ - λₙ₋₁) (cⱼ - 1) ≤ 0`
  have hneg : ∑ j ∈ J, (lam j - lam ⟨n - 1, by omega⟩) * (c j - 1) ≤ 0 :=
    sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (hT.eigenvalues_antitone hn (Fin.mk_le_mk.2 (by omega))))
      (sub_nonpos.2 (hc1 j))
  simp only [sub_mul, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcJ,
    hJ] at hneg
  push_cast at hneg
  calc ∑ i, RCLike.re ⟪T (v (Fin.castLE hW i) : E), (v (Fin.castLE hW i) : E)⟫_𝕜
      = ∑ j, lam j * c j := by
        simp only [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn, c, mul_sum]
        exact sum_comm
    _ = ∑ j ∈ J, lam j * c j :=
        (sum_subset (subset_univ J) fun j _ hj ↦ by rw [hc0 j hj, mul_zero]).symm
    _ ≤ ∑ j ∈ J, lam j - lam ⟨n - 1, by omega⟩ := by linarith
    _ = _ := by rw [sum_image fun _ _ _ _ h ↦ hinj h]

/-- **Ky Fan's minimum principle orthogonal to a bottom eigenvector**: let `T` be symmetric on an
`n`-dimensional space with eigenvalues `λ₀ ≥ ⋯ ≥ λₙ₋₁`, and `e ≠ 0` a vector with `T e = μ e` for
some `μ ≤ λₙ₋₁` (so `μ = λₙ₋₁`). For `k + 1 ≤ n`, the least value of `∑ᵢ re ⟪T wᵢ, wᵢ⟫` over
orthonormal families `(wᵢ)` with `k` members, all orthogonal to `e`, is `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`. -/
theorem isLeast_sum_re_inner_apply_self_of_apply_eq (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {e : E} (he : e ≠ 0) {μ : ℝ} (hμ : ∀ i, μ ≤ hT.eigenvalues hn i) (hTe : T e = (μ : 𝕜) • e)
    {k : ℕ} (hk : k + 1 ≤ n) :
    IsLeast {s | ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ (∀ i, ⟪e, w i⟫_𝕜 = 0) ∧
        ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 = s}
      (∑ i : Fin k, hT.eigenvalues hn ⟨n - 2 - i, by omega⟩) := by
  -- the unit vector `u = e/‖e‖` has the same orthogonal complement as `e`
  set u : E := (‖e‖ : 𝕜)⁻¹ • e
  have hu : ‖u‖ = 1 := norm_smul_inv_norm he
  have hTu : T u = (μ : 𝕜) • u := by rw [map_smul, hTe, smul_comm]
  have hue : ∀ x : E, ⟪e, x⟫_𝕜 = 0 → ⟪u, x⟫_𝕜 = 0 := fun x hx ↦ by
    rw [inner_smul_left, hx, mul_zero]
  -- `μ` is the smallest eigenvalue: Ky Fan's minimum principle for `u` alone
  have h0 : hT.eigenvalues hn ⟨n - 1, by omega⟩ = μ := by
    have h := sum_eigenvalues_castLE_rev_le hT hn hu hTu (k := 0) (by omega)
      (w := Fin.elim0) (orthonormal_subsingleton_iff.2 fun i ↦ i.elim0) fun i ↦ i.elim0
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.sum_univ_zero, add_zero] at h
    exact le_antisymm ((congrArg (hT.eigenvalues hn) (Fin.ext (by simp))).trans_le h) (hμ _)
  have hlow : ∀ w : Fin k → E, Orthonormal 𝕜 w → (∀ i, ⟪e, w i⟫_𝕜 = 0) →
      ∑ i : Fin k, hT.eigenvalues hn ⟨n - 2 - i, by omega⟩ ≤
        ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 := by
    intro w hw he0
    have h := sum_eigenvalues_castLE_rev_le hT hn hu hTu hk hw fun i ↦ hue _ (he0 i)
    rw [sum_eigenvalues_castLE_rev hT hn hk, h0] at h
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, he0, hle⟩ :=
      exists_orthonormal_sum_le_sum_eigenvalues_castLE_rev_sub hT hn e hk
    rw [sum_eigenvalues_castLE_rev hT hn hk, add_sub_cancel_left] at hle
    exact ⟨w, hw, he0, le_antisymm hle (hlow w hw he0)⟩
  · rintro _ ⟨w, hw, he0, rfl⟩
    exact hlow w hw he0

end LinearMap.IsSymmetric
