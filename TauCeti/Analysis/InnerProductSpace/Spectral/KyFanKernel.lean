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
# Ky Fan's minimum principle orthogonal to a kernel vector

Let `T` be a positive operator on an `n`-dimensional inner product space, with eigenvalues
`λ₀ ≥ ⋯ ≥ λₙ₋₁ ≥ 0`, and let `e ≠ 0` be a vector with `T e = 0`, so that `λₙ₋₁ = 0`. For
`k + 1 ≤ n`, the least value of `∑ᵢ re ⟪T wᵢ, wᵢ⟫` over orthonormal families `w₀, …, wₖ₋₁`
orthogonal to `e` is `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`, the sum of the `k` smallest eigenvalues after the
one belonging to `e`.

The lower bound is Ky Fan's minimum principle
(`LinearMap.IsSymmetric.sum_eigenvalues_rev_le_sum_re_inner_apply_self`) for the orthonormal
family `e/‖e‖, w₀, …, wₖ₋₁`, in which `e/‖e‖` contributes `0`. The least value is attained on the
`k`-dimensional part orthogonal to `e` of the span of the eigenvectors of `λₙ₋₁₋ₖ, …, λₙ₋₁`: by
Bessel's inequality each of these eigenvalues enters the sum with a weight at most `1`, and the
others with weight `0`.

## Main results

* `LinearMap.IsPositive.isLeast_sum_re_inner_apply_self_of_apply_eq_zero`: the least value is
  `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, Theorem 3.2.1, p. 32.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, Theorem 13.4.1,
  p. 287.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap.IsPositive

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- If the smallest eigenvalue `λₙ₋₁` of `T` vanishes, the sum of the `k + 1` smallest eigenvalues
is the sum `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`. -/
private theorem sum_eigenvalues_castLE_rev (hT : T.IsPositive) (hn : finrank 𝕜 E = n) {k : ℕ}
    (hk : k + 1 ≤ n) (h0 : hT.isSymmetric.eigenvalues hn ⟨n - 1, by omega⟩ = 0) :
    ∑ i : Fin (k + 1), hT.isSymmetric.eigenvalues hn (Fin.castLE hk i).rev =
      ∑ i : Fin k, hT.isSymmetric.eigenvalues hn ⟨n - 2 - i, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  have h₀ : (Fin.castLE hk (0 : Fin (k + 1))).rev = ⟨n - 1, by omega⟩ := by
    ext
    simp
  rw [h₀, h0, zero_add]
  refine sum_congr rfl fun i _ ↦ congrArg _ (Fin.ext ?_)
  simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]
  omega

/-- Ky Fan's minimum principle for the family `e, w₀, …, wₖ₋₁`: if `T e = 0` for a unit vector
`e` and `(wᵢ)` is an orthonormal family of `k` vectors orthogonal to `e`, then the sum of the
`k + 1` smallest eigenvalues of `T` is at most `∑ᵢ re ⟪T wᵢ, wᵢ⟫`. -/
private theorem sum_eigenvalues_castLE_rev_le (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {e : E} (he : ‖e‖ = 1) (hTe : T e = 0) {k : ℕ} (hk : k + 1 ≤ n) {w : Fin k → E}
    (hw : Orthonormal 𝕜 w) (he0 : ∀ i, ⟪e, w i⟫_𝕜 = 0) :
    ∑ i : Fin (k + 1), hT.eigenvalues hn (Fin.castLE hk i).rev ≤
      ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 := by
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
      ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 := by
    simp [Fin.sum_univ_succ, hTe]
  rwa [Fintype.card_fin, ← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk, hsum] at h

/-- For a positive `T`, a vector `e` and `k + 1 ≤ n`, some orthonormal family of `k` vectors
orthogonal to `e` has `∑ᵢ re ⟪T wᵢ, wᵢ⟫` at most the sum of the `k + 1` smallest eigenvalues of
`T`: take an orthonormal family in the part orthogonal to `e` of the span of their eigenvectors. -/
private theorem exists_orthonormal_sum_le_sum_eigenvalues_castLE_rev (hT : T.IsPositive)
    (hn : finrank 𝕜 E = n) (e : E) {k : ℕ} (hk : k + 1 ≤ n) :
    ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ (∀ i, ⟪e, w i⟫_𝕜 = 0) ∧
      ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 ≤
        ∑ i : Fin (k + 1), hT.isSymmetric.eigenvalues hn (Fin.castLE hk i).rev := by
  have hS := hT.isSymmetric
  set b := hS.eigenvectorBasis hn
  set lam := hS.eigenvalues hn
  have hinj : Function.Injective fun i : Fin (k + 1) ↦ (Fin.castLE hk i).rev :=
    Fin.rev_injective.comp (Fin.castLE_injective hk)
  set J : Finset (Fin n) := univ.image fun i : Fin (k + 1) ↦ (Fin.castLE hk i).rev
  -- `W = span {bⱼ : j ∈ J} ⊓ eᗮ` has dimension at least `k`
  have hW : k ≤ finrank 𝕜 ↥(b.spanIndices ↑J ⊓ (𝕜 ∙ e)ᗮ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (b.spanIndices ↑J) (𝕜 ∙ e)ᗮ
    have h2 := (𝕜 ∙ e).finrank_add_finrank_orthogonal
    have h3 := finrank_span_le_card (R := 𝕜) ({e} : Set E)
    have h4 := Submodule.finrank_le (b.spanIndices ↑J ⊔ (𝕜 ∙ e)ᗮ)
    rw [b.finrank_spanIndices, card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h1
    simp only [Set.toFinset_singleton, card_singleton] at h3
    omega
  set W := b.spanIndices ↑J ⊓ (𝕜 ∙ e)ᗮ
  set v := stdOrthonormalBasis 𝕜 W
  refine ⟨fun i ↦ (v (Fin.castLE hW i) : E),
    (v.orthonormal.comp _ (Fin.castLE_injective hW)).comp_linearIsometry W.subtypeₗᵢ,
    fun i ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (Submodule.mem_inf.1 (v _).property).2, ?_⟩
  -- the weight `cⱼ` of the eigenvalue `λⱼ` is at most `1`, and `0` off `J`
  set c : Fin n → ℝ := fun j ↦ ∑ i, ‖b.repr (v (Fin.castLE hW i) : E) j‖ ^ 2
  have hc1 : ∀ j, c j ≤ 1 := fun j ↦ by
    simpa [c, b.repr_apply_apply] using
      ((v.orthonormal.comp _ (Fin.castLE_injective hW)).comp_linearIsometry
        W.subtypeₗᵢ).sum_sq_norm_inner_left_le_one (b.orthonormal.1 j)
  have hc0 : ∀ j ∉ J, c j = 0 := fun j hj ↦ sum_eq_zero fun i _ ↦ by
    rw [b.repr_eq_zero_of_mem_spanIndices (Submodule.mem_inf.1 (v _).property).1
      (by simpa using hj), norm_zero, zero_pow two_ne_zero]
  calc ∑ i, RCLike.re ⟪T (v (Fin.castLE hW i) : E), (v (Fin.castLE hW i) : E)⟫_𝕜
      = ∑ j, lam j * c j := by
        simp only [hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn, c, mul_sum]
        exact sum_comm
    _ = ∑ j ∈ J, lam j * c j :=
        (sum_subset (subset_univ J) fun j _ hj ↦ by rw [hc0 j hj, mul_zero]).symm
    _ ≤ ∑ j ∈ J, lam j :=
        sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hT.nonneg_eigenvalues hn j) (hc1 j)
    _ = _ := sum_image fun _ _ _ _ h ↦ hinj h

/-- **Ky Fan's minimum principle orthogonal to a kernel vector**: let `T` be positive on an
`n`-dimensional space with eigenvalues `λ₀ ≥ ⋯ ≥ λₙ₋₁`, and `e ≠ 0` a vector with `T e = 0`.
For `k + 1 ≤ n`, the least value of `∑ᵢ re ⟪T wᵢ, wᵢ⟫` over orthonormal families `(wᵢ)` with `k`
members, all orthogonal to `e`, is `λₙ₋₂ + ⋯ + λₙ₋₁₋ₖ`. -/
theorem isLeast_sum_re_inner_apply_self_of_apply_eq_zero (hT : T.IsPositive)
    (hn : finrank 𝕜 E = n) {e : E} (he : e ≠ 0) (hTe : T e = 0) {k : ℕ} (hk : k + 1 ≤ n) :
    IsLeast {s | ∃ w : Fin k → E, Orthonormal 𝕜 w ∧ (∀ i, ⟪e, w i⟫_𝕜 = 0) ∧
        ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 = s}
      (∑ i : Fin k, hT.isSymmetric.eigenvalues hn ⟨n - 2 - i, by omega⟩) := by
  have hS := hT.isSymmetric
  set lam := hS.eigenvalues hn
  -- the unit vector `u = e/‖e‖` has the same orthogonal complement as `e`
  set u : E := (‖e‖ : 𝕜)⁻¹ • e
  have hu : ‖u‖ = 1 := norm_smul_inv_norm he
  have hTu : T u = 0 := by rw [map_smul, hTe, smul_zero]
  have hue : ∀ x : E, ⟪e, x⟫_𝕜 = 0 → ⟪u, x⟫_𝕜 = 0 := fun x hx ↦ by
    rw [inner_smul_left, hx, mul_zero]
  -- the smallest eigenvalue vanishes: Ky Fan's minimum principle for `u` alone
  have h0 : lam ⟨n - 1, by omega⟩ = 0 := by
    have h := sum_eigenvalues_castLE_rev_le hS hn hu hTu (k := 0) (by omega)
      (w := Fin.elim0) ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun i ↦ i.elim0
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.sum_univ_zero] at h
    refine le_antisymm ((congrArg lam (Fin.ext ?_)).trans_le h) (hT.nonneg_eigenvalues hn _)
    simp
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, he0, hle⟩ := exists_orthonormal_sum_le_sum_eigenvalues_castLE_rev hT hn e hk
    refine ⟨w, hw, he0, le_antisymm ?_ ?_⟩
    · rwa [← sum_eigenvalues_castLE_rev hT hn hk h0]
    · rw [← sum_eigenvalues_castLE_rev hT hn hk h0]
      exact sum_eigenvalues_castLE_rev_le hS hn hu hTu hk hw fun i ↦ hue _ (he0 i)
  · rintro _ ⟨w, hw, he0, rfl⟩
    rw [← sum_eigenvalues_castLE_rev hT hn hk h0]
    exact sum_eigenvalues_castLE_rev_le hS hn hu hTu hk hw fun i ↦ hue _ (he0 i)

end LinearMap.IsPositive
