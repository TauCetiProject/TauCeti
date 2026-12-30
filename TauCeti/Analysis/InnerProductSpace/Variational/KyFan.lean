/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer

/-!
# Ky Fan's minimum principle for a compact form pair, with a spectral gap

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ` with inclusion `j : V → H` and energy `q`, and
let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by variational eigenvectors with eigenvalues
`λ₀ ≤ λ₁ ≤ ⋯`. Ky Fan's minimum principle says that `λ₀ + ⋯ + λ_{N-1}` is the least value of
`q(w₀) + ⋯ + q(w_{N-1})` over the families `w` in `V` with orthonormal images. A gap between the
first `N` eigenvalues and `λ_N` makes this quantitative: if `λᵢ ≤ c` for `i < N`, then

`(λ_N - c) sin²_F Θ ≤ ∑_{k < N} q(wₖ) - ∑_{i < N} λᵢ`,

where `sin²_F Θ = N - ∑ₖ ∑ᵢ |⟪j uᵢ, j wₖ⟫|²` is the squared Frobenius sine between the spans of
`j u₀, …, j u_{N-1}` and of the `j wₖ` (`TauCeti.sinThetaSq`). So a family whose energies nearly add
up to `λ₀ + ⋯ + λ_{N-1}` nearly spans the eigenvectors of the first `N` eigenvalues. For a symmetric
operator on a finite-dimensional space the analogous sharpened maximum principle is
`LinearMap.sum_re_inner_apply_self_add_mul_le_prefixSum`.

## Main results

* `TauCeti.CompactFormPair.sub_mul_sinThetaSq_le_sum_energy_sub`: the inequality above.

## References

* K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*, Proc. Nat.
  Acad. Sci. U.S.A. **35** (1949), 652–655.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Ky Fan's minimum principle with a spectral gap.** Let `j u₀, j u₁, …` be a Hilbert basis of
`H` formed by variational eigenvectors, with eigenvalues `λₖ ≥ λ_N` for `k ≥ N` and `λᵢ ≤ c` for
`i < N`. For every family `w₀, …, w_{N-1}` in `V` with orthonormal images, the excess
`∑ₖ q(wₖ) - ∑_{i < N} λᵢ` is at least `(λ_N - c) sin²_F Θ`, with `Θ` the principal angles between
the spans of `j u₀, …, j u_{N-1}` and of the images `j wₖ`. -/
theorem sub_mul_sinThetaSq_le_sum_energy_sub (P : CompactFormPair 𝕜 V H) (b : HilbertBasis ℕ 𝕜 H)
    {u : ℕ → V} {lam : ℕ → ℝ} {N : ℕ} {c : ℝ} (hb : ∀ k, P.inclusion (u k) = b k)
    (hlam : ∀ k, N ≤ k → lam N ≤ lam k) (hc : ∀ i < N, lam i ≤ c)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {w : Fin N → V}
    (hw : Orthonormal 𝕜 fun k ↦ P.inclusion (w k)) :
    (lam N - c) * sinThetaSq (b.orthonormal.comp _ (Fin.val_injective (n := N))) hw ≤
      ∑ k, P.energy (w k) - ∑ i : Fin N, lam i := by
  -- The mass `tᵢ = ∑ₖ |⟪bᵢ, j wₖ⟫|²` is at most one, and `sin²_F Θ = ∑ᵢ (1 - tᵢ)`.
  set t : Fin N → ℝ := fun i ↦ ∑ k, ‖⟪b i, P.inclusion (w k)⟫_𝕜‖ ^ 2
  have ht (i : Fin N) : t i ≤ 1 := hw.sum_sq_norm_inner_left_le_one (b.orthonormal.1 i)
  have hsin : sinThetaSq (b.orthonormal.comp _ (Fin.val_injective (n := N))) hw =
      ∑ i, (1 - t i) := by
    rw [sinThetaSq_eq_card_sub_sum_norm_inner_sq, Finset.sum_comm]
    simp [t]
  -- Sum the lower bounds `λ_N - ∑_{i < N} (λ_N - λᵢ) |⟪bᵢ, j wₖ⟫|² ≤ q(wₖ)` over `k`.
  have hsum : N * lam N - ∑ i : Fin N, (lam N - lam i) * t i ≤ ∑ k, P.energy (w k) := by
    calc _ = ∑ k : Fin N, (lam N * ‖P.inclusion (w k)‖ ^ 2 - ∑ i ∈ Finset.range N,
          (lam N - lam i) * ‖⟪b i, P.inclusion (w k)⟫_𝕜‖ ^ 2) := by
          simp only [hw.1, t, Finset.mul_sum, Finset.sum_range, Finset.sum_sub_distrib]
          rw [Finset.sum_comm]
          simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ P.mul_norm_sq_sub_sum_le_energy b hb hlam heq (w k)
  have hgap : ∑ i : Fin N, (lam N - c) * (1 - t i) ≤ ∑ i : Fin N, (lam N - lam i) * (1 - t i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by linarith [hc i i.isLt])
      (sub_nonneg.2 (ht i))
  rw [hsin, Finset.mul_sum]
  refine hgap.trans ?_
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

end CompactFormPair

end TauCeti
