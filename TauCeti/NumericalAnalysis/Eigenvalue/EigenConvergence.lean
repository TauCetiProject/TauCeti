/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Eigenvalue.DiscreteEigenbasis
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.SinThetaSq
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Resolvent
import TauCeti.Analysis.InnerProductSpace.Variational.KyFan
import TauCeti.Analysis.InnerProductSpace.Variational.RitzGalerkin
import TauCeti.Analysis.Normed.Algebra.OneAddSmulInverse
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.NumericalAnalysis.Eigenvalue.SolutionOperatorConvergence

/-!
# Convergence of a spectral approximation

Let `P` be a compact form pair with inclusion `j : V → H` and form `a`, and let `j u₀, j u₁, …` be a
Hilbert basis of `H` formed by variational eigenvectors with eigenvalues `λ₀ ≤ λ₁ ≤ ⋯`. On subspaces
`Lᵢ` of `V` take ordered eigenbases `wᵢ`, `μᵢ` of the discrete eigenproblem
(`TauCeti.CompactFormPair.IsDiscreteEigenbasis`). The approximation *converges*
(`TauCeti.CompactFormPair.EigenConverges`) if at every cluster boundary `λ_{N-1} < λ_N` eventually
`N ≤ dim Lᵢ`, the first `N` discrete eigenvalues converge to `λ₀, …, λ_{N-1}`, and the spans in `H`
of the first `N` discrete eigenvectors converge in the gap to the span of `j u₀, …, j u_{N-1}`. Only
cluster boundaries are tested because the individual eigenvectors of a multiple eigenvalue need not
converge.

For a real pair and finite-dimensional `Lᵢ`, this is equivalent to the norm convergence
`‖T - Tᵢ‖ → 0` of the solution operators `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ` on `H`, whenever the
solution maps `S₀` on `V` and `Sᵢ` on `Lᵢ` (`TauCeti.CompactFormPair.IsSolutionMap`) exist. For a
coercive form on a Hilbert space `V` they always do. No density or nestedness of the `Lᵢ` is
assumed, and `V` need not be complete.

## Proof

* The eigenvalues control the eigenvectors: by Ky Fan's minimum principle with a spectral gap
  (`TauCeti.CompactFormPair.sub_mul_sinThetaSq_le_sum_energy_sub`),
  `(λ_N - λ_{N-1}) gap² ≤ ∑_{k < N} (μₖ - λₖ)`. So the convergence of the discrete eigenvalues alone
  is equivalent to `EigenConverges`.
* A shift `a + ω ⟪j ·, j ·⟫` of the form does not affect `EigenConverges`, and replaces `T` by
  `T (1 + ω T)⁻¹` (`TauCeti.CompactFormPair.IsSolutionMap.shift`), which does not affect norm
  convergence (`TauCeti.tendsto_mul_inverse_one_add_smul_iff`). So the form may be assumed coercive.
* If `‖T - Tᵢ‖ → 0`, the Galerkin approximations `Sᵢ (λₖ j uₖ)` of the eigenvectors converge in `V`,
  so `dist(uₖ, Lᵢ) → 0` and the Ritz values `μₖ` of `Lᵢ` converge to `λₖ`.
* Conversely, `⟪bₖ, T bₖ⟫ = 1 / λₖ` for `bₖ = j uₖ`, and `⟪f, Tᵢ f⟫ = ∑ₘ ⟪f, j wₘ⟫² / μₘ`. Summing
  the energies `⟪bₖ, (T - Tᵢ) bₖ⟫` of the errors over `k < N` gives at most
  `∑_{k < N} (1 / λₖ - 1 / μₖ) + (N / λ₀) gap²`, which tends to zero. Hence `Tᵢ → T`
  pointwise on the span of the eigenbasis, then on all of `H` because `0 ≤ Tᵢ ≤ T` bounds the `Tᵢ`
  uniformly, and in norm because `T` is compact
  (`TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`).

## Main definitions

* `TauCeti.CompactFormPair.spanFirst`: the span in `H` of the images of the first `N` vectors.
* `TauCeti.CompactFormPair.EigenConverges`: convergence of a spectral approximation.

## Main results

* `TauCeti.CompactFormPair.IsDiscreteEigenbasis.sub_mul_gap_sq_le`: the bound for the gap by the
  errors of the eigenvalues.
* `TauCeti.CompactFormPair.eigenConverges_iff_tendsto_eigenvalue`: convergence of the discrete
  eigenvalues suffices.
* `TauCeti.CompactFormPair.eigenConverges_iff_tendsto_norm`: convergence is norm convergence of the
  solution operators.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, (7.7) and Proposition 7.4, p. 50.
-/

public section

open Filter Metric Module Submodule Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

section Convergence

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-- The span in `H` of the images `j w₀, …, j w_{N-1}` of the first `N` vectors of a family in the
form domain `V`. -/
def spanFirst (P : CompactFormPair 𝕜 V H) (w : ℕ → V) (N : ℕ) : Submodule 𝕜 H :=
  span 𝕜 (Set.range fun k : Fin N ↦ P.inclusion (w k))

/-- Unfolding `TauCeti.CompactFormPair.spanFirst`. -/
theorem spanFirst_def (P : CompactFormPair 𝕜 V H) (w : ℕ → V) (N : ℕ) :
    P.spanFirst w N = span 𝕜 (Set.range fun k : Fin N ↦ P.inclusion (w k)) :=
  (rfl)

/-- **Convergence of a spectral approximation.** Let `λ₀ ≤ λ₁ ≤ ⋯` be the eigenvalues of `P`, with
eigenvectors `u₀, u₁, …`, and let `μᵢ` and `wᵢ` be the discrete eigenvalues and eigenvectors on the
subspaces `Lᵢ`. The approximation converges along `l` if for every cluster boundary `N ≥ 1`, that
is `λ_{N-1} < λ_N`, eventually `N ≤ dim Lᵢ`, the first `N` discrete eigenvalues converge to
`λ₀, …, λ_{N-1}`, and the gap in `H` between the spans of the first `N` eigenvectors and of the
first `N` discrete eigenvectors tends to zero. -/
def EigenConverges (P : CompactFormPair 𝕜 V H) (u : ℕ → V) (lam : ℕ → ℝ) {ι : Type*}
    (L : ι → Submodule 𝕜 V) (w : ι → ℕ → V) (μ : ι → ℕ → ℝ) (l : Filter ι) : Prop :=
  ∀ N, 0 < N → lam (N - 1) < lam N →
    (∀ᶠ i in l, N ≤ finrank 𝕜 (L i)) ∧
      (∀ k < N, Tendsto (fun i ↦ μ i k) l (𝓝 (lam k))) ∧
      Tendsto (fun i ↦ gap (P.spanFirst u N) (P.spanFirst (w i) N)) l (𝓝 0)

variable {ι : Type*} {l : Filter ι} {L : ι → Submodule 𝕜 V} {w : ι → ℕ → V} {μ : ι → ℕ → ℝ}
  {u : ℕ → V} {lam : ℕ → ℝ}

/-- Unfolding `TauCeti.CompactFormPair.EigenConverges`. -/
theorem eigenConverges_def :
    P.EigenConverges u lam L w μ l ↔ ∀ N, 0 < N → lam (N - 1) < lam N →
      (∀ᶠ i in l, N ≤ finrank 𝕜 (L i)) ∧
        (∀ k < N, Tendsto (fun i ↦ μ i k) l (𝓝 (lam k))) ∧
        Tendsto (fun i ↦ gap (P.spanFirst u N) (P.spanFirst (w i) N)) l (𝓝 0) :=
  Iff.rfl

/-- Every index lies below a cluster boundary: a nondecreasing sequence tending to `+∞` has some
`N > k` with `λ_{N-1} < λ_N`. -/
private theorem exists_lt_and_apply_pred_lt (hlam : Monotone lam) (htop : Tendsto lam atTop atTop)
    (k : ℕ) : ∃ N, k < N ∧ lam (N - 1) < lam N := by
  classical
  have hex : ∃ N, lam k < lam N := (htop.eventually_gt_atTop (lam k)).exists
  have hk : k < Nat.find hex := hlam.reflect_lt (Nat.find_spec hex)
  exact ⟨_, hk, (not_lt.1 (Nat.find_min hex (by omega))).trans_lt (Nat.find_spec hex)⟩

/-- The eigenvalues of an eigenbasis indexed by `ℕ` tend to `+∞`. -/
private theorem tendsto_eigenvalue_atTop (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) :
    Tendsto lam atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using tendsto_eigenvalue_cofinite_atTop
    (linearIndependent_of_orthonormal_inclusion (orthonormal_inclusion_of_hilbertBasis b hb)) heq

/-- **The gap of the first `N` eigenvectors is controlled by the first `N` eigenvalues.** For a
discrete eigenbasis on a subspace of dimension at least `N`,
`(λ_N - λ_{N-1}) gap² ≤ ∑_{k < N} (μₖ - λₖ)`. The bound is informative at a cluster boundary,
`λ_{N-1} < λ_N`. -/
theorem IsDiscreteEigenbasis.sub_mul_gap_sq_le {L : Submodule 𝕜 V} {w : ℕ → V} {μ : ℕ → ℝ}
    (h : P.IsDiscreteEigenbasis L w μ) (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {N : ℕ} (hN : N ≤ finrank 𝕜 L) :
    (lam N - lam (N - 1)) * gap (P.spanFirst u N) (P.spanFirst w N) ^ 2 ≤
      ∑ k : Fin N, (μ k - lam k) := by
  have hw := h.orthonormal_of_le hN
  have hu := b.orthonormal.comp _ (Fin.val_injective (n := N))
  have hspan : P.spanFirst u N = span 𝕜 (Set.range (b ∘ Fin.val (n := N))) := by
    simp only [spanFirst_def, hb, Function.comp_def]
  calc _ ≤ (lam N - lam (N - 1)) * sinThetaSq hu hw := by
        rw [hspan]
        exact mul_le_mul_of_nonneg_left (gap_span_range_sq_le_sinThetaSq hu hw)
          (sub_nonneg.2 (hlam (Nat.sub_le _ _)))
    _ ≤ ∑ k : Fin N, P.energy (w k) - ∑ k : Fin N, lam k :=
        sub_mul_sinThetaSq_le_sum_energy_sub b hb (fun _ hk ↦ hlam hk)
          (fun k hk ↦ hlam (by omega)) heq hw
    _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp only [fun k : Fin N ↦ h.energy_eq (k.isLt.trans_le hN)]

/-- **Convergence of the eigenvalues suffices.** A spectral approximation converges in the sense of
`TauCeti.CompactFormPair.EigenConverges` if and only if for every `k` eventually `k < dim Lᵢ` and
the `k`-th discrete eigenvalues converge to `λₖ`. The spans of the discrete eigenvectors then
converge automatically. -/
theorem eigenConverges_iff_tendsto_eigenvalue (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i)) :
    P.EigenConverges u lam L w μ l ↔
      ∀ k, (∀ᶠ i in l, k < finrank 𝕜 (L i)) ∧ Tendsto (fun i ↦ μ i k) l (𝓝 (lam k)) := by
  refine ⟨fun h k ↦ ?_, fun h N hN hgap ↦ ?_⟩
  · obtain ⟨N, hkN, hN⟩ :=
      exists_lt_and_apply_pred_lt hlam (tendsto_eigenvalue_atTop b hb heq) k
    obtain ⟨hdim, hval, -⟩ := h N (by omega) hN
    exact ⟨hdim.mono fun _ hi ↦ hkN.trans_le hi, hval k hkN⟩
  · have hdim : ∀ᶠ i in l, N ≤ finrank 𝕜 (L i) := (h (N - 1)).1.mono fun _ hi ↦ by omega
    refine ⟨hdim, fun k _ ↦ (h k).2, ?_⟩
    -- The squared gap is at most `∑_{k < N} (μₖ - λₖ) / (λ_N - λ_{N-1})`.
    have hsum : Tendsto (fun i ↦ (∑ k : Fin N, (μ i k - lam k)) / (lam N - lam (N - 1))) l
        (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun (k : Fin N) _ ↦
        ((h k).2.sub_const (lam k))).div_const (lam N - lam (N - 1))
    have hsq : Tendsto (fun i ↦ gap (P.spanFirst u N) (P.spanFirst (w i) N) ^ 2) l (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _) (hdim.mono fun i hi ↦
        (le_div_iff₀' (sub_pos.2 hgap)).2 ((hw i).sub_mul_gap_sq_le b hb hlam heq hi)) hsum
    simpa [Real.sqrt_sq (gap_nonneg _ _)] using hsq.sqrt

end Convergence

section SolutionOperator

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H} {ι : Type*} {l : Filter ι}
  {L : ι → Submodule ℝ V} {w : ι → ℕ → V} {μ : ι → ℕ → ℝ} {u : ℕ → V} {lam : ℕ → ℝ}

/-- The eigenvalues of a coercive pair are positive. -/
private theorem eigenvalue_pos {α : ℝ} (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u)
    (b : HilbertBasis ℕ ℝ H) (hb : ∀ k, P.inclusion (u k) = b k)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (k : ℕ) : 0 < lam k := by
  have hnorm : ‖P.inclusion (u k)‖ = 1 := by rw [hb]; exact b.orthonormal.1 k
  have hu : u k ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have h := hcoer (u k)
  rw [energy_eq_of_mem_formEigenspace (heq k), hnorm] at h
  have : 0 < α * ‖u k‖ ^ 2 := by positivity
  linarith

/-- For an eigenvector `bₖ` of the basis, `⟪bₖ, j (S₀ bₖ)⟫ = 1 / λₖ`: test `S₀ bₖ` with `uₖ`. -/
private theorem inner_inclusion_solutionMap_apply_self (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (k : ℕ) :
    ⟪b k, P.inclusion (S₀ (b k))⟫_ℝ = (lam k)⁻¹ := by
  have h := h₀.form_apply (b k) (mem_top (x := u k))
  rw [P.hermitian, star_trivial, mem_formEigenspace.1 (heq k), hb, real_inner_self_eq_norm_sq,
    b.orthonormal.1 k, one_pow] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The first `N` terms of the spectral sum of the discrete solution operator, for positive discrete
eigenvalues: `∑_{m < N} μₘ⁻¹ ⟪f, j wₘ⟫² ≤ ⟪f, j (S f)⟫`. -/
private theorem sum_inv_mul_inner_sq_le {L : Submodule ℝ V} [FiniteDimensional ℝ L]
    {S : H →L[ℝ] V} (hS : P.IsSolutionMap L S) {w : ℕ → V} {μ : ℕ → ℝ}
    (h : P.IsDiscreteEigenbasis L w μ) (hμ : ∀ m < finrank ℝ L, 0 < μ m) {N : ℕ}
    (hN : N ≤ finrank ℝ L) (f : H) :
    ∑ m : Fin N, (μ m)⁻¹ * ‖⟪f, P.inclusion (w m)⟫_ℝ‖ ^ 2 ≤ ⟪f, P.inclusion (S f)⟫_ℝ := by
  rw [h.inner_inclusion_solutionMap_apply_eq_sum hS]
  calc _ = ∑ m ∈ Finset.univ.map (Fin.castLEEmb hN), ⟪f, P.inclusion (w m)⟫_ℝ ^ 2 / μ m := by
        simp [div_eq_inv_mul]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun m ↦ div_nonneg (sq_nonneg _) (hμ m m.isLt).le

/-- **The trace estimate.** The total energy of the errors `S₀ bₖ - S bₖ` for `k < N` is at most
`∑_{k < N} (1 / λₖ - 1 / μₖ) + (N / λ₀) gap²`, where the gap is taken between the spans of the first
`N` eigenvectors and of the first `N` discrete eigenvectors. -/
private theorem sum_energy_solutionMap_sub_le {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (hS : P.IsSolutionMap L S) {w : ℕ → V} {μ : ℕ → ℝ}
    (h : P.IsDiscreteEigenbasis L w μ) {N : ℕ} (hN : N ≤ finrank ℝ L) :
    ∑ k : Fin N, P.energy (S₀ (b k) - S (b k)) ≤
      ∑ k : Fin N, ((lam k)⁻¹ - (μ k)⁻¹) +
        (lam 0)⁻¹ * (N * gap (P.spanFirst u N) (P.spanFirst w N) ^ 2) := by
  rcases N.eq_zero_or_pos with rfl | hN0
  · simp
  have : FiniteDimensional ℝ L := finite_of_finrank_pos (hN0.trans_le hN)
  have hpos := eigenvalue_pos hα hcoer b hb heq
  have hμ (m : ℕ) (hm : m < finrank ℝ L) : lam 0 ≤ μ m :=
    (hlam (Nat.zero_le _)).trans (h.eigenvalue_le b hb hlam heq hm)
  have hw := h.orthonormal_of_le hN
  have hu := b.orthonormal.comp _ (Fin.val_injective (n := N))
  -- The mass `tₘ = ∑ₖ ⟪bₖ, j wₘ⟫²` is at most one, and `∑ₘ (1 - tₘ) ≤ N gap²`.
  set t : Fin N → ℝ := fun m ↦ ∑ k : Fin N, ‖⟪b k, P.inclusion (w m)⟫_ℝ‖ ^ 2
  have ht (m : Fin N) : 0 ≤ 1 - t m := by
    have := hu.sum_inner_products_le (s := Finset.univ) (P.inclusion (w m))
    rw [hw.1 m, one_pow] at this
    exact sub_nonneg.2 this
  have hsin : ∑ m, (1 - t m) ≤ N * gap (P.spanFirst u N) (P.spanFirst w N) ^ 2 := by
    have := sinThetaSq_le_card_mul_gap_sq hu hw
    rw [sinThetaSq_eq_card_sub_sum_norm_inner_sq] at this
    simpa [t, spanFirst_def, hb, Function.comp_def] using this
  have henergy (k : ℕ) : P.energy (S₀ (b k) - S (b k)) ≤
      (lam k)⁻¹ - ∑ m : Fin N, (μ m)⁻¹ * ‖⟪b k, P.inclusion (w m)⟫_ℝ‖ ^ 2 := by
    rw [P.energy_solutionMap_sub_eq_inner h₀ hS, map_sub, inner_sub_right,
      inner_inclusion_solutionMap_apply_self b hb heq h₀]
    exact sub_le_sub_left
      (sum_inv_mul_inner_sq_le hS h (fun m hm ↦ (hpos 0).trans_le (hμ m hm)) hN _) _
  calc _ ≤ ∑ k : Fin N, ((lam k)⁻¹ - ∑ m : Fin N, (μ m)⁻¹ * ‖⟪b k, P.inclusion (w m)⟫_ℝ‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ henergy k
    _ = ∑ k : Fin N, ((lam k)⁻¹ - (μ k)⁻¹) + ∑ m : Fin N, (μ m)⁻¹ * (1 - t m) := by
        simp only [t, Finset.sum_sub_distrib, mul_sub, mul_one, Finset.mul_sum]
        rw [Finset.sum_comm]
        ring
    _ ≤ _ := by
        gcongr
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin (inv_nonneg.2 (hpos 0).le))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
          (inv_anti₀ (hpos 0) (hμ m (m.isLt.trans_le hN))) (ht m)

/-- If the spectral approximation converges, then the discrete solution operators converge at every
vector of the eigenbasis. -/
private theorem EigenConverges.tendsto_solutionMap_apply {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i)) (h : P.EigenConverges u lam L w μ l)
    (k : ℕ) : Tendsto (fun i ↦ S i (b k)) l (𝓝 (S₀ (b k))) := by
  obtain ⟨N, hkN, hN⟩ := exists_lt_and_apply_pred_lt hlam
    (tendsto_eigenvalue_atTop b hb heq) k
  obtain ⟨hdim, hval, hgap⟩ := eigenConverges_def.1 h N (by omega) hN
  have hpos := eigenvalue_pos hα hcoer b hb heq
  -- The right-hand side of the trace estimate tends to zero.
  have hlim : Tendsto (fun i ↦ (∑ k : Fin N, ((lam k)⁻¹ - (μ i k)⁻¹) + (lam 0)⁻¹ *
      (N * gap (P.spanFirst u N) (P.spanFirst (w i) N) ^ 2)) / α) l (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun (k : Fin N) _ ↦
      ((hval k k.isLt).inv₀ (hpos k).ne').const_sub (lam k)⁻¹
    simpa using (h1.add (((hgap.pow 2).const_mul (N : ℝ)).const_mul (lam 0)⁻¹)).div_const α
  have hsq : Tendsto (fun i ↦ ‖S i (b k) - S₀ (b k)‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _) (hdim.mono fun i hi ↦ ?_) hlim
    have : FiniteDimensional ℝ (L i) := finite_of_finrank_pos (by omega)
    rw [le_div_iff₀' hα, norm_sub_rev]
    calc α * ‖S₀ (b k) - S i (b k)‖ ^ 2 ≤ P.energy (S₀ (b k) - S i (b k)) := hcoer _
      _ ≤ ∑ k : Fin N, P.energy (S₀ (b k) - S i (b k)) :=
        Finset.single_le_sum (f := fun k : Fin N ↦ P.energy (S₀ (b k) - S i (b k)))
          (fun k _ ↦ (by positivity : 0 ≤ α * ‖S₀ (b k) - S i (b k)‖ ^ 2).trans (hcoer _))
          (Finset.mem_univ ⟨k, hkN⟩)
      _ ≤ _ := sum_energy_solutionMap_sub_le hα hcoer b hb hlam heq h₀ (hS i) (hw i) hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hsq.sqrt

/-- If the solution operators converge in norm, then the discrete eigenvalues converge. -/
private theorem tendsto_eigenvalue_of_tendsto_norm {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) [∀ i, FiniteDimensional ℝ (L i)]
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i))
    (h : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (k : ℕ) :
    (∀ᶠ i in l, k < finrank ℝ (L i)) ∧ Tendsto (fun i ↦ μ i k) l (𝓝 (lam k)) := by
  -- The Galerkin approximations `Sᵢ (λₘ j uₘ) ∈ Lᵢ` of the eigenvectors converge in `V`.
  have hSu (m : ℕ) : Tendsto (fun i ↦ S i (lam m • P.inclusion (u m))) l (𝓝 (u m)) := by
    have := ((ContinuousLinearMap.apply ℝ V (lam m • P.inclusion (u m))).continuous.tendsto
      S₀).comp (P.tendsto_solutionMap_of_tendsto_norm hα hcoer h₀ hS h)
    rwa [ContinuousLinearMap.apply_apply,
      h₀.apply_smul_inclusion_of_mem_formEigenspace hα hcoer (heq m)] at this
  -- For large `i` they are linearly independent, so that `k < dim Lᵢ`.
  have hdim : ∀ᶠ i in l, k < finrank ℝ (L i) := by
    have hli : LinearIndependent ℝ fun m : Fin (k + 1) ↦ u m :=
      (linearIndependent_of_orthonormal_inclusion
        (orthonormal_inclusion_of_hilbertBasis b hb)).comp _ Fin.val_injective
    filter_upwards [(tendsto_pi_nhds.2 fun m : Fin (k + 1) ↦ hSu m).eventually hli.eventually]
      with i hi
    have hi' : LinearIndependent ℝ fun m : Fin (k + 1) ↦
        (⟨S i (lam m • P.inclusion (u m)), (hS i).apply_mem _⟩ : L i) :=
      LinearIndependent.of_comp (L i).subtype hi
    simpa using hi'.fintype_card_le_finrank
  refine ⟨hdim, (tendsto_rayleighMinMax_of_tendsto_infDist b hb hlam heq fun m _ ↦ ?_).congr'
    (hdim.mono fun i hi ↦ ((hw i).eq_rayleighMinMax hi).symm)⟩
  refine squeeze_zero (fun _ ↦ infDist_nonneg)
    (fun i ↦ infDist_le_dist_of_mem ((hS i).apply_mem (lam m • P.inclusion (u m)))) ?_
  simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 (hSu m)

/-- The equivalence of `EigenConverges` with norm convergence for a coercive form, to which the
general case reduces by a shift. -/
private theorem eigenConverges_iff_tendsto_norm_of_coercive {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) [∀ i, FiniteDimensional ℝ (L i)]
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i)) :
    P.EigenConverges u lam L w μ l ↔
      Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (eigenConverges_iff_tendsto_eigenvalue b hb hlam heq hw).2
    (tendsto_eigenvalue_of_tendsto_norm hα hcoer b hb hlam heq h₀ hS hw h)⟩
  have hpos (v : V) : 0 ≤ P.energy v := (by positivity : 0 ≤ α * ‖v‖ ^ 2).trans (hcoer v)
  -- `0 ≤ Tᵢ ≤ T`, so the `Tᵢ` are uniformly bounded.
  have hbound (i : ι) : ‖P.inclusion ∘L S i‖ ≤ ‖P.inclusion ∘L S₀‖ := by
    refine ContinuousLinearMap.norm_le_norm_of_nonneg_of_le ?_ ?_
    · rw [ContinuousLinearMap.nonneg_iff_isPositive]
      exact (hS i).isPositive_inclusion_comp fun v _ ↦ hpos v
    · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.comp_sub]
      exact h₀.isPositive_inclusion_comp_sub (hS i) hpos
  -- They converge on the span of the eigenbasis, which is dense, hence pointwise.
  refine P.tendsto_norm_of_tendsto_apply hpos L h₀ hS <|
    ContinuousLinearMap.tendsto_apply_of_dense (f := fun i ↦ P.inclusion ∘L S i)
      (g := P.inclusion ∘L S₀) (dense_iff_topologicalClosure_eq_top.2 b.dense_span)
      (.of_forall hbound) fun f hf ↦ ?_
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact (P.inclusion.continuous.tendsto _).comp
      (EigenConverges.tendsto_solutionMap_apply hα hcoer b hb hlam heq h₀ hS hw h k)
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add f g _ _ hf hg => simpa only [map_add] using hf.add hg
  | smul c f _ hf => simpa only [map_smul] using hf.const_smul c

/-- A shift of the form does not change the convergence of a spectral approximation. -/
private theorem eigenConverges_shift_iff (ω : ℝ) :
    (P.shift ω).EigenConverges u (fun k ↦ lam k + ω) L w (fun i k ↦ μ i k + ω) l ↔
      P.EigenConverges u lam L w μ l := by
  simp only [eigenConverges_def, spanFirst_def, shift_inclusion, add_lt_add_iff_right,
    tendsto_add_const_iff]

/-- **Convergence is norm convergence** (Boffi, Proposition 7.4). Let `P` be a real compact form
pair, let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by variational eigenvectors with
eigenvalues `λ₀ ≤ λ₁ ≤ ⋯`, and let `wᵢ`, `μᵢ` be discrete eigenbases on finite-dimensional subspaces
`Lᵢ` of `V`. Suppose that the solution maps `S₀` on `V` and `Sᵢ` on `Lᵢ` exist, as they do for a
coercive form. Then the spectral approximation converges in the sense of
`TauCeti.CompactFormPair.EigenConverges` if and only if the solution operators converge in norm,
`‖T - Tᵢ‖ → 0`, where `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ`. The subspaces need not be nested, and their
density is not assumed. -/
theorem eigenConverges_iff_tendsto_norm (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) [∀ i, FiniteDimensional ℝ (L i)]
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i)) :
    P.EigenConverges u lam L w μ l ↔
      Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) := by
  have : CompleteSpace H := b.completeSpace
  -- Shift the form to a coercive one. The solution operators become `T (1 + ω T)⁻¹`.
  obtain ⟨α, hα, ω, hcoer⟩ := P.exists_mul_norm_sq_le_energy_add
  have hu₀ := h₀.isUnit_one_add_smul hα fun v _ ↦ hcoer v
  have hu (i : ι) := (hS i).isUnit_one_add_smul hα fun v _ ↦ hcoer v
  have key := eigenConverges_iff_tendsto_norm_of_coercive (P := P.shift ω) (l := l) hα
    (fun v ↦ by simpa only [shift_energy] using hcoer v) b
    (by simpa only [shift_inclusion] using hb) (hlam.add_const ω)
    (fun k ↦ by simpa only [formEigenspace_shift, add_sub_cancel_right] using heq k)
    (h₀.shift hu₀) (fun i ↦ (hS i).shift (hu i)) fun i ↦ (hw i).shift ω
  rw [eigenConverges_shift_iff] at key
  have hiff (A : H →L[ℝ] H) (B : ι → H →L[ℝ] H) :
      Tendsto (fun i ↦ ‖A - B i‖) l (𝓝 0) ↔ Tendsto B l (𝓝 A) := by
    simp only [norm_sub_rev A]
    exact tendsto_iff_norm_sub_tendsto_zero.symm
  rw [key, hiff, hiff]
  simp only [shift_inclusion, ← ContinuousLinearMap.comp_assoc]
  exact tendsto_mul_inverse_one_add_smul_iff hu₀ (.of_forall hu)

end SolutionOperator

end CompactFormPair

end TauCeti
