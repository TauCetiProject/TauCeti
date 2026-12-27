/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Eigenvalue.DiscreteEigenbasis
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.SinThetaSq
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.EigenExpansion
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
`N ≤ finrank 𝕜 (L i)`, the first `N` discrete eigenvalues converge to `λ₀, …, λ_{N-1}`, and the
spans in `H` of the first `N` discrete eigenvectors converge in the gap to the span of
`j u₀, …, j u_{N-1}`. Only cluster boundaries are tested because the individual eigenvectors of a
multiple eigenvalue need not converge.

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
  convergence (`IsUnit.tendsto_mul_ringInverse_one_add_smul_iff`). So the form may be assumed
  coercive.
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

/-- The members of `TauCeti.CompactFormPair.spanFirst` are the linear combinations of the images of
the first `N` vectors. -/
theorem mem_spanFirst_iff {w : ℕ → V} {N : ℕ} {x : H} :
    x ∈ P.spanFirst w N ↔ ∃ c : Fin N → 𝕜, ∑ k, c k • P.inclusion (w k) = x := by
  rw [spanFirst_def, mem_span_range_iff_exists_fun]

/-- A subspace contains `TauCeti.CompactFormPair.spanFirst` if and only if it contains the images of
the first `N` vectors. -/
theorem spanFirst_le_iff {w : ℕ → V} {N : ℕ} {K : Submodule 𝕜 H} :
    P.spanFirst w N ≤ K ↔ ∀ k < N, P.inclusion (w k) ∈ K := by
  rw [spanFirst_def, span_le, Set.range_subset_iff, Fin.forall_iff]
  simp only [SetLike.mem_coe]

/-- The images of the first `N` vectors lie in `TauCeti.CompactFormPair.spanFirst`. -/
@[simp]
theorem inclusion_mem_spanFirst (P : CompactFormPair 𝕜 V H) (w : ℕ → V) {N k : ℕ} (hk : k < N) :
    P.inclusion (w k) ∈ P.spanFirst w N :=
  spanFirst_le_iff.1 le_rfl k hk

/-- A shift of the form does not change the spans in `H`. -/
@[simp]
theorem spanFirst_shift (P : CompactFormPair 𝕜 V H) (ω : ℝ) (w : ℕ → V) (N : ℕ) :
    (P.shift ω).spanFirst w N = P.spanFirst w N := by
  simp only [spanFirst_def, shift_inclusion]

/-- **Convergence of a spectral approximation.** Let `λ₀ ≤ λ₁ ≤ ⋯` be the eigenvalues of `P`, with
eigenvectors `u₀, u₁, …`, and let `μᵢ` and `wᵢ` be the discrete eigenvalues and eigenvectors on the
subspaces `Lᵢ`. The approximation converges along `l` if for every cluster boundary `N ≥ 1`, that
is `λ_{N-1} < λ_N`, eventually `N ≤ dim Lᵢ`, the first `N` discrete eigenvalues converge to
`λ₀, …, λ_{N-1}`, and the gap in `H` between the spans of the first `N` eigenvectors and of the
first `N` discrete eigenvectors tends to zero. Here `dim Lᵢ` is `finrank 𝕜 (L i)`, which is `0` for
an infinite-dimensional `Lᵢ`; so if there is a cluster boundary, then `Lᵢ` is eventually
finite-dimensional. -/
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

/-- **Convergence is invariant under shifts.** If the form is shifted by `ω`, and with it the
eigenvalues and the discrete eigenvalues, the convergence of the spectral approximation does not
change. -/
@[simp]
theorem eigenConverges_shift_iff (P : CompactFormPair 𝕜 V H) (ω : ℝ) :
    (P.shift ω).EigenConverges u (fun k ↦ lam k + ω) L w (fun i k ↦ μ i k + ω) l ↔
      P.EigenConverges u lam L w μ l := by
  simp only [eigenConverges_def, spanFirst_shift, add_lt_add_iff_right, tendsto_add_const_iff]

/-- The eigenvalues of an eigenbasis indexed by `ℕ` tend to `+∞`. -/
private theorem tendsto_eigenvalue_atTop (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) :
    Tendsto lam atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using tendsto_eigenvalue_cofinite_atTop
    (linearIndependent_of_orthonormal_inclusion (orthonormal_inclusion_of_hilbertBasis b hb)) heq

/-- **The gap of the first `N` eigenvectors is controlled by the first `N` eigenvalues.** For a
discrete eigenbasis on a subspace `L` and `N ≤ finrank 𝕜 L`,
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
        exact mul_le_mul_of_nonneg_left (hu.gap_span_range_sq_le_sinThetaSq hw)
          (sub_nonneg.2 (hlam (Nat.sub_le _ _)))
    _ ≤ ∑ k : Fin N, P.energy (w k) - ∑ k : Fin N, lam k :=
        P.sub_mul_sinThetaSq_le_sum_energy_sub b hb (fun _ hk ↦ hlam hk)
          (fun k hk ↦ hlam (by omega)) heq hw
    _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp only [fun k : Fin N ↦ h.energy_eq (k.isLt.trans_le hN)]

/-- **Convergence of the eigenvalues suffices.** A spectral approximation converges in the sense of
`TauCeti.CompactFormPair.EigenConverges` if and only if for every `k` eventually
`k < finrank 𝕜 (L i)` and the `k`-th discrete eigenvalues converge to `λₖ`. The spans
of the discrete eigenvectors then converge automatically. -/
theorem eigenConverges_iff_tendsto_eigenvalue (P : CompactFormPair 𝕜 V H) (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i)) :
    P.EigenConverges u lam L w μ l ↔
      ∀ k, (∀ᶠ i in l, k < finrank 𝕜 (L i)) ∧ Tendsto (fun i ↦ μ i k) l (𝓝 (lam k)) := by
  refine ⟨fun h k ↦ ?_, fun h N hN hgap ↦ ?_⟩
  · -- Some `m ≥ k` is followed by a cluster boundary, `λₘ ≤ λₖ < λ_{m+1}`.
    obtain ⟨m, hkm, hle, hlt⟩ :=
      (tendsto_eigenvalue_atTop b hb heq).exists_le_lt_succ (a := k) le_rfl
    obtain ⟨hdim, hval, -⟩ := h (m + 1) m.succ_pos (hle.trans_lt hlt)
    exact ⟨hdim.mono fun _ hi ↦ by omega, hval k (by omega)⟩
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
  have hpos (k : ℕ) : 0 < lam k := by
    simpa using add_pos_of_hilbertBasis (ω := 0) hα (by simpa using hcoer) hb heq k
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
    have := hu.sinThetaSq_le_card_mul_gap_sq hw
    rw [sinThetaSq_eq_card_sub_sum_norm_inner_sq] at this
    simpa [t, spanFirst_def, hb, Function.comp_def] using this
  have henergy (k : ℕ) : P.energy (S₀ (b k) - S (b k)) ≤
      (lam k)⁻¹ - ∑ m : Fin N, (μ m)⁻¹ * ‖⟪b k, P.inclusion (w m)⟫_ℝ‖ ^ 2 := by
    have hdiag : ⟪b k, P.inclusion (S₀ (b k))⟫_ℝ = (lam k)⁻¹ := by
      simpa [hb, b.orthonormal.1 k] using
        h₀.inner_inclusion_apply_inclusion_of_mem_formEigenspace (heq k)
    rw [P.energy_solutionMap_sub_eq_inner h₀ hS, map_sub, inner_sub_right, hdiag]
    have hsum := h.sum_inner_sq_div_le_inner_inclusion_solutionMap hS
      (fun m hm ↦ (hpos 0).le.trans (hμ m hm)) hN (b k)
    simpa only [div_eq_inv_mul, Real.norm_eq_abs, sq_abs] using sub_le_sub_left hsum _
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
  -- Take the first `N > k` eigenvectors, up to a cluster boundary.
  obtain ⟨N, hkN, hN⟩ : ∃ N, k < N ∧ lam (N - 1) < lam N := by
    obtain ⟨m, hkm, hle, hlt⟩ :=
      (tendsto_eigenvalue_atTop b hb heq).exists_le_lt_succ (a := k) le_rfl
    exact ⟨m + 1, by omega, hle.trans_lt hlt⟩
  obtain ⟨hdim, hval, hgap⟩ := eigenConverges_def.1 h N (by omega) hN
  have hpos (k : ℕ) : 0 < lam k := by
    simpa using add_pos_of_hilbertBasis (ω := 0) hα (by simpa using hcoer) hb heq k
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

/-- If the solution operators converge in norm, then the discrete eigenvalues converge. The form
need not be coercive. Unlike `TauCeti.CompactFormPair.tendsto_rayleighMinMax_of_tendsto_norm`, this
starts from a given eigenbasis and does not need `V` to be complete. -/
private theorem tendsto_eigenvalue_of_tendsto_norm (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) [∀ i, FiniteDimensional ℝ (L i)]
    {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hw : ∀ i, P.IsDiscreteEigenbasis (L i) (w i) (μ i))
    (h : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (k : ℕ) :
    (∀ᶠ i in l, k < finrank ℝ (L i)) ∧ Tendsto (fun i ↦ μ i k) l (𝓝 (lam k)) := by
  -- The Galerkin approximations `Sᵢ (λₘ j uₘ) ∈ Lᵢ` of the eigenvectors converge in `V`.
  have hSu (m : ℕ) : Tendsto (fun i ↦ S i (lam m • P.inclusion (u m))) l (𝓝 (u m)) := by
    have hT : Tendsto (fun i ↦ P.inclusion (S i (lam m • P.inclusion (u m)))) l
        (𝓝 (P.inclusion (S₀ (lam m • P.inclusion (u m))))) :=
      ((ContinuousLinearMap.apply ℝ H (lam m • P.inclusion (u m))).continuous.tendsto _).comp
        (tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [norm_sub_rev] using h))
    rw [h₀.apply_smul_inclusion_of_mem_formEigenspace (heq m)] at hT
    exact P.tendsto_solutionMap_smul_inclusion_of_mem_formEigenspace hS (heq m) hT
  -- For large `i` they are linearly independent, so that `k < finrank ℝ (L i)`.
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
  refine ⟨fun h ↦ ?_, fun h ↦ (P.eigenConverges_iff_tendsto_eigenvalue b hb hlam heq hw).2
    (tendsto_eigenvalue_of_tendsto_norm b hb hlam heq h₀ hS hw h)⟩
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

/-- **Convergence is norm convergence** (Boffi, Proposition 7.4). Let `P` be a real compact form
pair, let `j u₀, j u₁, …` be a Hilbert basis of `H` formed by variational eigenvectors with
eigenvalues `λ₀ ≤ λ₁ ≤ ⋯`, and let `wᵢ`, `μᵢ` be discrete eigenbases on finite-dimensional subspaces
`Lᵢ` of `V`. Suppose that the solution maps `S₀` on `V` and `Sᵢ` on `Lᵢ` exist, as they do for a
coercive form if `V` is complete. Then the spectral approximation converges in the sense of
`TauCeti.CompactFormPair.EigenConverges` if and only if the solution operators converge in norm,
`‖T - Tᵢ‖ → 0`, where `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ`. The subspaces need not be nested, and their
density is not assumed. -/
theorem eigenConverges_iff_tendsto_norm (P : CompactFormPair ℝ V H) (b : HilbertBasis ℕ ℝ H)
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
  have hu₀ := h₀.isUnit_one_add_smul_of_coercive hα fun v _ ↦ hcoer v
  have hu (i : ι) := (hS i).isUnit_one_add_smul_of_coercive hα fun v _ ↦ hcoer v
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
  simpa only [shift_inclusion, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def] using
      hu₀.tendsto_mul_ringInverse_one_add_smul_iff (.of_forall hu)

end SolutionOperator

end CompactFormPair

end TauCeti
