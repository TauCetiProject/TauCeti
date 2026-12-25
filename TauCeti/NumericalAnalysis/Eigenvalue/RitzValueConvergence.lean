/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Variational.RitzGalerkin
import TauCeti.NumericalAnalysis.Eigenvalue.SolutionOperatorConvergence

/-!
# Convergence of the Ritz values under norm convergence of the solution operators

Let `P` be a real compact form pair on Hilbert spaces `V` and `H`, with inclusion `j : V → H` and a
coercive form, and let `Lᵢ` be subspaces of `V` with solution maps `Sᵢ` whose solution operators
converge in norm, `‖j ∘ S₀ - j ∘ Sᵢ‖ → 0`. This file proves the qualitative statements about the
Ritz values `rayleighMinMax Lᵢ k` that need no rate of convergence. The subspaces `Lᵢ` are
arbitrary.

For infinite-dimensional `H`, each eigenvector `u` of eigenvalue `λ` is the limit of
`Sᵢ (λ j u) ∈ Lᵢ`, so its distance to `Lᵢ` tends to `0` and Ritz–Galerkin convergence applies. For
finite-dimensional `H`, norm convergence forces `Lᵢ = V` eventually.

The convergence is not uniform in `k`. The separation of the Ritz values from a number `λ` is
nevertheless uniform: only finitely many eigenvalues lie below `λ + 1`, and the Ritz values are at
least the eigenvalues.

## Main results

* `TauCeti.CompactFormPair.tendsto_rayleighMinMax_of_tendsto_norm`:
  `rayleighMinMax Lᵢ k → rayleighMinMax ⊤ k` for every `k`.
* `TauCeti.CompactFormPair.exists_pos_eventually_le_abs_rayleighMinMax_sub`: the Ritz values whose
  limit is not `λ` eventually stay away from `λ`, uniformly in the index `k` among those for which
  `Lᵢ` has a `(k + 1)`-dimensional submodule.
-/

public section

open Filter Metric Module Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]

/-- **Convergence of the Ritz values under norm convergence.** For a real compact form pair on
Hilbert spaces with coercive form, `α ‖u‖² ≤ a(u, u)` with `α > 0`, and solution maps `S i` on
subspaces `L i` whose solution operators converge in norm, `‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`,
every min–max value of `L i` converges to that of `V`:
`rayleighMinMax (L i) k → rayleighMinMax ⊤ k`. -/
theorem tendsto_rayleighMinMax_of_tendsto_norm
    (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i ↦ P.rayleighMinMax (L i) k) l (𝓝 (P.rayleighMinMax ⊤ k)) := by
  by_cases hH : FiniteDimensional ℝ H
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [P.eventually_eq_top_of_finiteDimensional hS₀ hS hconv] with i hi
    rw [hi]
  obtain ⟨b, u, lam, hb, hmono, -, heq⟩ := P.exists_ordered_eigenbasis hH
  rw [← eigenvalue_eq_rayleighMinMax b hb hmono heq k]
  -- Norm convergence of the solution operators gives convergence at each `f`.
  have hT (f : H) : Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f))) :=
    ((ContinuousLinearMap.apply ℝ H f).continuous.tendsto _).comp
      (tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [norm_sub_rev] using hconv))
  refine tendsto_rayleighMinMax_of_tendsto_infDist b hb hmono heq fun m _ ↦ ?_
  -- `Sᵢ (λₘ j uₘ) ∈ Lᵢ` converges to `uₘ`.
  have hSu := P.tendsto_solutionMap_smul_inclusion_of_mem_formEigenspace hS (heq m) (by
    simpa only [hS₀.apply_smul_inclusion_of_mem_formEigenspace hα hcoer (heq m)] using
      hT (lam m • P.inclusion (u m)))
  exact squeeze_zero (fun _ ↦ infDist_nonneg)
    (fun i ↦ infDist_le_dist_of_mem ((hS i).apply_mem (lam m • P.inclusion (u m))))
    (by simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 hSu)

/-- **Uniform separation of the Ritz values.** Let the solution operators on `L i` converge in norm,
`‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`, for a coercive pair on Hilbert spaces, and let `λ` be a real
number. There is `g > 0` such that eventually along `l`, for every `j` for which `L i` has a
`(j + 1)`-dimensional submodule and the `j`-th eigenvalue `rayleighMinMax ⊤ j` of the pair is not
`λ`, the Ritz value `rayleighMinMax (L i) j` has distance at least `g` from `λ`. The `L i` may be
infinite dimensional, and then every `j` is allowed; for finite-dimensional `L i` the condition on
`j` is `j < dim (L i)`. -/
theorem exists_pos_eventually_le_abs_rayleighMinMax_sub (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0)) (lam : ℝ) :
    ∃ g > 0, ∀ᶠ i in l, ∀ j, (∃ M ≤ L i, finrank ℝ M = j + 1) →
      P.rayleighMinMax ⊤ j ≠ lam → g ≤ |P.rayleighMinMax (L i) j - lam| := by
  obtain ⟨N, hN⟩ := P.exists_forall_le_rayleighMinMax_top (lam + 1)
  -- Each of the first `N` indices has its own margin; take the least one.
  have hfin : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ 1 ∧ ∀ j < N, P.rayleighMinMax ⊤ j ≠ lam →
      g < |P.rayleighMinMax ⊤ j - lam| := by
    refine ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      ((Set.finite_Iio N).eventually_all.2 fun j _ ↦ ?_)
    by_cases h : P.rayleighMinMax ⊤ j = lam
    · simp [h]
    · filter_upwards [(eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 h))).filter_mono
        nhdsWithin_le_nhds] with g hg _ using hg
  obtain ⟨g, ⟨hg1, hgN⟩, hg0⟩ := (hfin.and self_mem_nhdsWithin).exists
  refine ⟨g, hg0, ?_⟩
  have hlow : ∀ᶠ i in l, ∀ j ∈ Set.Iio N, P.rayleighMinMax ⊤ j ≠ lam →
      g < |P.rayleighMinMax (L i) j - lam| := by
    refine (Set.finite_Iio N).eventually_all.2 fun j hj ↦ ?_
    by_cases h : P.rayleighMinMax ⊤ j = lam
    · simp [h]
    · have := ((P.tendsto_rayleighMinMax_of_tendsto_norm hα hcoer hS₀ hS hconv j).sub_const
        lam).abs
      filter_upwards [this.eventually_const_lt (hgN j hj h)] with i hi _ using hi
  filter_upwards [hlow] with i hi j hj hne
  rcases lt_or_ge j N with hjN | hjN
  · exact (hi j hjN hne).le
  · obtain ⟨M, hML, hM⟩ := hj
    have h1 := hN j hjN ⟨M, hM⟩
    have h2 : P.rayleighMinMax ⊤ j ≤ P.rayleighMinMax (L i) j :=
      rayleighMinMax_le_rayleighMinMax_of_le le_top ⟨M, hML, hM⟩
    exact (by linarith : g ≤ _).trans (le_abs_self _)

end CompactFormPair

end TauCeti
