/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.LocallyConvex.DominatedSeries

/-!
# Dominated convergence for series in `𝓓^n_K`

Let `v m` be `C^n` functions supported in a compact set `K`, and let the coefficients `c x m`
depend on a parameter `x`. If for every order `k` the products `‖c x m‖ N_k (v m)` of the
coefficients with the `k`-th seminorms are dominated by a summable sequence `b k m`, uniformly in
`x`, and each coefficient converges, then the series `∑ m, c x m • v m` converges in `𝓓^n_K`, and
its sum converges to the sum of the limit series
(`ContDiffMapSupportedIn.tendsto_tsum_smul_of_dominated`).

With the parameter in a topological space, this gives the continuity of such series
(`ContDiffMapSupportedIn.continuous_tsum_smul_of_dominated`); with the coefficients tending to
zero at infinity, it gives a compact set `{0} ∪ {∑ m, c x m • v m}` of `C^n` functions supported
in `K` (`ContDiffMapSupportedIn.isCompact_insert_range_tsum_smul_of_dominated`), as used for the
Fourier series of test functions with modulated cutoffs `v m`.
-/

public section

open Filter Topology
open scoped Distributions

namespace ContDiffMapSupportedIn

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [CompleteSpace F] {n : ℕ∞} {K : TopologicalSpace.Compacts E}

/-- A series `∑ m, c m • v m` in `𝓓^n_K` whose terms have seminorms dominated by summable sequences
is summable. -/
theorem summable_smul_of_le {ι : Type*} {v : ι → 𝓓^{n}_{K}(E, F)} {c : ι → 𝕜} {b : ℕ → ι → ℝ}
    (hb : ∀ k, Summable (b k)) (hc : ∀ k m, ‖c m‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m) :
    Summable fun m ↦ c m • v m :=
  (ContDiffMapSupportedIn.withSeminorms 𝕜 E F n K).summable_smul_of_le hb hc

/-- **Dominated convergence for series in `𝓓^n_K`.** If the products `‖c x m‖ N_k (v m)` are
dominated by summable sequences `b k m`, eventually along a filter `l`, and so are the products
`‖c₀ m‖ N_k (v m)`, and each coefficient `c x m` tends to `c₀ m`, then `∑ m, c x m • v m` tends to
`∑ m, c₀ m • v m` in `𝓓^n_K`. -/
theorem tendsto_tsum_smul_of_dominated {X ι : Type*} {l : Filter X} {v : ι → 𝓓^{n}_{K}(E, F)}
    {c : X → ι → 𝕜} {c₀ : ι → 𝕜} {b : ℕ → ι → ℝ} (hb : ∀ k, Summable (b k))
    (hc : ∀ᶠ x in l, ∀ k m, ‖c x m‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m)
    (hc₀ : ∀ k m, ‖c₀ m‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m)
    (hlim : ∀ m, Tendsto (fun x ↦ c x m) l (𝓝 (c₀ m))) :
    Tendsto (fun x ↦ ∑' m, c x m • v m) l (𝓝 (∑' m, c₀ m • v m)) :=
  (ContDiffMapSupportedIn.withSeminorms 𝕜 E F n K).tendsto_tsum_smul_of_dominated
    hb hc hc₀ hlim

/-- **Continuity of dominated series.** If the products `‖c x m‖ N_k (v m)` are dominated by
summable sequences `b k m`, uniformly in `x`, and each coefficient depends continuously on `x`,
then so does `∑ m, c x m • v m`. -/
theorem continuous_tsum_smul_of_dominated {X ι : Type*} [TopologicalSpace X]
    {v : ι → 𝓓^{n}_{K}(E, F)} {c : X → ι → 𝕜} {b : ℕ → ι → ℝ} (hb : ∀ k, Summable (b k))
    (hc : ∀ x k m, ‖c x m‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m)
    (hcont : ∀ m, Continuous fun x ↦ c x m) :
    Continuous fun x ↦ ∑' m, c x m • v m :=
  continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_tsum_smul_of_dominated hb
    (Eventually.of_forall (hc ·)) (hc x₀) fun m ↦ (hcont m).continuousAt

/-- **Compactness of dominated series vanishing at infinity.** If moreover each coefficient
tends to zero at infinity, then the sums `∑ m, c x m • v m` and `0` form a compact set. -/
theorem isCompact_insert_range_tsum_smul_of_dominated {X ι : Type*} [TopologicalSpace X]
    {v : ι → 𝓓^{n}_{K}(E, F)} {c : X → ι → 𝕜} {b : ℕ → ι → ℝ} (hb : ∀ k, Summable (b k))
    (hc : ∀ x k m, ‖c x m‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m)
    (hcont : ∀ m, Continuous fun x ↦ c x m)
    (hlim : ∀ m, Tendsto (fun x ↦ c x m) (cocompact X) (𝓝 0)) :
    IsCompact (insert 0 (Set.range fun x ↦ ∑' m, c x m • v m)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Set.range_eq_empty]
  -- The dominating sequences are nonnegative, since they dominate the terms at `x₀`.
  have hc₀ (k : ℕ) (m : ι) : ‖(0 : 𝕜)‖ * N[𝕜]_{K, n, k} (v m) ≤ b k m := by
    rw [norm_zero, zero_mul]
    exact (by positivity : 0 ≤ ‖c x₀ m‖ * N[𝕜]_{K, n, k} (v m)).trans (hc x₀ k m)
  have h := tendsto_tsum_smul_of_dominated (c₀ := 0) hb (Eventually.of_forall (hc ·)) hc₀ hlim
  simp only [Pi.zero_apply, zero_smul, tsum_zero] at h
  exact h.isCompact_insert_range_of_cocompact (continuous_tsum_smul_of_dominated hb hc hcont)

end ContDiffMapSupportedIn
