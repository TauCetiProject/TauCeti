/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.SingularDirection
public import TauCeti.Geometry.RealAnalytic.Semianalytic.CommonZeros

/-!
# Finite jets detecting singular directions

The incidence set in Łojasiewicz, *Triangulation of semi-analytic sets* (1964), §2, Lemma 3,
consists of the pairs `(x, v)` for which the restriction of `f` to the line `x + ξ • v`
vanishes near `ξ = 0`. Near any such pair, and also off the incidence set, there is a uniform
finite bound on the orders of the directional derivatives needed to test this condition.
The zeroth derivative is included. This holds over both `ℝ` and `ℂ`, so it applies also on a
complex neighbourhood for a holomorphic extension of `f`.

For a real analytic map the incidence set is therefore semianalytic at every pair based at a
point of analyticity. This allows local normal decomposition before projecting to directions.
-/

public section

open Filter Set Topology TauCeti

namespace AnalyticAt

/-- On a neighbourhood in the space of pairs of points and directions, vanishing on a line
as a germ is detected by the directional derivatives up to one fixed order. -/
theorem exists_eventually_apply_add_smul_eq_zero_iff_forall_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v : E) :
    ∃ N : ℕ, ∀ᶠ q : E × E in 𝓝 (x, v), (∀ᶠ ξ in 𝓝 (0 : 𝕜), f (q.1 + ξ • q.2) = 0) ↔
      ∀ n ≤ N, iteratedFDeriv 𝕜 n f q.1 (fun _ ↦ q.2) = 0 := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  obtain ⟨I, hI, he⟩ := exists_finite_forall_eq_zero_iff_of_analyticOnNhd hV
    fun n ↦ (h.iteratedFDeriv_apply_diag n).restrictScalars (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := hI.bddAbove
  refine ⟨N, ?_⟩
  filter_upwards [hV, he] with q hq hq'
  rw [(h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff]
  exact ⟨fun ha n _ ↦ ha n, fun ha ↦ hq'.mpr fun n hn ↦ ha n (hN hn)⟩

/-- The incidence set of singular directions of a real analytic map is semianalytic locally
in the pair of base point and direction. -/
theorem semianalyticAt_setOf_eventually_apply_add_smul_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (v : E) :
    SemianalyticAt {q : E × E | ∀ᶠ ξ in 𝓝 (0 : ℝ), f (q.1 + ξ • q.2) = 0} (x, v) := by
  obtain ⟨U, hU, h⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hV : U ×ˢ (univ : Set E) ∈ 𝓝 (x, v) := prod_mem_nhds hU univ_mem
  apply (semianalyticAt_setOf_forall_eq_zero hV h.iteratedFDeriv_apply_diag).congr
  filter_upwards [hV] with q hq
  exact (h q.1 hq.1).eventually_apply_add_smul_eq_zero_iff.symm

end AnalyticAt
