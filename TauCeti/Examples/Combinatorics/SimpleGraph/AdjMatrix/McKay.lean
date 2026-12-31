/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.McKay
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.MooreBound

/-!
# Examples for McKay's theorem

* The odd cycles `C₃, C₅, C₇, …` are `2`-regular and their girth tends to infinity, so their
  spectral measures converge weakly to the arcsine law on `[-2, 2]`, the Kesten–McKay law of
  degree `2`.
* The hypothesis on cycles is needed. Every vertex of `K₄` lies on a triangle, and the spectral
  measure of the `3`-regular graph `K₄` has third moment `6`, while the Kesten–McKay law of degree
  `3` has third moment `0`. So the constant sequence `K₄, K₄, …` does not converge to that law.
-/

open Filter MeasureTheory SimpleGraph TauCeti TauCeti.Probability
open scoped Topology

-- The spectral measures of the odd cycles converge to the arcsine law on `[-2, 2]`.
example : Tendsto (fun j : ℕ ↦ ((cycleGraph (2 * j + 3)).adjMatrix ℝ).spectralMeasure
      ((cycleGraph (2 * j + 3)).isHermitian_adjMatrix ℝ)) atTop
    (𝓝 ⟨arcsineMeasure.map fun t ↦ 4 * t - 2,
      kestenMcKay_two ▸ isProbabilityMeasure_kestenMcKay le_rfl⟩) := by
  simp only [← kestenMcKay_two]
  refine tendsto_spectralMeasure_kestenMcKay_of_tendsto_egirth le_rfl
    (fun j ↦ isRegularOfDegree_cycleGraph (by omega)) ?_
  -- The cycle `C₂ⱼ₊₃` is a Moore graph, so its girth is at least `2j + 3`.
  have hgirth (j : ℕ) : ((2 * j + 3 : ℕ) : ℕ∞) ≤ (cycleGraph (2 * j + 3)).egirth := by
    have hdiam : (cycleGraph (2 * j + 3)).diam = j + 1 := by
      rw [diam_cycleGraph]
      omega
    have h := ((card_eq_mooreBound_iff (G := cycleGraph (2 * j + 3)) (k := 2)
      (fun v ↦ (isRegularOfDegree_cycleGraph (by omega) v).le) (by omega)).1
        (by rw [hdiam, mooreBound_two_left, Fintype.card_fin]; ring)).2
    rwa [hdiam, show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at h
  refine tendsto_nhds_top_mono (ENat.tendsto_nhds_top_iff_natCast_lt.2 fun n ↦ ?_)
    (.of_forall hgirth)
  filter_upwards [eventually_ge_atTop n] with j hj
  exact_mod_cast (by omega : n < 2 * j + 3)

-- `K₄` is `3`-regular, but the constant sequence `K₄, K₄, …` does not converge to the law.
example : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
    ¬Tendsto (fun _ : ℕ ↦ ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).spectralMeasure
      ((⊤ : SimpleGraph (Fin 4)).isHermitian_adjMatrix ℝ)) atTop
        (𝓝 ⟨kestenMcKay 3, isProbabilityMeasure_kestenMcKay (by norm_num)⟩) := by
  refine ⟨IsRegularOfDegree.top, fun h ↦ ?_⟩
  -- The third moment of the spectral measure of `K₄` is `6`.
  have h3 : ∫ x, x ^ 3 ∂(((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).spectralMeasure
      ((⊤ : SimpleGraph (Fin 4)).isHermitian_adjMatrix ℝ) : Measure ℝ) = 6 := by
    have hcard : ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).card = 4 := by decide
    rw [Matrix.integral_pow_spectralMeasure, trace_adjMatrix_pow_three, hcard]
    norm_num
  rw [tendsto_const_nhds_iff.1 h, ProbabilityMeasure.coe_mk,
    integral_pow_kestenMcKay_of_odd 3 (by decide)] at h3
  norm_num at h3
