/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
import TauCeti.Analysis.Calculus.ContDiff.Adjoint
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Continuous functions on the cotangent bundle, read in charts

A function `s(x, ξ)` of a point `x` of a manifold `M` modelled on `ℝⁿ` and a covector `ξ ∈ T*ₓM` is
read in a chart `e` as the function `(y, η) ↦ s(e⁻¹ y, ⟪η, ·⟫ ∘ de)` on `ℝⁿ × ℝⁿ`
(`TauCeti.chartCotangentSymbol`). The smooth homogeneous functions of
`TauCeti.homogeneousCotangentSymbols` ask for smoothness of these readings in every chart of the
maximal atlas, and smoothness in one chart around each point suffices
(`TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`), because two readings differ by the
smooth change of variables `(z, η) ↦ (τ z, (dτ_z⁻¹)† η)` of the transition `τ`
(`TauCeti.chartCotangentSymbol_eq_chartCotangentSymbol_trans`).

This file shows the same for continuity: a function on the cotangent bundle whose reading is
continuous on the chart target times all frequencies, in one chart of the maximal atlas around each
point, has continuous readings in every chart of the maximal atlas
(`TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`). Continuity in charts is the
regularity of symbols that are only continuous, such as the lifts of homogeneous symbols from one
factor of a product manifold to the product, which are continuous but need not be smooth along the
covectors vanishing on that factor, and the homotopies of principal symbols along which the index
is invariant (`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`).

## Main results

* `TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`: continuity of the readings in one
  chart around each point gives continuity in every chart of the maximal atlas.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- **Continuity in one chart around each point suffices.** If every point of `M` lies in the
source of a chart of the maximal atlas in which the reading of a function `s` on the cotangent
bundle is continuous on the chart target times all frequencies, then the reading of `s` in every
chart of the maximal atlas is continuous there. -/
theorem continuousOn_chartCotangentSymbol_of_forall_exists
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hloc : ∀ x, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M, x ∈ e.source ∧
      ContinuousOn (chartCotangentSymbol s e) (e.target ×ˢ univ))
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ContinuousOn (chartCotangentSymbol s e) (e.target ×ˢ univ) := by
  intro p hp
  obtain ⟨e', he', hx, hs'⟩ := hloc (e.symm p.1)
  set τ := e.symm.trans e'
  have hz : p.1 ∈ τ.source := by simp [τ, hp.1, hx]
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have he₁' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he'
  -- Near `p` the reading in `e` is the reading in `e'` after the change of variables `Φ`.
  set Φ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun q ↦ (τ q.1, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ τ q.1)) q.2)
  have hΦ : ContinuousAt Φ p :=
    (((contDiffAt_symm_trans_of_mem_maximalAtlas he he' hz).comp p contDiffAt_fst).prodMk
      (((contDiffAt_ringInverse_fderiv_symm_trans (m := ∞) (by simp) he he' hz).adjoint.comp p
        contDiffAt_fst).clm_apply contDiffAt_snd)).continuousAt
  have hev : chartCotangentSymbol s e' ∘ Φ =ᶠ[𝓝 p] chartCotangentSymbol s e := by
    filter_upwards [(τ.open_source.prod isOpen_univ).mem_nhds (mk_mem_prod hz (mem_univ p.2))]
      with q hq
    exact (chartCotangentSymbol_eq_chartCotangentSymbol_trans s he₁ he₁' hq.1 q.2).symm
  exact (((hs'.continuousAt ((e'.open_target.prod isOpen_univ).mem_nhds
    ⟨(τ.map_source hz).1, mem_univ _⟩)).comp hΦ).congr hev).continuousWithinAt

end TauCeti
