/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Homotopy

/-!
# Continuous families of continuous homogeneous symbols

Let `E` and `F` be complex vector bundles with finite-dimensional model fibres over a compact
manifold `M` modelled on `ℝⁿ`, and `y ↦ a y` a family of continuous positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` (`TauCeti.continuousSectionHomogeneousCotangentSymbols`),
indexed by a topological space. The family is continuous if its readings in charts and frames are
jointly continuous in the parameter, the position and the nonzero frequency. This file shows that
invertibility of the symbols at the nonzero covectors is then an open condition on the parameter,
and that near a parameter `y₀` with `a y₀` invertible even the straight lines from `a y₀` to `a y`
consist of invertible symbols. The straight lines are what comparisons of Fredholm indices use.

For smooth symbols and the topology of homogeneous symbols the corresponding statement is
`TauCeti.eventually_forall_bijective_smul_add_smul_of_isCompact`.

## Main results

* `TauCeti.eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading`: short
  segments of a continuous family of continuous symbols are invertible at the nonzero covectors.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §§5 and 6.
-/

public section

noncomputable section

open Bundle Set Metric Filter
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading
  tsupport_prod_sphere_subset_chartFrameDomain)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ} {X : Type*} [TopologicalSpace X]

/-- **Short segments of a continuous family of continuous symbols are invertible.** On a compact
manifold, let `y ↦ a y` be a family of continuous positively homogeneous `Hom(E, F)`-valued symbols
of degree `m` whose readings in the charts of the maximal atlas and the trivializations of `E` and
`F` are jointly continuous in `y`, the position and the nonzero frequency. If `a y₀` is bijective at
every nonzero covector, then for every `y` near `y₀` the straight line `(1 - τ) a y₀ + τ a y`,
`τ ∈ [0, 1]`, is bijective at every nonzero covector. -/
theorem eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
    {a : X → continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (ha : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
        ContinuousOn (fun p : X × CoordinateSpace n × CoordinateSpace n ↦
          chartFrameReading t t' c (a p.1).val p.2) (univ ×ˢ chartFrameDomain t t' c))
    {y₀ : X} (h₀ : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((a y₀).val x ξ)) :
    ∀ᶠ y in 𝓝 y₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective (((1 - τ : ℝ) : ℂ) • (a y₀).val x ξ + (τ : ℂ) • (a y).val x ξ) := by
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  have hK (i : Fin N) := tsupport_prod_sphere_subset_chartFrameDomain (hθT i)
  have hmem (y : X) := mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (a y).property
  -- The readings of `a y₀` at unit frequencies over the support of `θᵢ` have a margin `δᵢ` of
  -- invertibility; `a y₀` is regarded as a constant homotopy.
  choose δ hδ hδinv using fun i ↦ exists_forall_dist_chartFrameReading_lt_isInvertible (hc i)
    (trivializationAt V E (x i)) (trivializationAt W F (x i)) (hθT i) (H := fun _ ↦ (a y₀).val)
    ((((hmem y₀).2.2 _ (hc i) _ _).mono (hK i)).comp continuousOn_snd fun _ hq ↦ hq.2)
    fun _ _ ↦ h₀
  -- By compactness the readings of `a y` there are within `δᵢ` of those of `a y₀` for `y` near
  -- `y₀`.
  have hnear (i : Fin N) : ∀ᶠ y in 𝓝 y₀, ∀ z ∈ tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1,
      dist (chartFrameReading (trivializationAt V E (x i)) (trivializationAt W F (x i))
          (chartAt (CoordinateSpace n) (x i)) (a y).val z)
        (chartFrameReading (trivializationAt V E (x i)) (trivializationAt W F (x i))
          (chartAt (CoordinateSpace n) (x i)) (a y₀).val z) < δ i := by
    refine ((θ i).hasCompactSupport.isCompact.prod
      (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hU := (Bundle.Trivialization.isOpen_chartFrameDomain (trivializationAt V E (x i))
      (trivializationAt W F (x i)) (chartAt (CoordinateSpace n) (x i))).mem_nhds (hK i hz)
    have h₁ := (ha _ (hc i) (trivializationAt V E (x i))
      (trivializationAt W F (x i))).continuousAt (prod_mem_nhds (x := y₀) univ_mem hU)
    have h₂ := (((hmem y₀).2.2 _ (hc i) (trivializationAt V E (x i))
      (trivializationAt W F (x i))).continuousAt hU).comp
        (x := (y₀, z)) (f := Prod.snd) continuousAt_snd
    exact (h₁.dist h₂).eventually_lt continuousAt_const (by simpa using hδ i)
  filter_upwards [eventually_all.2 hnear] with y hy τ hτ x' ξ hξ
  exact bijective_smul_add_smul_of_dist_lt hc _ _ hθ hθT
    (fun i ↦ hδinv i 0 (left_mem_Icc.2 zero_le_one)) (hmem y₀).2.1 (hmem y).2.1
    (fun i _ _ _ _ ↦ by simpa using hδ i)
    (fun i z hz u hu ↦ hy i (z, u) ⟨hz, by simpa using hu⟩) hτ x' hξ

end TauCeti
