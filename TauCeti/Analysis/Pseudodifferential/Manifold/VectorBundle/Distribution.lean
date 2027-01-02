/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TestLinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartCutoffs
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding.Schwartz
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartReading

/-!
# Pseudodifferential operators between bundles on bundle tests and their duals

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`).
Since `P` is properly supported, it sends compactly supported smooth sections of `E` to compactly
supported smooth sections of `F`. This file proves that it does so continuously for the test
topologies, so that `P` acts on the bundle tests `TauCeti.BundleTest` as a continuous linear map
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`). Its transpose, the precomposition
`T ↦ T ∘ P`, then acts on continuous linear functionals on the bundle tests of `F`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`). For a differential operator, which is
local, the same transpose is `TauCeti.BundleTest.localOperatorDualCLM`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_eq_localOperatorDualCLM`). On a compact
manifold, the action on scalar test functions of the operators of
`TauCeti.classicalPseudodifferentialOperators` is `TauCeti.BundleTest.pseudodifferentialCLM`.

## The argument

The test topology is the final locally convex topology of its fixed-compact support stages
(`TauCeti.BundleTest.continuous_iff_continuous_comp`). On the stage of a compact set `K`, a test is
the sum of the extensions, through charts `c` of the maximal atlas and frames `t`, of its chart
localizations, test functions supported in fixed compact subsets `L` of the chart targets
(`TauCeti.ChartCutoffs.sum_chartTestCLM_localize`). So it suffices that `φ ↦ P (ext φ)` is
continuous from `𝓓_L(ℝⁿ, V)` to the bundle tests of `F`. Proper support puts all these outputs in
one compact set `K'`, on which they are again sums of chart extensions of their localizations, and
it suffices that each localization `φ ↦ loc (P (ext φ))`, with values in `𝓓_{L'}(ℝⁿ, W)`, is
continuous.

This is an estimate. In a basis of `W`, the coordinates of `loc (P (ext φ))` are chart readings
of cut-off frame coefficients of `P (ext φ)`, so by the Sobolev embedding their derivatives of order
`i` are bounded by their `H^r` norms for `r > i + n / 2`. The Sobolev estimate between two charts
(`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`)
bounds these by the `H^{r + m}` norms of the coordinates of `φ`, which depend continuously on `φ`.

## Main declarations

* `TauCeti.BundleTest.sectionPseudodifferentialCLM`: the action of `P` on bundle tests, as a
  continuous linear map, with `TauCeti.BundleTest.sectionPseudodifferentialCLM_apply`, its
  underlying map `TauCeti.IsSectionProperlySupported.testLinearMap`
  (`TauCeti.BundleTest.sectionPseudodifferentialCLM_eq_testLinearMap`) and, on a
  compact manifold, `TauCeti.BundleTest.sectionPseudodifferentialCLM_ofCompactSpace`, the
  identity, linearity and composition rules `TauCeti.BundleTest.sectionPseudodifferentialCLM_id`,
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_add`,
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_sub`,
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_zero`,
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_ofReal_smul`,
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_smul` and
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_comp`, the cutoff rule
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_smul_comp_smul` (a case of
  `TauCeti.BundleTest.smulLeftCLM_comp_comp_smulLeftCLM_apply_eq`), and the comparison
  `TauCeti.BundleTest.sectionPseudodifferentialCLM_eq_localOperatorCLM`.
* `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM`: the same action as a continuous
  complex-linear map, with `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_apply`, its
  underlying real-linear map
  `TauCeti.BundleTest.restrictScalars_sectionPseudodifferentialComplexCLM`, and the rules
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_add`,
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_sub`,
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_smul`,
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_zero`,
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_comp` and
  `TauCeti.BundleTest.sectionPseudodifferentialComplexCLM_id`.
* `TauCeti.BundleTest.exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset`,
  `TauCeti.BundleTest.exists_isCompact_forall_sectionPseudodifferentialCLM_apply_eq_zero`: the
  two halves of proper support for the action on bundle tests.
* `TauCeti.BundleTest.sectionPseudodifferentialDualCLM`: its transpose on functionals on bundle
  tests, with `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_apply`, the identity, addition
  and composition rules `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_id`,
  `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_add` and
  `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_comp` (composites in the reverse order),
  compatibility with maps of the values
  `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_postcomp`, and the comparison
  `TauCeti.BundleTest.sectionPseudodifferentialDualCLM_eq_localOperatorDualCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (properly supported pseudodifferential operators on manifolds and their action on
  distributions).
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace ContMDiffSection MeasureTheory
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The core estimate.** Let `c` and `c'` be charts of the maximal atlas over which `E` and `F`
are trivialized by `t` and `t'`. Extend a test function `φ` supported in a compact subset `L` of
the target of `c` through `c` and `t`, apply `P`, and localize the result through `c'`, `t'` and a
cutoff `ψ`. The derivatives of order `i` of this localization are bounded by the `H^{r + m}` norms
of the coordinates of `φ`, for `r = i + n + 1`. -/
private theorem exists_seminorm_chartLocalization_apply_chartTestSection_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {L : Compacts (CoordinateSpace n)} (hL : (L : Set (CoordinateSpace n)) ⊆ c.target)
    {c' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hct' : c'.source ⊆ t'.baseSet)
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ c'.source) (L' : Compacts (CoordinateSpace n))
    (hL' : (L' : Set (CoordinateSpace n)) ⊆ c'.target) (hψ : MapsTo c' (tsupport ψ) L') (i : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ φ : 𝓓_{L}(CoordinateSpace n, V),
      ContDiffMapSupportedIn.seminorm ℝ (CoordinateSpace n) W ⊤ L' i
        (t'.chartLocalization c' (contMDiffOn_symm_of_mem_maximalAtlas hc') hct' ψ L' hL' hψ
          (P (t.chartTestSection c (contMDiffOn_of_mem_maximalAtlas hc) hct
            (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)).val)) ≤
      A * ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM (i + n + 1 + m) 2
        (ContDiffMapSupportedIn.toSchwartzMapCLM ℂ (ContDiffMapSupportedIn.postcompCLM
          ((Module.finBasis ℂ V).coord k).toContinuousLinearMap φ))‖ := by
  -- Cutoffs: `ψin = 1` near `L` in the chart `c`, `ρ = 1` on `c⁻¹ (supp ψin)` inside the base set
  -- of `t`, the reading `ψ'` of `ψ` in `c'`, and `χ = 1` on `supp ψ` inside the base set of `t'`.
  obtain ⟨ψin, hψin, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨c.target, c.open_target⟩) (n := ⊤) L.isCompact hL
  obtain ⟨ρ, hρs, hρ1, -, hρt, -⟩ :=
    (c.isCompact_symm_image_tsupport ψin).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, CoordinateSpace n) t.open_baseSet (image_subset_iff.2 fun y hy ↦
        hct (c.map_target (ψin.tsupport_subset hy)))
  obtain ⟨ψ', -, hψ'⟩ := c'.exists_testFunction_apply_eq
    (contMDiffOn_symm_of_mem_maximalAtlas hc') hψc hψs
  obtain ⟨χ, hχs, hχ1, -, hχt, -⟩ := hψc.isCompact.exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, CoordinateSpace n) t'.open_baseSet (hψs.trans hct')
  have hψin1 (y : CoordinateSpace n) (hy : y ∈ (L : Set (CoordinateSpace n))) : ψin y = 1 :=
    hψin.self_of_nhdsSet y hy
  set ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨ρ, hρs⟩
  have hρψ (y : CoordinateSpace n) (hy : y ∈ tsupport ψin) : ρ' (c.symm y) = 1 :=
    hρ1.self_of_nhdsSet _ (mem_image_of_mem _ hy)
  set r : ℝ := i + n + 1
  -- The Sobolev embedding in `c'`, and the Sobolev estimate between the charts `c` and `c'`.
  obtain ⟨Cemb, hCemb0, hCemb⟩ :=
    SchwartzMap.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpaceCLM
      (E := CoordinateSpace n) (F := ℂ) (s := r) (k := i)
      (by simp only [r, finrank_euclideanSpace_fin]; linarith)
  choose C hC using fun l ↦
    exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le hP hc'
      hc ψ' t' ⟨χ, hχs⟩ hχt ((Module.finBasis ℂ W).coord l).toContinuousLinearMap ψin t ρ' hρt
    hρψ (Module.finBasis ℂ V) (r + m)
  refine ⟨∑ l, ‖Module.finBasis ℂ W l‖ * (Cemb * |C l|), by positivity, fun φ ↦ ?_⟩
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity) i _).2 fun x _ ↦
    ((Module.finBasis ℂ W).norm_iteratedFDeriv_le_sum
      ((ContDiffMapSupportedIn.contDiff _).of_le (mod_cast le_top)).contDiffAt).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := hC l (t.chartTestSection c (contMDiffOn_of_mem_maximalAtlas hc) hct
    (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)).val
  rw [t.ofReal_cutoffPullback_smul_chartTestSection hc hct hL hψin1, add_sub_cancel_right] at h
  simp_rw [t.cutoffPushforwardSchwartz_cutoffFrameCoeff_chartTestSection hc hct hL hψin1 _ hρt
    hρψ] at h
  simp_rw [← LinearMap.coe_toContinuousLinearMap' ((Module.finBasis ℂ W).coord l),
    t'.apply_chartLocalization_eq_cutoffPushforwardSchwartz hc' hct' ψ L' hL' hψ hψ' ⟨χ, hχs⟩ hχt
      (fun x hx ↦ hχ1.self_of_nhdsSet x hx)]
  refine (hCemb _ i le_rfl x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))) hCemb0

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- Extending a test function `φ` supported in a compact subset `L` of the target of a chart `c`
through `c` and `t`, applying `P` and localizing the result through a chart `c'`, a
trivialization `t'` and a cutoff `ψ`, is continuous in `φ`. -/
private theorem continuous_chartLocalization_apply_chartTestSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {L : Compacts (CoordinateSpace n)} (hL : (L : Set (CoordinateSpace n)) ⊆ c.target)
    {c' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hct' : c'.source ⊆ t'.baseSet)
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ c'.source) (L' : Compacts (CoordinateSpace n))
    (hL' : (L' : Set (CoordinateSpace n)) ⊆ c'.target) (hψ : MapsTo c' (tsupport ψ) L') :
    Continuous fun φ : 𝓓_{L}(CoordinateSpace n, V) ↦
      t'.chartLocalization c' (contMDiffOn_symm_of_mem_maximalAtlas hc') hct' ψ L' hL' hψ
        (P (t.chartTestSection c (contMDiffOn_of_mem_maximalAtlas hc) hct
          (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)).val) := by
  -- The map is additive, and by the core estimate its seminorms are bounded by functions of `φ`
  -- that are continuous and vanish at `0`; so it is continuous at `0`.
  let g : 𝓓_{L}(CoordinateSpace n, V) →+ 𝓓_{L'}(CoordinateSpace n, W) :=
    { toFun := fun φ ↦ t'.chartLocalization c' (contMDiffOn_symm_of_mem_maximalAtlas hc') hct' ψ
        L' hL' hψ (P (t.chartTestSection c (contMDiffOn_of_mem_maximalAtlas hc) hct
          (TestFunction.ofSupportedInCLM ℝ (Ω := ⟨c.target, c.open_target⟩) hL φ)).val)
      map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]
      map_add' := fun _ _ ↦ by simp only [map_add, Submodule.coe_add] }
  refine continuous_of_continuousAt_zero g ?_
  rw [ContinuousAt,
    (ContDiffMapSupportedIn.withSeminorms ℝ (CoordinateSpace n) W ⊤ L').tendsto_nhds g (g 0)]
  intro i ε hε
  obtain ⟨A, -, hAg⟩ := exists_seminorm_chartLocalization_apply_chartTestSection_le hP hc t hct
    hL hc' t' hct' ψ hψc hψs L' hL' hψ i
  set Q : 𝓓_{L}(CoordinateSpace n, V) → ℝ := fun φ ↦ ∑ k,
    ‖SchwartzMap.toBesselPotentialSpaceCLM (i + n + 1 + m) 2
      (ContDiffMapSupportedIn.toSchwartzMapCLM ℂ (ContDiffMapSupportedIn.postcompCLM
        ((Module.finBasis ℂ V).coord k).toContinuousLinearMap φ))‖ with hQ
  have hQc : Continuous Q := continuous_finsetSum _ fun _ _ ↦ by fun_prop
  have ht : Tendsto (fun φ ↦ (A + 1) * Q φ) (𝓝 0) (𝓝 0) := by
    simpa [hQ] using (hQc.tendsto 0).const_mul (A + 1)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with φ hφ
  rw [map_zero, sub_zero]
  exact (hAg φ).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hφ)

/-! ### The action on bundle tests -/

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- Extending test functions supported in a compact subset `L` of the target of a chart `c` of the
maximal atlas through `c` and a trivialization `t`, and then applying `P`, is continuous. -/
private theorem continuous_testLinearMap_chartTestCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : ChartCutoffs 𝓘(ℝ, CoordinateSpace n) M ⊤ M)
    (hA : ∀ x, A.chart x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAF : ∀ x, (A.chart x).source ⊆ (trivializationAt W F x).baseSet)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {L : Compacts (CoordinateSpace n)} (hL : (L : Set (CoordinateSpace n)) ⊆ c.target) :
    Continuous fun φ : 𝓓_{L}(CoordinateSpace n, V) ↦
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap
        (t.chartTestCLM c (contMDiffOn_of_mem_maximalAtlas hc) hct
          (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)) := by
  set hP' := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
  -- The outputs are supported in a fixed compact set `K'`.
  have hK : IsCompact (c.symm '' L) :=
    L.isCompact.image_of_continuousOn (c.continuousOn_symm.mono hL)
  obtain ⟨K', hK', hPK, -⟩ := isSectionProperlySupported_iff.1 hP' _ hK
  have hsupp (φ : 𝓓_{L}(CoordinateSpace n, V)) :
      closure {x | hP'.testLinearMap (t.chartTestCLM c (contMDiffOn_of_mem_maximalAtlas hc) hct
        (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)) x ≠ 0} ⊆ K' := by
    have h := hPK (t.chartTestSection c (contMDiffOn_of_mem_maximalAtlas hc) hct
      (TestFunction.ofSupportedIn (Ω := ⟨c.target, c.open_target⟩) hL φ)).val (by
        rw [Bundle.Trivialization.tsupport_chartTestSection]
        exact image_mono φ.tsupport_subset)
    rwa [← ContMDiffSection.tsupport_def, hP'.val_symm_testLinearMap, t.val_symm_chartTestCLM]
  -- Decompose the outputs along the chart cutoffs meeting `K'`.
  have heq := funext fun φ ↦ (A.sum_chartTestCLM_localize (fun y ↦ trivializationAt W F y) hAF
    hK' (hsupp φ)).symm
  rw [heq]
  refine continuous_finsetSum _ fun y _ ↦ (ContinuousLinearMap.continuous _).comp ?_
  refine ((TestFunction.ofSupportedInCLM ℝ (A.chartSupport_subset_target y)).continuous.comp
    (continuous_chartLocalization_apply_chartTestSection hP hc t hct hL (hA y)
      (trivializationAt W F y) (hAF y) (A.cutoff y) (A.isCompact_tsupport y) (A.tsupport_subset y)
      (A.chartSupport y) (A.chartSupport_subset_target y) (A.mapsTo_chartSupport y))).congr
    fun φ ↦ ?_
  rw [A.localize_apply, Function.comp_apply, TestFunction.coe_ofSupportedInCLM,
    hP'.val_symm_testLinearMap, t.val_symm_chartTestCLM]

variable [SigmaCompactSpace M]

/-- A properly supported classical pseudodifferential operator acts continuously on bundle
tests. -/
private theorem continuous_testLinearMap (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    Continuous (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap := by
  obtain ⟨A, hA, hAEF⟩ := ChartCutoffs.exists_mem_maximalAtlas_source_subset
    (E := CoordinateSpace n) (n := ⊤)
    (fun x ↦ (trivializationAt V E x).open_baseSet.inter (trivializationAt W F x).open_baseSet)
    fun x ↦ ⟨FiberBundle.mem_baseSet_trivializationAt' x,
      FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hAE x : (A.chart x).source ⊆ (trivializationAt V E x).baseSet :=
    (hAEF x).trans inter_subset_left
  have hAF x : (A.chart x).source ⊆ (trivializationAt W F x).baseSet :=
    (hAEF x).trans inter_subset_right
  set hP' := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (fun x : M ↦ trivializationAt V E x) (fun x ↦ ⟨_, (trivializationAt V E x).open_baseSet⟩)
    fun _ ↦ subset_rfl
  refine (BundleTest.continuous_iff_continuous_comp (hP'.testLinearMap.restrictScalars ℝ)).2
    fun K ↦ ?_
  -- On the stage of `K`, a test is the sum of the chart extensions of its localizations.
  have heq := funext fun σ ↦ congrArg hP'.testLinearMap
    (A.sum_chartTestCLM_localize (fun x ↦ trivializationAt V E x) hAE K.isCompact
      (BundleTest.tsupport_ofSupportedIn_subset K σ)).symm
  refine (Continuous.congr ?_ fun σ ↦ (congrFun heq σ).symm)
  simp_rw [map_sum]
  refine continuous_finsetSum _ fun x _ ↦ ?_
  refine ((continuous_testLinearMap_chartTestCLM hP A hA hAF (hA x) (trivializationAt V E x)
    (hAE x) (A.chartSupport_subset_target x)).comp
      (((trivializationAt V E x).chartLocalizationCLM (A.chart x) (A.contMDiffOn_chart_symm x)
        (hAE x) (A.cutoff x) (A.chartSupport x) (A.chartSupport_subset_target x)
        (A.mapsTo_chartSupport x)).continuous.comp (BundleTest.continuous_ofSupportedIn K))).congr
    fun σ ↦ ?_
  simp only [Function.comp_apply, A.localize_apply,
    Bundle.Trivialization.chartLocalizationCLM_apply]

namespace BundleTest

variable (P) in
/-- **Pseudodifferential operators act on bundle tests.** A classical pseudodifferential operator
`P : Γ(E) → Γ(F)` between bundles is properly supported, so it sends compactly supported smooth
sections of `E` to compactly supported smooth sections of `F`, and it does so continuously for the
test topologies. -/
def sectionPseudodifferentialCLM (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F where
  toLinearMap :=
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap.restrictScalars ℝ
  cont := continuous_testLinearMap hP

/-- The complex-linear map underlying the action of `P` on bundle tests is
`TauCeti.IsSectionProperlySupported.testLinearMap`. -/
theorem sectionPseudodifferentialCLM_eq_testLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialCLM P hP s =
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap s :=
  (rfl)

/-- The action of `P` on a bundle test is the action of `P` on its underlying section. -/
@[simp]
theorem sectionPseudodifferentialCLM_apply (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M) :
    sectionPseudodifferentialCLM P hP Φ x = P ((ofCompactlySupported _ V E).symm Φ).val x := by
  rw [sectionPseudodifferentialCLM_eq_testLinearMap, ← toSection_eq_val (𝕜 := ℂ) Φ]
  exact (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap_apply Φ x

/-- The action of `P` on bundle tests does not depend on the order assigned to `P`. -/
theorem sectionPseudodifferentialCLM_eq_of_mem {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialCLM P hP = sectionPseudodifferentialCLM P hP' :=
  ContinuousLinearMap.ext fun _ ↦ BundleTest.ext fun _ ↦ by
    rw [sectionPseudodifferentialCLM_apply, sectionPseudodifferentialCLM_apply]

/-- On a compact manifold, a pseudodifferential operator acts on the bundle test of a smooth
section as it acts on the section. -/
@[simp]
theorem sectionPseudodifferentialCLM_ofCompactSpace [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionPseudodifferentialCLM P hP (ofCompactSpace _ V E s) = ofCompactSpace _ W F (P s) :=
  BundleTest.ext fun x ↦ by simp

/-- For a local operator, such as a differential operator, the action on bundle tests is the
action of local operators, `TauCeti.BundleTest.localOperatorCLM`. -/
theorem sectionPseudodifferentialCLM_eq_localOperatorCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0) :
    sectionPseudodifferentialCLM P hP = localOperatorCLM (P.restrictScalars ℝ) hloc :=
  ContinuousLinearMap.ext fun _ ↦ BundleTest.ext fun _ ↦ by
    rw [sectionPseudodifferentialCLM_apply]
    exact (localOperatorCLM_apply (P := P.restrictScalars ℝ) hloc _ _).symm

/-- The identity acts on bundle tests as the identity. -/
@[simp]
theorem sectionPseudodifferentialCLM_id
    (hP : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators) :
    sectionPseudodifferentialCLM LinearMap.id hP =
      ContinuousLinearMap.id ℝ (BundleTest 𝓘(ℝ, CoordinateSpace n) V E) := by
  ext
  simp

/-- The action on bundle tests of a sum is the sum of the actions, at any orders. -/
theorem sectionPseudodifferentialCLM_add {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P + P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialCLM (P + P') hPP' =
      sectionPseudodifferentialCLM P hP + sectionPseudodifferentialCLM P' hP' := by
  ext
  simp

/-- The action on bundle tests of a difference is the difference of the actions, at any orders. -/
theorem sectionPseudodifferentialCLM_sub {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P - P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialCLM (P - P') hPP' =
      sectionPseudodifferentialCLM P hP - sectionPseudodifferentialCLM P' hP' := by
  ext
  simp

/-- The zero operator acts on bundle tests as zero. -/
@[simp]
theorem sectionPseudodifferentialCLM_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialCLM 0 h = 0 := by
  ext
  simp

/-- The action on bundle tests of a real multiple is the multiple of the action, at any orders. -/
theorem sectionPseudodifferentialCLM_ofReal_smul (c : ℝ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialCLM ((c : ℂ) • P) hcP = c • sectionPseudodifferentialCLM P hP := by
  ext s x
  -- Keep the complex scalar `(c : ℂ)` on the operator side, matching the real scalar pointwise.
  simp [-Complex.coe_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- The action of a pseudodifferential operator on bundle tests is complex-linear. -/
@[simp]
theorem sectionPseudodifferentialCLM_smul (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (a : ℂ) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialCLM P hP (a • s) = a • sectionPseudodifferentialCLM P hP s := by
  simp only [sectionPseudodifferentialCLM_eq_testLinearMap, map_smul]

omit [T2Space M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [SigmaCompactSpace M] in
/-- If a continuous linear map `A` of bundle tests acts as `P` on the underlying sections, then
`f A g`, for smooth real functions `f` and `g`, acts as `f P g`. -/
theorem smulLeftCLM_comp_comp_smulLeftCLM_apply_eq
    {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F}
    (hA : ∀ (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M),
      A s x = P ((ofCompactlySupported _ V E).symm s).val x)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E)
    (x : M) :
    (smulLeftCLM f ∘L A ∘L smulLeftCLM g) s x =
      (ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)))
        ((ofCompactlySupported _ V E).symm s).val x := by
  simp only [ContinuousLinearMap.comp_apply, smulLeftCLM_apply, hA, LinearMap.smul_apply,
    LinearMap.comp_apply, ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  -- Both sides cut off the section by `g` pointwise.
  congr 3
  ext z
  simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- Cutting off `P` by smooth functions `f` and `g` cuts off its action on bundle tests by `f`
and `g`. -/
theorem sectionPseudodifferentialCLM_smul_comp_smul {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {m' : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialCLM _ hQ =
      smulLeftCLM f ∘L sectionPseudodifferentialCLM P hP ∘L smulLeftCLM g := by
  ext s x
  rw [sectionPseudodifferentialCLM_apply]
  exact (smulLeftCLM_comp_comp_smulLeftCLM_apply_eq (sectionPseudodifferentialCLM_apply hP)
    f g s x).symm

/-- The action on bundle tests of a composite is the composite of the actions. -/
theorem sectionPseudodifferentialCLM_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ U] {m' : ℝ}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRP : R ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m) :=
      comp_mem_sectionClassicalPseudodifferentialOperators (P := P) (R := R) hR hP) :
    sectionPseudodifferentialCLM (R ∘ₗ P) hRP =
      (sectionPseudodifferentialCLM R hR).comp (sectionPseudodifferentialCLM P hP) :=
  ContinuousLinearMap.ext fun s ↦ by
    simp only [ContinuousLinearMap.comp_apply, sectionPseudodifferentialCLM_eq_testLinearMap]
    exact LinearMap.congr_fun
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hR).1.testLinearMap_comp
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1) s

/-! ### The complex-linear action on bundle tests -/

variable (P) in
/-- **The complex-linear action on bundle tests** of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` between complex bundles: the action
`TauCeti.BundleTest.sectionPseudodifferentialCLM`, as a continuous complex-linear map. -/
def sectionPseudodifferentialComplexCLM (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L[ℂ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F where
  toFun := sectionPseudodifferentialCLM P hP
  map_add' := map_add _
  map_smul' := sectionPseudodifferentialCLM_smul hP
  cont := (sectionPseudodifferentialCLM P hP).continuous

/-- The underlying real-linear map of the complex-linear action on bundle tests. -/
@[simp]
theorem restrictScalars_sectionPseudodifferentialComplexCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialComplexCLM P hP).restrictScalars ℝ =
      sectionPseudodifferentialCLM P hP :=
  (rfl)

/-- The complex-linear action of `P` on a bundle test is the action of `P` on its underlying
section. -/
@[simp]
theorem sectionPseudodifferentialComplexCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M) :
    sectionPseudodifferentialComplexCLM P hP s x =
      P ((ofCompactlySupported _ V E).symm s).val x :=
  sectionPseudodifferentialCLM_apply hP s x

/-- The complex-linear action on bundle tests does not depend on the order at which `P` is
classical. -/
theorem sectionPseudodifferentialComplexCLM_eq_of_mem {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialComplexCLM P hP = sectionPseudodifferentialComplexCLM P hP' := by
  ext
  simp

/-- The complex-linear action on bundle tests is additive in the operator, at any orders. -/
theorem sectionPseudodifferentialComplexCLM_add {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P + P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialComplexCLM (P + P') hPP' =
      sectionPseudodifferentialComplexCLM P hP + sectionPseudodifferentialComplexCLM P' hP' := by
  ext
  simp

/-- The complex-linear action on bundle tests of a difference is the difference of the actions, at
any orders. -/
theorem sectionPseudodifferentialComplexCLM_sub {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P - P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialComplexCLM (P - P') hPP' =
      sectionPseudodifferentialComplexCLM P hP - sectionPseudodifferentialComplexCLM P' hP' := by
  ext
  simp

/-- The complex-linear action on bundle tests is complex-homogeneous in the operator, at any
orders. -/
theorem sectionPseudodifferentialComplexCLM_smul (c : ℂ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : c • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialComplexCLM (c • P) hcP =
      c • sectionPseudodifferentialComplexCLM P hP := by
  ext
  simp

/-- The zero operator acts on bundle tests as zero. -/
@[simp]
theorem sectionPseudodifferentialComplexCLM_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialComplexCLM 0 h = 0 := by
  ext
  simp

/-- The complex-linear action on bundle tests of a composite, at any order, is the composite of the
actions. -/
theorem sectionPseudodifferentialComplexCLM_comp {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ U] {m' m'' : ℝ}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRP : R ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialComplexCLM (R ∘ₗ P) hRP =
      (sectionPseudodifferentialComplexCLM R hR).comp (sectionPseudodifferentialComplexCLM P hP) :=
  (sectionPseudodifferentialComplexCLM_eq_of_mem hRP
    (comp_mem_sectionClassicalPseudodifferentialOperators hR hP)).trans <|
    -- Both sides have the same underlying functions as in the real-linear statement.
    ContinuousLinearMap.ext fun s ↦ DFunLike.congr_fun (sectionPseudodifferentialCLM_comp hR hP) s

/-- The identity, at any order, acts on bundle tests as the identity. -/
@[simp]
theorem sectionPseudodifferentialComplexCLM_id
    (h : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialComplexCLM LinearMap.id h =
      ContinuousLinearMap.id ℂ (BundleTest 𝓘(ℝ, CoordinateSpace n) V E) := by
  ext
  simp

/-- **Pseudodifferential operators have compactly supported outputs.** For every compact `L ⊆ M`
there is a compact `L' ⊆ M` containing the supports of the `P t` for all bundle tests `t` of `E`
supported in `L`. -/
theorem exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {L : Set M} (hL : IsCompact L) :
    ∃ L' : Set M, IsCompact L' ∧ ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      closure {x | t x ≠ 0} ⊆ L → closure {x | sectionPseudodifferentialCLM P hP t x ≠ 0} ⊆ L' := by
  obtain ⟨L', hL', hPL', -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 L hL
  refine ⟨L', hL', fun t ht ↦ ?_⟩
  -- The coercion of a bundle test `t` to a section elaborates to
  -- `((ofCompactlySupported _ V E).symm t).val`, so `ht` is a support bound for that section.
  have := hPL' ((ofCompactlySupported _ V E).symm t).val (by rwa [ContMDiffSection.tsupport_def])
  simpa [ContMDiffSection.tsupport_def] using this

/-- **Pseudodifferential operators have finite propagation.** For every compact `K ⊆ M` there is a
compact `K' ⊆ M` such that `P t` vanishes on `K` whenever the bundle test `t` of `E` vanishes near
`K'`. -/
theorem exists_isCompact_forall_sectionPseudodifferentialCLM_apply_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      (∀ᶠ y in 𝓝ˢ K', t y = 0) → ∀ x ∈ K, sectionPseudodifferentialCLM P hP t x = 0 := by
  obtain ⟨K', hK', -, hPK'⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 K hK
  refine ⟨K', hK', fun t ht x hx ↦ ?_⟩
  rw [sectionPseudodifferentialCLM_apply]
  -- `t y` elaborates to `((ofCompactlySupported _ V E).symm t).val y`, the section in `hPK'`.
  exact hPK' _ ht x hx

section Dual

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul ℝ G]

variable (P) in
/-- **The transpose of a pseudodifferential operator** on functionals on bundle tests: a continuous
linear functional `T` on the bundle tests of `F` is sent to `T ∘ P`, a functional on the bundle
tests of `E`, as a continuous linear map for the topologies of uniform convergence on compact sets
of tests. -/
def sectionPseudodifferentialDualCLM (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G) →L[ℝ]
      BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] G :=
  (sectionPseudodifferentialCLM P hP).precompCompactConvergenceCLM G

@[simp]
theorem sectionPseudodifferentialDualCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G)
    (Φ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialDualCLM (G := G) P hP T Φ = T (sectionPseudodifferentialCLM P hP Φ) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- For a local operator, such as a differential operator, the transpose is the transpose of
local operators, `TauCeti.BundleTest.localOperatorDualCLM`. -/
theorem sectionPseudodifferentialDualCLM_eq_localOperatorDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0) :
    sectionPseudodifferentialDualCLM (G := G) P hP =
      localOperatorDualCLM (P.restrictScalars ℝ) hloc := by
  ext T Φ
  rw [sectionPseudodifferentialDualCLM_apply,
    sectionPseudodifferentialCLM_eq_localOperatorCLM hP hloc]
  exact (localOperatorDualCLM_apply hloc T Φ).symm

/-- The transpose of the identity is the identity. -/
@[simp]
theorem sectionPseudodifferentialDualCLM_id
    (hP : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators) :
    sectionPseudodifferentialDualCLM (G := G) LinearMap.id hP =
      ContinuousLinearMap.id ℝ (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] G) := by
  ext
  simp

/-- The transpose of a sum is the sum of the transposes, at any orders. -/
theorem sectionPseudodifferentialDualCLM_add {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P + P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialDualCLM (G := G) (P + P') hPP' =
      sectionPseudodifferentialDualCLM P hP + sectionPseudodifferentialDualCLM P' hP' := by
  ext
  simp [sectionPseudodifferentialCLM_add hP hP' hPP']

/-- The transpose of a composite is the composite of the transposes, in the reverse order. -/
theorem sectionPseudodifferentialDualCLM_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {H : M → Type*} [TopologicalSpace (TotalSpace U H)] [∀ x, AddCommGroup (H x)]
    [∀ x, Module ℝ (H x)] [∀ x, Module ℂ (H x)] [∀ x, IsScalarTower ℝ ℂ (H x)]
    [∀ x, TopologicalSpace (H x)] [FiberBundle U H] [VectorBundle ℝ U H] [VectorBundle ℂ U H]
    [ContMDiffVectorBundle ∞ U H 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ U] {m' : ℝ}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, H⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRP : R ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m) :=
      comp_mem_sectionClassicalPseudodifferentialOperators (P := P) (R := R) hR hP) :
    sectionPseudodifferentialDualCLM (G := G) (R ∘ₗ P) hRP =
      (sectionPseudodifferentialDualCLM (G := G) P hP).comp
        (sectionPseudodifferentialDualCLM (G := G) R hR) := by
  ext T Φ
  simp [sectionPseudodifferentialCLM_comp hR hP hRP]

/-- **Transposing a right parametrix.** If `Q : Γ(F) → Γ(E)` is a classical pseudodifferential
operator, then every functional `T` on the bundle tests of `F` is
`T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`. This is how a right parametrix `Q` of `P`, with `P ∘ Q - 1`
of low order, recovers the regularity of `T` from that of its transpose `T ∘ P`. -/
theorem eq_sectionPseudodifferentialDualCLM_comp_sub {m' m'' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hR : P ∘ₗ Q - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators m'')
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G) :
    T = sectionPseudodifferentialDualCLM Q hQ (sectionPseudodifferentialDualCLM P hP T) -
      sectionPseudodifferentialDualCLM _ hR T := by
  ext Φ
  simp only [_root_.sub_apply, sectionPseudodifferentialDualCLM_apply]
  rw [← map_sub, ← ContinuousLinearMap.comp_apply, ← sectionPseudodifferentialCLM_comp hP hQ]
  congr 1
  exact BundleTest.ext fun p ↦ by simp [sectionPseudodifferentialCLM_apply]

/-- **Recovering a functional from its transpose.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` be classical pseudodifferential operators with `Q ∘ P ∘ Q = Q`. A functional `T`
on the bundle tests of `F` which vanishes on the kernel of `Q` is recovered from `T ∘ P` as
`T = (T ∘ P) ∘ Q`, since `1 - P ∘ Q` takes values in the kernel of `Q`. -/
theorem sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq
    [CompactSpace M] {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (hQPQ : Q ∘ₗ P ∘ₗ Q = Q)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G}
    (hT : ∀ v, Q v = 0 → T (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0) :
    sectionPseudodifferentialDualCLM Q hQ (sectionPseudodifferentialDualCLM P hP T) = T := by
  ext Φ
  obtain ⟨v, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F).surjective Φ
  have hv : Q (P (Q v) - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hQPQ v
  have h := hT _ hv
  rw [map_sub, map_sub, sub_eq_zero] at h
  rwa [sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
    sectionPseudodifferentialCLM_ofCompactSpace, sectionPseudodifferentialCLM_ofCompactSpace]

/-- Transposition commutes with composing the values of a functional with a continuous linear map,
for instance with complex conjugation. -/
theorem sectionPseudodifferentialDualCLM_postcomp {G' : Type*} [AddCommGroup G'] [Module ℝ G']
    [TopologicalSpace G'] [IsTopologicalAddGroup G'] [ContinuousConstSMul ℝ G']
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (L : G →L[ℝ] G')
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] G) :
    sectionPseudodifferentialDualCLM P hP (L.postcompCompactConvergenceCLM _ T) =
      L.postcompCompactConvergenceCLM _ (sectionPseudodifferentialDualCLM P hP T) := by
  ext s
  simp only [sectionPseudodifferentialDualCLM_apply,
    ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]

end Dual

end BundleTest

end TauCeti
