/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality

/-!
# The chart Sobolev space of a bundle is its distributional Sobolev space

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with
finite-dimensional model fibre `V`. Two Sobolev scales of sections of `E` are in use:

* the **chart Sobolev space** `H^s(M; E)` of a chart partition `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)`
  (`TauCeti.sectionChartSobolevSpace`), the closure of the chart readings
  `ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` of the smooth sections `u` in `⨁ᵢₖ H^s(ℝⁿ)`, on which
  pseudodifferential operators between bundles act through their a priori estimates
  (`TauCeti.sectionChartSobolevExtension`);
* the **distributional Sobolev space** `H^s(A)` of a square chart partition `A` of the dual-density
  bundle `Hom(E, |Λ|)` (`TauCeti.SquareChartPartition.sobolevSpace`), the distributional sections
  of `E` whose localizations `χᵢ Tᵢⱼ` in the charts of `A` lie in `H^s(ℝⁿ)`, on which
  pseudodifferential operators act by transposition.

This file identifies the two, for every real order `s`, negative orders included: there is a
continuous real-linear equivalence `H^s(M; E) ≃ H^s(A)`
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv`) sending a smooth section to its
distributional section
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`). It is
compatible with the identification `H^s(A) ≃ H^s(B)` of the spaces of two square chart partitions
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr`). So, up to
this isomorphism, `H^s(M; E)` is the space of distributional sections of `E` that are `H^s` with
respect to `A`, and the two norms are equivalent on smooth sections.

## The argument

Both spaces contain the smooth sections as a dense subspace (`LinearMap.denseRange_toRangeClosure`,
`TauCeti.SquareChartPartition.denseRange_ofContMDiffSection`), so it suffices to give continuous
linear maps in both directions that are mutually inverse on smooth sections. They are built for one
square chart partition `P` whose charts are restrictions of the preferred charts at points `αᵢ` and
whose frames are the preferred frames of `Hom(E, |Λ|)` there
(`TauCeti.FiniteBundleAtlas.dualDensitySquareChartPartition`), and transported to every square chart
partition by `TauCeti.SquareChartPartition.sobolevSpaceCongr`. In such a chart and frame the
component of the distributional section of a smooth section `u` along a covector `bⱼ` of the model
fibre `V →L[ℝ] ℝ` is the function `y ↦ bⱼ(t_{αᵢ} u(y))`
(`ContMDiffSection.ChartTestData.chartComponent_ofSection`), for
the Haar measure of the fixed basis of `ℝⁿ`. So, up to the ratio of that measure to the volume, the
localization of `u` in the slot `(i, j)` is `y ↦ χᵢ(y) Re ℓⱼ(t_{αᵢ} u(y))`
(`TauCeti.FiniteBundleAtlas.localization_ofSection`), where `ℓⱼ` is the complex-linear functional
on `V` with real part `bⱼ` (`StrongDual.extendRCLike`).

* **From `H^s(M; E)` to `H^s(P)`.** Reading an element of `H^s(M; E)` in a chart and a frame through
  a cutoff `θ` and the functional `ℓⱼ` is a bounded map `H^s(M; E) → H^s(ℝⁿ)`
  (`TauCeti.sectionChartSobolevReading`). Its real part (`BesselPotentialSpace.ofRealReCLM`),
  multiplied by the cutoff `χᵢ`, gives the localizations. The image lies in the closed subspace
  `H^s(P)` because the image of every smooth section does.
* **From `H^s(P)` to `H^s(M; E)`.** The slot `(i, j)` is pulled back from the chart along the smooth
  section `χᵢ t_{αᵢ}⁻¹ wⱼ` (`TauCeti.sectionChartSobolevPullback`), where `(wⱼ)` is the basis of
  `V` dual to the covectors `(bⱼ)` (`Module.Basis.dualBasis`). On the localizations of a smooth
  section `u` the sum of these pullbacks is `∑ᵢ χᵢ² u = u`.

## Main definitions

* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv`: the equivalence
  `H^s(M; E) ≃ H^s(A)`.

## Main results

* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`,
  `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_symm_ofContMDiffSection`: the
  equivalence and its inverse on smooth sections.
* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr`,
  `TauCeti.SquareChartPartition.sobolevSpaceCongr_sectionChartSobolevSpaceEquiv_apply`,
  `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_symm_sobolevSpaceCongr_apply`:
  compatibility with the change of square chart partition.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts and
  a partition of unity).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on manifolds,
  defined through localization in charts, and their independence of the localization).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- The ratio of the Haar measure of the fixed basis of the model space to its volume. -/
local notation "haarFactor" =>
  (Measure.addHaarScalarFactor (Module.Basis.addHaar (Module.finBasis ℝ (CoordinateSpace n)))
    volume : ℝ)

/-! ### The basis of `V` dual to the fixed basis of `V →L[ℝ] ℝ` -/

variable (V) in
/-- The basis of `V` dual to the fixed basis of `V →L[ℝ] ℝ`. -/
private def dualFrame : Module.Basis (Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) ℝ V :=
  ((Module.finBasis ℝ (V →L[ℝ] ℝ)).map
    LinearMap.toContinuousLinearMap.symm).dualBasis.map (Module.evalEquiv ℝ V).symm

/-- The coordinates of `v` in `dualFrame V` are the values at `v` of the fixed basis of
`V →L[ℝ] ℝ`. -/
private theorem dualFrame_repr (v : V) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) :
    (dualFrame V).repr v j = Module.finBasis ℝ (V →L[ℝ] ℝ) j v := by
  simp [dualFrame]

private theorem sum_smul_dualFrame (v : V) :
    ∑ j, Module.finBasis ℝ (V →L[ℝ] ℝ) j v • dualFrame V j = v := by
  simp_rw [← dualFrame_repr]
  exact (dualFrame V).sum_repr v

/-! ### A square chart partition in preferred charts -/

variable (n M V E) in
/-- A finite bundle atlas of `E` and a smooth partition of unity subordinate to its chart domains,
giving the square chart partition `B.dualDensitySquareChartPartition pou hpou` of the dual-density
bundle of `E` in the preferred charts and frames at the centres of `B`, with the auxiliary cutoffs
through which `H^s(M; E)` is compared with it. -/
private structure PreferredPartition where
  B : FiniteBundleAtlas (CoordinateSpace n) M V E
  pou : SmoothPartitionOfUnity (Fin B.n) 𝓘(ℝ, CoordinateSpace n) M univ
  hpou : pou.IsSubordinate B.dom
  θ : ∀ i, 𝓓(⟨((B.dualDensitySquareChartPartition pou hpou).chartData i).chart.target,
    ((B.dualDensitySquareChartPartition pou hpou).chartData i).chart.open_target⟩, ℝ)
  θ_eq_one : ∀ i, ∀ y ∈ ((B.dualDensitySquareChartPartition pou hpou).chartSupport i :
    Set (CoordinateSpace n)), θ i y = 1
  ρ₀ : Fin B.n → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
  tsupport_ρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (trivializationAt V E (B.center i)).baseSet
  ρ₀_eq_one : ∀ i, ∀ x ∈ tsupport ((B.dualDensitySquareChartPartition pou hpou).cutoff i),
    ρ₀ i x = 1

namespace PreferredPartition

/-- The number of charts of `P`. -/
private abbrev m (P : PreferredPartition n M V E) : ℕ :=
  P.B.n

/-- The square chart partition of the dual-density bundle of `E` given by `P`. -/
private abbrev A (P : PreferredPartition n M V E) :
    SquareChartPartition (Fin P.m) 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) :=
  P.B.dualDensitySquareChartPartition P.pou P.hpou

/-- The centre of the `i`-th chart of `P`. -/
private abbrev center (P : PreferredPartition n M V E) (i : Fin P.m) : M :=
  P.B.center i

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem chart_mem (P : PreferredPartition n M V E) (i : Fin P.m) :
    (P.A.chartData i).chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := by
  rw [FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart]
  exact baseSetChart_mem_maximalAtlas _ _

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem chart_symm_eq (P : PreferredPartition n M V E) (i : Fin P.m) {y : CoordinateSpace n}
    (hy : y ∈ (P.A.chartData i).chart.target) :
    (P.A.chartData i).chart.symm y = (extChartAt 𝓘(ℝ, CoordinateSpace n) (P.center i)).symm y := by
  rw [FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart] at hy ⊢
  rw [P.B.dualDensityCenterChart_symm_apply i hy]
  simp

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem source_subset (P : PreferredPartition n M V E) (i : Fin P.m) :
    (P.A.chartData i).chart.source ⊆ (trivializationAt V E (P.center i)).baseSet := by
  rw [FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart]
  exact P.B.dualDensityCenterChart_source_subset_baseSet i

end PreferredPartition

omit [FiniteDimensional ℂ V] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem nonempty_preferredPartition : Nonempty (PreferredPartition n M V E) := by
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := CoordinateSpace n) (M := M) (F := V) (V := E)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    isClosed_univ B.dom B.isOpen_dom fun y _ ↦ B.iUnion_dom.symm ▸ mem_univ y
  set A := B.dualDensitySquareChartPartition ρ hρ
  have hsrcE (i : Fin B.n) :
      (A.chartData i).chart.source ⊆ (trivializationAt V E (B.center i)).baseSet := by
    rw [FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart]
    exact B.dualDensityCenterChart_source_subset_baseSet i
  -- The cutoffs `θᵢ` and `ρ₀ᵢ`.
  choose θ hθ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(A.chartData i).chart.target, (A.chartData i).chart.open_target⟩)
    (A.chartSupport i).isCompact (A.chartSupport_subset_target i)
  choose f ρ₀ hf hρ₀ hρ₀O using fun i ↦ IsCompact.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) (A.isCompact_tsupport_cutoff i)
    (trivializationAt V E (B.center i)).open_baseSet
    ((A.tsupport_cutoff_subset i).trans (hsrcE i))
  exact ⟨{
    B := B
    pou := ρ
    hpou := hρ
    θ := θ
    θ_eq_one := fun i y hy ↦ (hθ i).self_of_nhdsSet y hy
    ρ₀ := ρ₀
    tsupport_ρ₀ := hρ₀O
    ρ₀_eq_one := fun i x hx ↦ hρ₀ i x (subset_tsupport _ (Function.mem_support.2 (by
      rw [(hf i).self_of_nhdsSet x hx]
      exact one_ne_zero))) }⟩

/-! ### The localizations of a smooth section in the preferred partition -/

/-- The complex-linear functional on `V` whose real part is the `j`-th basis vector of
`V →L[ℝ] ℝ`. -/
private def coordFunctional (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) : V →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (Module.finBasis ℝ (V →L[ℝ] ℝ) j)

namespace PreferredPartition

/-- The `i`-th cutoff read in the `i`-th chart, as a Schwartz function. -/
private def chartCutoffSchwartz (P : PreferredPartition n M V E)
    (i : Fin P.m) : 𝓢(CoordinateSpace n, ℂ) :=
  (P.A.chartCutoff i).hasCompactSupport.toSchwartzMap (P.A.chartCutoff i).contDiff

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem chartCutoffSchwartz_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (y : CoordinateSpace n) :
    P.chartCutoffSchwartz i y = P.A.chartCutoff i y :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem tsupport_cutoff_subset_baseSet (P : PreferredPartition n M V E) (i : Fin P.m) :
    tsupport (P.A.cutoff i) ⊆ (trivializationAt V E (P.center i)).baseSet :=
  (P.A.tsupport_cutoff_subset i).trans (P.source_subset i)

/-- The Schwartz function `y ↦ χᵢ(cᵢ⁻¹ y) bⱼ(tᵢ u(cᵢ⁻¹ y))`, the localization of the distributional
section of a smooth section `u` in the slot `(i, j)` up to the Haar factor, written through the real
part of a chart reading of a frame coefficient of `u`. -/
private def localSchwartz (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : 𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (P.chartCutoffSchwartz i : CoordinateSpace n → ℂ)
    (SchwartzMap.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM)
      ((P.A.chartData i).chart.cutoffPushforwardSchwartz (P.chart_mem i) (P.θ i)
        ((trivializationAt V E (P.center i)).cutoffFrameCoeff (P.ρ₀ i) (P.tsupport_ρ₀ i)
          (coordFunctional j) u)))

omit [FiniteDimensional ℂ V] [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Where the `i`-th cutoff read in the chart does not vanish, the point lies in the chart support,
and its preimage in the support of the cutoff. -/
private theorem mem_of_chartCutoff_ne_zero (P : PreferredPartition n M V E)
    {i : Fin P.m} {y : CoordinateSpace n}
    (hy : P.A.chartCutoff i y ≠ 0) :
    y ∈ (P.A.chartData i).chart.target ∧
      (P.A.chartData i).chart.symm y ∈ tsupport (P.A.cutoff i) := by
  by_cases hyt : y ∈ (P.A.chartData i).chart.target
  · refine ⟨hyt, subset_tsupport _ fun h ↦ hy ?_⟩
    rw [SquareChartPartition.chartCutoff_apply_of_mem _ hyt, h, Complex.ofReal_zero]
  · exact absurd (SquareChartPartition.chartCutoff_apply_of_notMem _ hyt) hy

omit [T2Space M] [CompactSpace M] in
private theorem localSchwartz_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    P.localSchwartz i j u y = P.A.chartCutoff i y *
      (Module.finBasis ℝ (V →L[ℝ] ℝ) j
        (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u (P.center i) y) : ℂ) := by
  rw [localSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (P.chartCutoffSchwartz i).hasTemperateGrowth,
    chartCutoffSchwartz_apply, smul_eq_mul]
  by_cases hy : P.A.chartCutoff i y = 0
  · rw [hy, zero_mul, zero_mul]
  obtain ⟨hyt, hys⟩ := P.mem_of_chartCutoff_ne_zero hy
  have hθ : P.θ i y = 1 := P.θ_eq_one i y <| by
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨_, hys, (P.A.chartData i).chart.right_inv hyt⟩
  have hb := P.source_subset i ((P.A.chartData i).chart.map_target hyt)
  congr 1
  simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
    OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, hθ, one_smul,
    Bundle.Trivialization.cutoffFrameCoeff_apply, P.ρ₀_eq_one i _ hys,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) _ hb, Complex.reCLM_apply,
    Complex.ofRealCLM_apply, coordFunctional, FirstJetBundle.localRep_apply]
  rw [← RCLike.re_to_complex, StrongDual.re_extendRCLike_apply, P.chart_symm_eq i hyt]

/-- **The localization of a smooth section in a preferred chart.** In the slot `(i, j)`, the
distributional section of a smooth section `u` localizes to the Haar factor times
`P.localSchwartz i j u`. -/
private theorem localization_ofSection (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.A.localization i j (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u) =
      (haarFactor : ℂ) • (P.localSchwartz i j u : 𝓢'(CoordinateSpace n, ℂ)) := by
  have hu : (u : (x : M) → E x) = BundleTest.ofCompactSpace _ V E u :=
    funext fun x ↦ (BundleTest.ofCompactSpace_apply u x).symm
  have h : P.B.ofSectionLocalization P.pou P.hpou i j (BundleTest.ofCompactSpace _ V E u) =
      (haarFactor : ℂ) • P.localSchwartz i j u := by
    ext y
    rw [smul_apply, localSchwartz_apply, smul_eq_mul]
    by_cases hy : y ∈ (P.B.dualDensityCenterChart i).target
    · rw [FiniteBundleAtlas.ofSectionLocalization_apply_of_mem _ _ _ i j _ hy, ← hu, mul_assoc]
    · rw [FiniteBundleAtlas.ofSectionLocalization_apply_of_notMem _ _ _ i j _ hy,
        SquareChartPartition.chartCutoff_apply_of_notMem _ (by simpa using hy), zero_mul,
        mul_zero]
  rw [hu, FiniteBundleAtlas.localization_ofSection, h, map_smul]

end PreferredPartition

section Comparison

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

namespace PreferredPartition

/-- The tuple of chart readings of `H^s(M; E)` that become the localizations in `P`: in the slot
`(i, j)`, the Haar factor times `χᵢ` times the real part of the reading of the frame coefficient
`ρ₀ᵢ (bⱼ ⊗ ℂ)(tᵢ ·)` through `θᵢ`. -/
private def toSobolev (P : PreferredPartition n M V E) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ]
      PiLp 2 fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦ H^{s}(CoordinateSpace n, ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k ↦ (haarFactor : ℂ) •
      (((BesselPotentialSpace.smulLeftCLM s (P.chartCutoffSchwartz k.1)).restrictScalars ℝ) ∘L
        BesselPotentialSpace.ofRealReCLM s 2 ∘L
          (sectionChartSobolevReading he ψ t ρ hρ b (P.chart_mem k.1) (P.θ k.1)
            (trivializationAt V E (P.center k.1)) (P.ρ₀ k.1) (P.tsupport_ρ₀ k.1)
            (coordFunctional k.2) s).restrictScalars ℝ)

variable {he ψ t ρ hρ b}

omit [CompactSpace M] in
private theorem toSobolev_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (k : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) :
    P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) k =
      (haarFactor : ℂ) •
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (P.localSchwartz k.1 k.2 u) := by
  simp only [toSobolev, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply]
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars',
    sectionChartSobolevReading_toSectionChartSobolevSpace he ψ t ρ hρ b (P.chart_mem k.1)
      (P.θ k.1) (trivializationAt V E (P.center k.1)) (P.ρ₀ k.1)
      (P.tsupport_ρ₀ k.1) (coordFunctional k.2) hψ hρψ,
    BesselPotentialSpace.ofRealReCLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM, localSchwartz]

private theorem toSobolev_mem_sobolevSpace_of_smooth (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) ∈
      P.A.sobolevSpace s := by
  refine (P.A.mem_sobolevSpace_iff_exists_localization s).2
    ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u, fun k ↦ ?_⟩
  rw [P.toSobolev_toSectionChartSobolevSpace hψ hρψ, BesselPotentialSpace.toDistr_smul,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, P.localization_ofSection]

private theorem toSobolev_mem_sobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    P.toSobolev he ψ t ρ hρ b s w ∈ P.A.sobolevSpace s :=
  (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).induction_on w
    ((P.A.isClosed_sobolevSpace s).preimage (P.toSobolev he ψ t ρ hρ b s).continuous)
    (P.toSobolev_mem_sobolevSpace_of_smooth hψ hρψ s)

variable (he ψ t ρ hρ b) in
/-- The comparison map `H^s(M; E) → H^s(P)`, extending `u ↦ ofSection u` on smooth sections
(`PreferredPartition.toSobolevSpace_toSectionChartSobolevSpace`). -/
private def toSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ] P.A.sobolevSpace s :=
  (P.toSobolev he ψ t ρ hρ b s).codRestrict _ (P.toSobolev_mem_sobolevSpace hψ hρψ s)

private theorem toSobolevSpace_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      P.A.ofContMDiffSection s u := by
  refine P.A.toDistribution_injective s ?_
  rw [SquareChartPartition.toDistribution_ofContMDiffSection,
    SquareChartPartition.toDistribution_apply,
    ← P.A.reconstruction_localization (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u)]
  congr 1
  funext k
  rw [toSobolevSpace, ContinuousLinearMap.coe_codRestrict_apply,
    P.toSobolev_toSectionChartSobolevSpace hψ hρψ, BesselPotentialSpace.toDistr_smul,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, P.localization_ofSection]

omit [T2Space M] [CompactSpace M] in
/-- At a point `x` of the support of the `i`-th cutoff, `P.localSchwartz i j u` read at the chart
image of `x` is `χᵢ(x) bⱼ(tᵢ u(x))`. -/
private theorem localSchwartz_chart_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M} (hx : x ∈ tsupport (P.A.cutoff i)) :
    P.localSchwartz i j u ((P.A.chartData i).chart x) = P.A.cutoff i x *
      (Module.finBasis ℝ (V →L[ℝ] ℝ) j (trivializationAt V E (P.center i) ⟨x, u x⟩).2 : ℂ) := by
  have hxc := P.A.tsupport_cutoff_subset i hx
  have hxt := (P.A.chartData i).chart.map_source hxc
  rw [localSchwartz_apply, SquareChartPartition.chartCutoff_apply_of_mem _ hxt,
    (P.A.chartData i).chart.left_inv hxc, FirstJetBundle.localRep_apply, ← P.chart_symm_eq i hxt,
    (P.A.chartData i).chart.left_inv hxc]

/-- The cut-off frame section `x ↦ χᵢ(x) tᵢ⁻¹ wⱼ` of `E` along which the slot `(i, j)` of `H^s(P)`
is pulled back into `H^s(M; E)`. -/
private def frameSection (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  (trivializationAt V E (P.center i)).cutoffFrameSection (P.A.cutoff i)
    (P.tsupport_cutoff_subset_baseSet i) (dualFrame V j)

variable (he ψ t ρ hρ b) in
/-- The inverse comparison map `H^s(P) → H^s(M; E)`: the sum over the slots `(i, j)` of the
pullbacks through `θᵢ` in the `i`-th chart along `frameSection i j`, divided by the Haar factor. -/
private def ofSobolev (P : PreferredPartition n M V E) (s : ℝ) :
    (PiLp 2 fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦
      H^{s}(CoordinateSpace n, ℂ)) →L[ℝ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ((haarFactor : ℂ))⁻¹ • ∑ k,
    ((sectionChartSobolevPullback he ψ t ρ hρ b (P.chart_mem k.1) (P.θ k.1)
      (P.frameSection k.1 k.2) s).restrictScalars ℝ) ∘L
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦
          H^{s}(CoordinateSpace n, ℂ)) k

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- A real scalar passes through the complex-linear inverse of a trivialization of `E`, the fibres
of `E` being real and complex vector spaces separately. -/
private theorem real_smul_symmL_apply {α x : M} (hx : x ∈ (trivializationAt V E α).baseSet)
    (r : ℝ) (v : V) :
    r • (trivializationAt V E α).symmL ℂ x v =
      (trivializationAt V E α).symmL ℂ x ((r : ℂ) • v) := by
  rw [Trivialization.symmL_apply (R := ℂ) _ hx, Trivialization.symmL_apply (R := ℂ) _ hx,
    ← Trivialization.symmL_apply (R := ℝ) _ hx, ← Trivialization.symmL_apply (R := ℝ) _ hx,
    ← map_smul, Complex.coe_smul]

omit [CompactSpace M] in
/-- In the slot `(i, j)`, the pullback of the localization of a smooth section `u` along the frame
section is `χᵢ² tᵢ⁻¹ (bⱼ(tᵢ u) wⱼ)`. -/
private theorem pullback_smul_frameSection_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    ((P.A.chartData i).chart.complexCutoffPullback (P.chart_mem i) (P.θ i)
        (ContMDiffMap.ofContDiff (P.localSchwartz i j u) ((P.localSchwartz i j u).smooth ⊤)) •
          P.frameSection i j) x =
      ((P.A.cutoff i x : ℂ) ^ 2) • (trivializationAt V E (P.center i)).symmL ℂ x
        ((Module.finBasis ℝ (V →L[ℝ] ℝ) j (trivializationAt V E (P.center i) ⟨x, u x⟩).2 : ℂ) •
          dualFrame V j) := by
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, frameSection,
    Bundle.Trivialization.cutoffFrameSection_apply]
  by_cases hx : P.A.cutoff i x = 0
  · rw [hx]
    simp
  have hxs : x ∈ tsupport (P.A.cutoff i) := subset_tsupport _ hx
  have hxc := P.A.tsupport_cutoff_subset i hxs
  have hxb := P.tsupport_cutoff_subset_baseSet i hxs
  have hcx : (P.A.chartData i).chart x ∈ (P.A.chartSupport i : Set (CoordinateSpace n)) := by
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨x, hxs, rfl⟩
  rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem _ _ _ hxc, P.θ_eq_one i _ hcx,
    one_smul, ContMDiffMap.coe_ofContDiff, P.localSchwartz_chart_apply i j u hxs,
    ← Trivialization.symmL_apply (R := ℂ) _ hxb, real_smul_symmL_apply hxb]
  simp only [map_smul, smul_smul]
  congr 1
  ring

omit [CompactSpace M] in
/-- **The pullbacks recover a smooth section from its localizations.** Summed over the slots, the
pullbacks of the localizations of a smooth section `u` along the frame sections give back `u`. -/
private theorem sum_pullback_smul_frameSection (P : PreferredPartition n M V E)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∑ k : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)),
        (P.A.chartData k.1).chart.complexCutoffPullback (P.chart_mem k.1) (P.θ k.1)
          (ContMDiffMap.ofContDiff (P.localSchwartz k.1 k.2 u)
            ((P.localSchwartz k.1 k.2 u).smooth ⊤)) • P.frameSection k.1 k.2 = u := by
  ext x
  rw [ContMDiffSection.coe_sum, Finset.sum_apply, Fintype.sum_prod_type]
  simp_rw [pullback_smul_frameSection_apply, ← Finset.smul_sum,
    ← map_sum, Complex.coe_smul, sum_smul_dualFrame]
  have hi (i : Fin P.m) : ((P.A.cutoff i x : ℂ) ^ 2) • (trivializationAt V E (P.center i)).symmL ℂ x
      (trivializationAt V E (P.center i) ⟨x, u x⟩).2 = ((P.A.cutoff i x ^ 2 : ℝ) : ℂ) • u x := by
    by_cases hx : P.A.cutoff i x = 0
    · rw [hx]
      simp
    rw [Trivialization.symmL_apply (R := ℂ) _
        (P.tsupport_cutoff_subset_baseSet i (subset_tsupport _ hx)),
      Trivialization.symm_apply_apply_mk _
        (P.tsupport_cutoff_subset_baseSet i (subset_tsupport _ hx)), Complex.ofReal_pow]
  simp_rw [hi, ← Finset.sum_smul, ← Complex.ofReal_sum, P.A.sum_sq_cutoff, Complex.ofReal_one,
    one_smul]

omit [T2Space M] [CompactSpace M] in
private theorem haarFactor_ne_zero : haarFactor ≠ 0 :=
  NNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

omit [CompactSpace M] in
private theorem ofSobolev_toSobolev_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.ofSobolev he ψ t ρ hρ b s
        (P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  simp only [ofSobolev, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, P.toSobolev_toSectionChartSobolevSpace hψ hρψ,
    ContinuousLinearMap.coe_restrictScalars', map_smul,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM]
  rw [← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 haarFactor_ne_zero), one_smul, ← map_sum,
    P.sum_pullback_smul_frameSection]

/-- The inverse comparison map undoes the comparison map on the chart readings of a smooth
section. -/
private theorem ofSobolev_toSobolevSpace_toSectionChartSobolevSpace
    (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.ofSobolev he ψ t ρ hρ b s
        (P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  rw [toSobolevSpace, ContinuousLinearMap.coe_codRestrict_apply,
    P.ofSobolev_toSobolev_toSectionChartSobolevSpace hψ hρψ]

private theorem ofSobolev_comp_toSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL) ∘L
        P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s = .id ℝ _ := by
  refine DFunLike.coe_injective <|
    (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).equalizer
      (map_continuous _) (map_continuous _) (funext fun u ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    P.ofSobolev_toSobolevSpace_toSectionChartSobolevSpace hψ hρψ, ContinuousLinearMap.id_apply]

private theorem toSobolevSpace_comp_ofSobolev (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s ∘L
        (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL) = .id ℝ _ := by
  refine DFunLike.coe_injective <|
    (P.A.denseRange_ofContMDiffSection s).equalizer (map_continuous _) (map_continuous _)
      (funext fun u ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply,
    ← P.toSobolevSpace_toSectionChartSobolevSpace (t := t) (hρ := hρ) (b := b) hψ hρψ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    P.ofSobolev_toSobolevSpace_toSectionChartSobolevSpace hψ hρψ, ContinuousLinearMap.id_apply]

variable (he ψ t ρ hρ b) in
/-- The comparison of `H^s(M; E)` with `H^s(P)`, as a continuous linear equivalence. -/
private def equiv (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℝ] P.A.sobolevSpace s :=
  .ofContinuousLinearMap (P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s)
    (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL)
    (P.toSobolevSpace_comp_ofSobolev hψ hρψ s) (P.ofSobolev_comp_toSobolevSpace hψ hρψ s)

private theorem equiv_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.equiv he ψ t ρ hρ b hψ hρψ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      P.A.ofContMDiffSection s u :=
  P.toSobolevSpace_toSectionChartSobolevSpace hψ hρψ s u

end PreferredPartition

namespace SquareChartPartition

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  (A : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **The chart Sobolev space of a bundle is its distributional Sobolev space.** On a compact
manifold, for a chart partition `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` defining the Sobolev space `H^s(M; E)` of
chart readings (`TauCeti.sectionChartSobolevSpace`) and a square chart partition `A` of the
dual-density bundle of `E`, the continuous linear equivalence `H^s(M; E) ≃ H^s(A)` with the space of
distributional sections of `E` that are `H^s` with respect to `A`, which sends a smooth section to
its distributional section
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`). -/
def sectionChartSobolevSpaceEquiv (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℝ] A.sobolevSpace s :=
  let P : PreferredPartition n M V E := nonempty_preferredPartition.some
  (P.equiv he ψ t ρ hρ b hψ hρψ s).trans (P.A.sobolevSpaceCongr A s)

variable {he ψ t ρ hρ b}

/-- The equivalence `H^s(M; E) ≃ H^s(A)` sends a smooth section to its distributional section. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) = A.ofContMDiffSection s u := by
  refine A.toDistribution_injective s ?_
  rw [sectionChartSobolevSpaceEquiv, ContinuousLinearEquiv.trans_apply,
    PreferredPartition.equiv_toSectionChartSobolevSpace, toDistribution_sobolevSpaceCongr_apply,
    toDistribution_ofContMDiffSection, toDistribution_ofContMDiffSection]

/-- The inverse of the equivalence `H^s(M; E) ≃ H^s(A)` sends the distributional section of a
smooth section to its chart readings. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_symm_ofContMDiffSection
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).symm (A.ofContMDiffSection s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace]

/-- The equivalences `H^s(M; E) ≃ H^s(A)` for two square chart partitions `A` and `B` are related by
the identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr`. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr
    (B : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).trans (A.sobolevSpaceCongr B s) =
      B.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s := by
  refine ContinuousLinearEquiv.ext <| funext fun w ↦
    (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ B.toDistribution_injective s ?_
  simp

/-- The identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr` sends
the image of `w ∈ H^s(M; E)` in `H^s(A)` to its image in `H^s(B)`. -/
@[simp]
theorem sobolevSpaceCongr_sectionChartSobolevSpaceEquiv_apply
    (B : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    A.sobolevSpaceCongr B s (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s w) =
      B.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s w := by
  rw [← ContinuousLinearEquiv.trans_apply,
    sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr]

/-- The inverses of the equivalences `H^s(M; E) ≃ H^s(A)` and `H^s(M; E) ≃ H^s(B)` agree through
the identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr`. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_symm_sobolevSpaceCongr_apply
    (B : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) (T : A.sobolevSpace s) :
    (B.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).symm (A.sobolevSpaceCongr B s T) =
      (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).symm T := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    ← A.sobolevSpaceCongr_sectionChartSobolevSpaceEquiv_apply B hψ hρψ s,
    ContinuousLinearEquiv.apply_symm_apply]

end SquareChartPartition

end Comparison

end TauCeti
