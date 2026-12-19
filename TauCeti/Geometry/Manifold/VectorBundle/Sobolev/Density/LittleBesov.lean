/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov

/-!
# The little Besov spaces of a square chart partition as closures of smooth functionals

Let `A` be a square chart partition of a smooth real vector bundle `V → M`
(`TauCeti.SquareChartPartition`): finitely many charts `cᵢ` with frames `tᵢ` over their sources and
cutoffs `χᵢ` with `∑ᵢ χᵢ² = 1`, so that `M` is compact. The little Besov space `b^s_{p,∞}` of `A`
(`TauCeti.SquareChartPartition.littleBesovSpace`) is the closed subspace of the Besov space
`B^s_{p,∞}` of `A` made of the tuples of localizations `χᵢ Tᵢⱼ` that lie in the Euclidean little
Besov space `b^s_{p,∞}(E, ℂ)`, the closure of the Schwartz functions in `B^s_{p,∞}(E, ℂ)`.

This file shows that it is the closure in `B^s_{p,∞}` of the smooth functionals: those
`s ↦ ∑ᵢⱼ Re ∫ fᵢⱼ sᵢⱼ` reconstructed from Schwartz functions `fᵢⱼ`, integrals of the chart readings
of `s` against smooth rapidly decreasing functions
(`TauCeti.SquareChartPartition.closure_range_besovReconstruction_toBesovSpaceCLM`). This holds for
every real `s` and every `1 ≤ p ≤ ∞`, including the little Hölder–Zygmund space `c^s` at `p = ∞`.
It is the counterpart for `q = ∞` of the density of these functionals in `B^s_{p,q}` for
`p, q < ∞` (`TauCeti.SquareChartPartition.denseRange_besovReconstruction_toBesovSpaceCLM`): in
`B^s_{p,∞}` they are not dense, and their closure is the little Besov space. Since the little
Besov space of `A` does not depend on the partition or on the Littlewood–Paley bump
(`TauCeti.SquareChartPartition.littleBesovSpaceCongr`,
`TauCeti.SquareChartPartition.littleBesovBumpEquiv`), neither does this closure.

The reconstruction `(uᵢⱼ) ↦ (s ↦ ∑ᵢⱼ Re uᵢⱼ (sᵢⱼ))` of a tuple of elements of `b^s_{p,∞}(E, ℂ)` is
`b^s_{p,∞}` with respect to `A` (`TauCeti.SquareChartPartition.memLittleBesov_reconstruction`).
So the bounded projection `TauCeti.SquareChartPartition.besovReconstruction` of
`∏ᵢⱼ B^s_{p,∞}(E, ℂ)` onto the Besov space of `A` restricts to a bounded projection of
`∏ᵢⱼ b^s_{p,∞}(E, ℂ)` onto the little Besov space of `A`
(`TauCeti.SquareChartPartition.littleBesovReconstruction`): the little Besov space of `A` is a
retract of a finite product of Euclidean little Besov spaces. The closure statement follows, since
the Schwartz functions are dense in `b^s_{p,∞}(E, ℂ)` (`SchwartzMap.denseRange_toLittleBesovCLM`).

## The argument

As for `TauCeti.SquareChartPartition.memBesov_reconstruction`, the functional `s ↦ Re w (sᵢⱼ)`
reconstructed from `w ∈ b^s_{p,∞}(E, ℂ)` in the slot `(i, j)` is `b^s_{p,∞}` near every point `x`
of `M`, which makes it `b^s_{p,∞}` with respect to `A`
(`TauCeti.SquareChartPartition.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt`). Near a point
of the support of `χᵢ` its components in the `i`-th chart and frame are real parts of the
`b^s_{p,∞}` distributions `bⱼ*(v) χᵢ w`
(`TauCeti.SquareChartPartition.chartComponent_reconstruction_single`,
`Distribution.IsLocallyMemLittleBesovAt.re`); away from it, it vanishes near `x`
(`TauCeti.SquareChartPartition.isLocallyAt_reconstruction_single_of_notMem`,
`Distribution.IsInvariantLocalRegularity.of_notMem_dsupport`).

## Main declarations

* `TauCeti.SquareChartPartition.memLittleBesov_reconstruction`: the reconstruction of a tuple of
  `b^s_{p,∞}` tempered distributions is `b^s_{p,∞}` with respect to `A`, and
  `TauCeti.SquareChartPartition.memLittleBesov_reconstruction_schwartzMap`: in particular so is the
  reconstruction of a tuple of Schwartz functions, for every `s` and `p`.
* `TauCeti.SquareChartPartition.littleBesovReconstruction`: the reconstruction as a bounded
  operator from `∏ᵢⱼ b^s_{p,∞}(E, ℂ)` onto the little Besov space of `A`, and
  `TauCeti.SquareChartPartition.littleBesovReconstruction_coe`: it fixes the elements of the little
  Besov space.
* `TauCeti.SquareChartPartition.denseRange_littleBesovReconstruction_toLittleBesovCLM`: the
  reconstructions of Schwartz tuples are dense in the little Besov space of `A`.
* `TauCeti.SquareChartPartition.closure_range_besovReconstruction_toBesovSpaceCLM`: their closure
  in the Besov space `B^s_{p,∞}` of `A` is the little Besov space of `A`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.3.2 (the closure of the Schwartz
  functions in `B^s_{p,∞}`) and §3.2.2 (Besov spaces on manifolds, defined chart by chart).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on manifolds
  as retracts of finite products of Euclidean spaces, through localization and reconstruction).
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976,
  Theorem 3.4.2 (b), (c) (density in `B^s_{p,q}` for `q < ∞`, and its failure for `q = ∞`).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Complex ContMDiffSection Distribution
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM ENNReal

namespace TauCeti

namespace SquareChartPartition

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V) (φ : ContDiffBump (0 : E))

/-! ### Reconstructing little Besov tuples -/

section Reconstruction

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Near a point of the support of `χᵢ`, the functional `s ↦ Re w (sᵢⱼ)` reconstructed from
`w ∈ b^s_{p,∞}(E, ℂ)` is `b^s_{p,∞}`: in the `i`-th chart its components are real parts of the
`b^s_{p,∞}` tempered distributions `bⱼ*(v) χᵢ w`. -/
private theorem isLocallyMemLittleBesovAt_reconstruction_single_of_mem [DecidableEq ι] (i : ι)
    (j : Fin (Module.finrank ℝ F)) {w : 𝓢'(E, ℂ)} (hw : w.MemLittleBesov φ s p) {x : M}
    (hx : x ∈ tsupport (A.cutoff i)) :
    BundleTest.IsLocallyMemLittleBesovAt φ s p (A.reconstruction (Pi.single (i, j) w)) x := by
  have hxs := A.tsupport_cutoff_subset i hx
  refine (BundleTest.isLocallyMemLittleBesovAt_iff _ (A.chartData i).contMDiffOn_chart
    (A.contMDiffOn_chart_symm i) (A.chartData i).source_subset hxs).2 fun v ↦ ?_
  rw [chartComponent_reconstruction_single]
  exact (((hw.smulLeftCLM_testFunction (A.chartCutoff i)).smul _)
    |>.isLocallyMemLittleBesovAt_toDistribution ((A.chartData i).chart.map_source hxs)).re

/-- The functional `s ↦ Re w (sᵢⱼ)` reconstructed from `w ∈ b^s_{p,∞}(E, ℂ)` in the slot `(i, j)`
is `b^s_{p,∞}` near every point of `M`. -/
private theorem isLocallyMemLittleBesovAt_reconstruction_single [DecidableEq ι]
    (k : ι × Fin (Module.finrank ℝ F)) {w : 𝓢'(E, ℂ)} (hw : w.MemLittleBesov φ s p) (x : M) :
    BundleTest.IsLocallyMemLittleBesovAt φ s p (A.reconstruction (Pi.single k w)) x := by
  by_cases hx : x ∈ tsupport (A.cutoff k.1)
  · exact A.isLocallyMemLittleBesovAt_reconstruction_single_of_mem φ k.1 k.2 hw hx
  · exact BundleTest.isLocallyMemLittleBesovAt_def.2 <|
      A.isLocallyAt_reconstruction_single_of_notMem
        (fun hy hyT ↦
          (isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s).of_notMem_dsupport hy hyT)
        k.1 k.2 w hx

/-- **Reconstructions of `b^s_{p,∞}` tuples are `b^s_{p,∞}`.** For tempered distributions `vᵢⱼ`
in the little Besov space `b^s_{p,∞}(E, ℂ)`, one for each chart and each basis vector of the model
fibre, the reconstructed functional `s ↦ ∑ᵢⱼ Re vᵢⱼ (sᵢⱼ)` is `b^s_{p,∞}` with respect to `A`,
although its localizations need not be the `vᵢⱼ`. -/
theorem memLittleBesov_reconstruction {v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)}
    (hv : ∀ k, (v k).MemLittleBesov φ s p) : A.MemLittleBesov φ s p (A.reconstruction v) := by
  classical
  rw [← Finset.univ_sum_single v, map_sum]
  exact (A.mem_memLittleBesovSubmodule φ s p).1 <| Submodule.sum_mem _ fun k _ ↦
    (A.mem_memLittleBesovSubmodule φ s p).2 <|
      (A.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).2
        (A.isLocallyMemLittleBesovAt_reconstruction_single φ k (hv k))

variable (s p) in
/-- **Reconstructions of Schwartz tuples are little Besov.** The functional
`s ↦ ∑ᵢⱼ Re ∫ fᵢⱼ sᵢⱼ` reconstructed from Schwartz functions `fᵢⱼ` is `b^s_{p,∞}` with respect to
`A` for every `s` and every `1 ≤ p ≤ ∞`. -/
theorem memLittleBesov_reconstruction_schwartzMap (f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ)) :
    A.MemLittleBesov φ s p (A.reconstruction fun k ↦ (f k : 𝓢'(E, ℂ))) :=
  A.memLittleBesov_reconstruction φ fun k ↦ (f k).memLittleBesov φ s p

end Reconstruction

/-! ### The reconstruction as a bounded projection onto the little Besov space -/

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The reconstruction of a tuple of elements of `b^s_{p,∞}(E, ℂ)` lies in the little Besov space
of `A`. -/
private theorem besovReconstruction_mem_littleBesovSpace
    (u : ι × Fin (Module.finrank ℝ F) → BesovSpace.littleBesov ℂ φ s p) :
    A.besovReconstruction φ s p ∞ (fun k ↦ (u k : BesovSpace ℂ φ s p ∞)) ∈
      A.littleBesovSpace φ s p := by
  rw [mem_littleBesovSpace_iff_memLittleBesov, besovToDistribution_besovReconstruction]
  exact A.memLittleBesov_reconstruction φ fun k ↦
    BesovSpace.memLittleBesov_toDistr_iff.2 (u k).property

/-- The **reconstruction** of a tuple `u` in the product `∏ᵢⱼ b^s_{p,∞}(E, ℂ)`, as a bounded
operator into the little Besov space `b^s_{p,∞}` of `A`: the restriction of
`TauCeti.SquareChartPartition.besovReconstruction`, representing the functional
`s ↦ ∑ᵢⱼ Re uᵢⱼ (sᵢⱼ)`. It fixes the elements of the little Besov space
(`TauCeti.SquareChartPartition.littleBesovReconstruction_coe`), so it is a bounded projection of
the product onto the little Besov space of `A`. -/
def littleBesovReconstruction :
    (ι × Fin (Module.finrank ℝ F) → BesovSpace.littleBesov ℂ φ s p) →L[ℝ]
      A.littleBesovSpace φ s p :=
  ((A.besovReconstruction φ s p ∞).comp (ContinuousLinearMap.pi fun k ↦
      ((BesovSpace.littleBesov ℂ φ s p).subtypeL.restrictScalars ℝ).comp
        (ContinuousLinearMap.proj k))).codRestrict
    (A.littleBesovSpace φ s p) (A.besovReconstruction_mem_littleBesovSpace φ s p)

/-- The little Besov reconstruction is the Besov reconstruction of the underlying tuple. -/
@[simp]
theorem coe_littleBesovReconstruction_apply
    (u : ι × Fin (Module.finrank ℝ F) → BesovSpace.littleBesov ℂ φ s p) :
    (A.littleBesovReconstruction φ s p u : A.besovSpace φ s p ∞) =
      A.besovReconstruction φ s p ∞ (fun k ↦ (u k : BesovSpace ℂ φ s p ∞)) :=
  (rfl)

/-- The little Besov reconstruction fixes the elements of the little Besov space: an element of
`b^s_{p,∞}` is the tuple of localizations of the functional it represents. -/
@[simp]
theorem littleBesovReconstruction_coe (u : A.littleBesovSpace φ s p) :
    A.littleBesovReconstruction φ s p
        (fun k ↦ ⟨(u : A.besovSpace φ s p ∞).val k, (A.mem_littleBesovSpace φ).1 u.property k⟩) =
      u :=
  Subtype.ext <| by
    rw [coe_littleBesovReconstruction_apply]
    exact A.besovReconstruction_coe φ s p ∞ u

/-- The reconstruction maps the product `∏ᵢⱼ b^s_{p,∞}(E, ℂ)` onto the little Besov space of
`A`. -/
theorem littleBesovReconstruction_surjective :
    Function.Surjective (A.littleBesovReconstruction φ s p) :=
  fun u ↦ ⟨_, A.littleBesovReconstruction_coe φ s p u⟩

/-- The little Besov reconstruction of a tuple of Schwartz functions is the element of the little
Besov space of `A` given by the reconstructed functional. -/
theorem littleBesovReconstruction_toLittleBesovCLM (f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ)) :
    A.littleBesovReconstruction φ s p (fun k ↦ SchwartzMap.toLittleBesovCLM ℂ φ s p (f k)) =
      A.ofMemLittleBesov φ (A.memLittleBesov_reconstruction_schwartzMap φ s p f) :=
  Subtype.ext <| by
    rw [coe_littleBesovReconstruction_apply, coe_ofMemLittleBesov,
      ← A.besovReconstruction_toBesovSpaceCLM φ s p ∞ f]
    simp

/-! ### The closure of the smooth functionals -/

/-- **Density of reconstructions of Schwartz tuples in the little Besov space.** For every
`1 ≤ p ≤ ∞`, the functionals reconstructed from tuples of Schwartz functions are dense in the
little Besov space `b^s_{p,∞}` of `A`. -/
theorem denseRange_littleBesovReconstruction_toLittleBesovCLM :
    DenseRange fun f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ) ↦
      A.littleBesovReconstruction φ s p (fun k ↦ SchwartzMap.toLittleBesovCLM ℂ φ s p (f k)) :=
  (A.littleBesovReconstruction_surjective φ s p).denseRange.comp
    (DenseRange.piMap fun _ ↦ SchwartzMap.denseRange_toLittleBesovCLM φ s p)
    (A.littleBesovReconstruction φ s p).continuous

/-- **The little Besov space is the closure of the smooth functionals.** For every real `s` and
every `1 ≤ p ≤ ∞`, the closure in the Besov space `B^s_{p,∞}` of `A` of the functionals
`s ↦ ∑ᵢⱼ Re ∫ fᵢⱼ sᵢⱼ` reconstructed from tuples of Schwartz functions `fᵢⱼ` is the little Besov
space `b^s_{p,∞}` of `A`. -/
theorem closure_range_besovReconstruction_toBesovSpaceCLM :
    closure (range fun f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ) ↦
      A.besovReconstruction φ s p ∞ (fun k ↦ SchwartzMap.toBesovSpaceCLM ℂ φ s p ∞ (f k))) =
      A.littleBesovSpace φ s p := by
  refine subset_antisymm ((A.isClosed_littleBesovSpace φ s p).closure_subset_iff.2 ?_) fun u hu ↦ ?_
  · rintro _ ⟨f, rfl⟩
    dsimp only
    rw [A.besovReconstruction_toBesovSpaceCLM φ s p ∞ f,
      ← A.coe_ofMemLittleBesov φ (A.memLittleBesov_reconstruction_schwartzMap φ s p f)]
    exact Subtype.property _
  · refine map_mem_closure continuous_subtypeVal
      (A.denseRange_littleBesovReconstruction_toLittleBesovCLM φ s p ⟨u, hu⟩)
      (forall_mem_range.2 fun f ↦ ⟨f, ?_⟩)
    rw [littleBesovReconstruction_toLittleBesovCLM, coe_ofMemLittleBesov]
    exact A.besovReconstruction_toBesovSpaceCLM φ s p ∞ f

end SquareChartPartition

end TauCeti
