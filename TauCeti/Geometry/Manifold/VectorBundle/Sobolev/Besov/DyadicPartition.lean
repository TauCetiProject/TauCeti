/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov.Smooth

/-!
# Besov spaces of a vector bundle from an arbitrary smooth dyadic partition

Let `A` be a square chart partition of a smooth real vector bundle `V → M`
(`TauCeti.SquareChartPartition`). The Besov space `B^s_{p,q}` of `A`
(`TauCeti.SquareChartPartition.besovSpace`) is normed by the Euclidean `B^s_{p,q}` norms of the
finitely many localizations `χᵢ Tᵢⱼ` of a functional `T` on the bundle tests of `V`, and these are
defined through the Littlewood–Paley partition of a bump function. This file shows that the space,
its topology and its little subspace can be computed with every smooth inhomogeneous dyadic
partition `ψ₀, ψ₁, …` (`TauCeti.IsDyadicPartition`), for every real `s` and `1 ≤ p, q ≤ ∞`.

* `T` is `B^s_{p,q}` with respect to `A` exactly when, for each localization, the blocks
  `ψₖ(D) (χᵢ Tᵢⱼ)` are `Lᵖ` functions with `(2^{ks} ‖ψₖ(D) (χᵢ Tᵢⱼ)‖_p)ₖ ∈ ℓ^q`.
* The largest `ℓ^q(Lᵖ)` norm of these sequences is a norm on the Besov space of `A` equivalent to
  the given one, with constants that do not depend on `p` or `q`. The norms obtained from two square
  chart partitions and two dyadic partitions are equivalent.
* An element of `B^s_{p,∞}` lies in the little Besov space `b^s_{p,∞}` of `A` exactly when
  `2^{ks} ‖ψₖ(D) (χᵢ Tᵢⱼ)‖_p → 0` as `k → ∞` for each localization. On a compact manifold without
  boundary this describes the closure of the smooth sections in `B^s_{p,∞}`.

The last statement includes `p = ∞`, that is, the closure of the smooth sections in the
Hölder–Zygmund space `𝒞^s = B^s_{∞,∞}`. On `ℝⁿ` the decay of the blocks does not characterise the
closure of the Schwartz functions for `p = ∞`: the constant function `1` satisfies it. It does for
the localizations, which are compactly supported.

## Main declarations

* `TauCeti.SquareChartPartition.memBesov_iff_of_isDyadicPartition`: Besov regularity through any
  dyadic partition.
* `TauCeti.SquareChartPartition.besovWeightedDyadicBlocks`: the weighted blocks of the localizations
  as a continuous linear map on the Besov space.
* `TauCeti.SquareChartPartition.exists_norm_besovWeightedDyadicBlocks_le_and_norm_le`: the
  equivalence of norms.
* `TauCeti.SquareChartPartition.exists_norm_besovWeightedDyadicBlocks_besovSpaceCongr_le`: the
  comparison for two square chart partitions and two dyadic partitions.
* `TauCeti.SquareChartPartition.mem_littleBesovSpace_iff_tendsto_norm_besovWeightedDyadicBlocks` and
  `TauCeti.SquareChartPartition.mem_closure_range_besovOfContMDiffSection_iff_tendsto`: the little
  Besov space and the closure of the smooth sections.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.2.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.3.2 (independence of the dyadic
  partition) and §3.2.2 (Besov spaces on manifolds, defined chart by chart).
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace MeasureTheory TemperedDistribution
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM ENNReal

namespace TauCeti.SquareChartPartition

section Functionals

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {A : SquareChartPartition ι I F V} {φ : ContDiffBump (0 : E)} {ψ ψ' : ℕ → E → ℝ}

/-- **Besov regularity through any dyadic partition.** For a smooth dyadic partition `ψ`, a
functional is `B^s_{p,q}` with respect to `A` exactly when, for each of its localizations `χᵢ Tᵢⱼ`,
the blocks `ψₖ(D) (χᵢ Tᵢⱼ)` are `Lᵖ` functions `fₖ` and the sequence `2^{ks} ‖fₖ‖_p` lies in
`ℓ^q`. -/
theorem memBesov_iff_of_isDyadicPartition {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hψ : IsDyadicPartition ψ) {T : BundleTest I F V →L_c[ℝ] ℝ} :
    A.MemBesov φ s p q T ↔ ∀ i j, ∃ f : ℕ → Lp ℂ p (volume : Measure E),
      (∀ k, fourierMultiplierCLM ℂ (fun ξ ↦ (ψ k ξ : ℂ)) (A.localization i j T) = f k) ∧
        Memℓp (fun k : ℕ ↦ (2 : ℝ) ^ (s * k) * ‖f k‖) q :=
  memBesov_iff.trans <| forall₂_congr fun _ _ ↦
    TemperedDistribution.memBesov_iff_of_isDyadicPartition hψ

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (A) in
/-- **The blocks of a dyadic partition on the Besov space of `A`:** the continuous linear map that
sends the element of `B^s_{p,q}` representing `T` to the tuple of the sequences
`(2^{ks} ψₖ(D) (χᵢ Tᵢⱼ))ₖ ∈ ℓ^q(ℕ, Lᵖ)`, one for each localization `χᵢ Tᵢⱼ`
(`TauCeti.SquareChartPartition.coe_besovWeightedDyadicBlocks_apply`). Its norm is equivalent to the
norm of the Besov space
(`TauCeti.SquareChartPartition.exists_norm_besovWeightedDyadicBlocks_le_and_norm_le`). -/
def besovWeightedDyadicBlocks (hψ : IsDyadicPartition ψ) :
    A.besovSpace φ s p q →L[ℝ] (ι × Fin (Module.finrank ℝ F) →
      lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure E)) q) :=
  ((ContinuousLinearMap.pi fun k : ι × Fin (Module.finrank ℝ F) ↦
      BesovSpace.weightedDyadicBlocks hψ ∘L ContinuousLinearMap.proj k).restrictScalars ℝ) ∘L
    (A.besovSpace φ s p q).subtypeL

/-- The blocks of an element of the Besov space are the blocks of its components. -/
@[simp]
theorem besovWeightedDyadicBlocks_apply (hψ : IsDyadicPartition ψ) (u : A.besovSpace φ s p q)
    (k : ι × Fin (Module.finrank ℝ F)) :
    A.besovWeightedDyadicBlocks hψ u k = BesovSpace.weightedDyadicBlocks hψ (u.val k) :=
  (rfl)

/-- The `n`-th block of the component `k = (i, j)` is the `Lᵖ` function `2^{ns} ψₙ(D) (χᵢ Tᵢⱼ)`,
where `T` is the functional represented by `u`. -/
theorem coe_besovWeightedDyadicBlocks_apply (hψ : IsDyadicPartition ψ) (u : A.besovSpace φ s p q)
    (k : ι × Fin (Module.finrank ℝ F)) (n : ℕ) :
    (A.besovWeightedDyadicBlocks hψ u k n : 𝓢'(E, ℂ)) = (((2 : ℝ) ^ (s * n) : ℝ) : ℂ) •
      fourierMultiplierCLM ℂ (fun ξ ↦ (ψ n ξ : ℂ))
        (A.localization k.1 k.2 (A.besovToDistribution φ s p q u)) := by
  rw [localization_besovToDistribution, besovWeightedDyadicBlocks_apply]
  exact BesovSpace.coe_weightedDyadicBlocks_apply hψ (u.val k) n

variable (A φ s) in
/-- **Every smooth dyadic partition defines the norm of the Besov space of `A`.** There is a
constant `C`, depending on `ψ`, `φ` and `s` but not on `1 ≤ p, q ≤ ∞`, such that the norm of
`u ∈ B^s_{p,q}` and the largest `ℓ^q(ℕ, Lᵖ)` norm of the sequences `(2^{ks} ψₖ(D) (χᵢ Tᵢⱼ))ₖ` are
bounded by `C` times each other. -/
theorem exists_norm_besovWeightedDyadicBlocks_le_and_norm_le (hψ : IsDyadicPartition ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : A.besovSpace φ s p q),
      ‖A.besovWeightedDyadicBlocks hψ u‖ ≤ C * ‖u‖ ∧
        ‖u‖ ≤ C * ‖A.besovWeightedDyadicBlocks hψ u‖ := by
  obtain ⟨C, hC, h⟩ :=
    BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le (F := ℂ) hψ φ s
  refine ⟨C, hC, fun u ↦ ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_,
    (A.norm_besovSpace_le_iff φ (by positivity)).2 fun k ↦ ?_⟩⟩
  · rw [besovWeightedDyadicBlocks_apply]
    exact (h _).1.trans (by gcongr; exact A.norm_besovSpace_val_apply_le φ u k)
  · refine (h _).2.trans ?_
    rw [← besovWeightedDyadicBlocks_apply]
    gcongr
    exact norm_le_pi_norm (A.besovWeightedDyadicBlocks hψ u) k

/-- An element of the Besov space is determined by its blocks for a dyadic partition. -/
theorem besovWeightedDyadicBlocks_injective (hψ : IsDyadicPartition ψ) :
    Function.Injective (A.besovWeightedDyadicBlocks hψ : A.besovSpace φ s p q →L[ℝ] _) := by
  obtain ⟨C, -, h⟩ := A.exists_norm_besovWeightedDyadicBlocks_le_and_norm_le φ s hψ
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ norm_le_zero_iff.1 ?_
  simpa [hu] using (h u).2

variable (A φ s p q) in
/-- **Independence of the localization and of the dyadic partition.** For two square chart
partitions `A` and `B` of `V` and two smooth dyadic partitions `ψ` and `ψ'`, the norm of a
functional computed from its localizations with respect to `B` and the blocks of `ψ'` is bounded by
a constant multiple of the one computed from `A` and `ψ`. -/
theorem exists_norm_besovWeightedDyadicBlocks_besovSpaceCongr_le {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ I F V) (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besovSpace φ s p q,
      ‖B.besovWeightedDyadicBlocks hψ' (A.besovSpaceCongr φ s p q B u)‖ ≤
        C * ‖A.besovWeightedDyadicBlocks hψ u‖ := by
  obtain ⟨C, hC, h⟩ := A.exists_norm_besovWeightedDyadicBlocks_le_and_norm_le φ s hψ
  set L : A.besovSpace φ s p q →L[ℝ] _ :=
    B.besovWeightedDyadicBlocks hψ' ∘L (A.besovSpaceCongr φ s p q B).toContinuousLinearMap
  refine ⟨‖L‖ * C, by positivity, fun u ↦ (L.le_opNorm u).trans ?_⟩
  rw [mul_assoc]
  gcongr
  exact (h u).2

/-- **The little Besov space through any dyadic partition.** Let `1 ≤ p ≤ ∞`, and let `ψ` be a
smooth dyadic partition. An element of the Besov space `B^s_{p,∞}` of `A` lies in the little Besov
space `b^s_{p,∞}` exactly when the blocks `2^{ks} ψₖ(D) (χᵢ Tᵢⱼ)` of each localization of the
functional it represents tend to `0` in `Lᵖ` as `k → ∞`. -/
theorem mem_littleBesovSpace_iff_tendsto_norm_besovWeightedDyadicBlocks
    (hψ : IsDyadicPartition ψ) {u : A.besovSpace φ s p ∞} :
    u ∈ A.littleBesovSpace φ s p ↔
      ∀ k, Tendsto (fun n ↦ ‖A.besovWeightedDyadicBlocks hψ u k n‖) atTop (𝓝 0) := by
  simp only [mem_littleBesovSpace, besovWeightedDyadicBlocks_apply]
  refine forall_congr' fun k ↦ ?_
  rcases eq_or_ne p ∞ with rfl | hp
  · -- The localizations have finite order, so they lie in some `b^t_{∞,∞}(E, ℂ)`.
    obtain ⟨t, ht⟩ := A.exists_memLittleBesov φ ∞ ENNReal.one_lt_top
      (A.besovToDistribution φ s ∞ ∞ u)
    have htk := ht.localization k.1 k.2
    exact BesovSpace.mem_littleBesov_iff_tendsto_norm_weightedDyadicBlocks_of_toDistr_eq hψ
      (htk.memBesov.toBesovSpace_mem_littleBesov_iff.2 htk)
      (htk.memBesov.toDistr_toBesovSpace.trans (A.localization_besovToDistribution φ u k))
  · exact BesovSpace.mem_littleBesov_iff_tendsto_norm_weightedDyadicBlocks hp hψ

end Functionals

/-! ### The closure of the smooth sections -/

section Sections

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {A : SquareChartPartition ι I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)}
  {φ : ContDiffBump (0 : E)} {ψ : ℕ → E → ℝ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The closure of the smooth sections in `B^s_{p,∞}` through any dyadic partition.** Let
`1 ≤ p ≤ ∞`, and let `ψ` be a smooth dyadic partition. A distributional section `T` of `W` in
`B^s_{p,∞}` is a limit of smooth sections in the norm of `B^s_{p,∞}` exactly when the blocks
`2^{ks} ψₖ(D) (χᵢ Tᵢⱼ)` of each of its localizations tend to `0` in `Lᵖ` as `k → ∞`. For `p = ∞`
this describes the closure of the smooth sections in the Hölder–Zygmund space `𝒞^s`. -/
theorem mem_closure_range_besovOfContMDiffSection_iff_tendsto (hψ : IsDyadicPartition ψ)
    {u : A.besovSpace φ s p ∞} :
    u ∈ closure (range (A.besovOfContMDiffSection φ s p ∞)) ↔
      ∀ k, Tendsto (fun n ↦ ‖A.besovWeightedDyadicBlocks hψ u k n‖) atTop (𝓝 0) := by
  rw [closure_range_besovOfContMDiffSection, SetLike.mem_coe,
    mem_littleBesovSpace_iff_tendsto_norm_besovWeightedDyadicBlocks hψ]

end Sections

end TauCeti.SquareChartPartition
