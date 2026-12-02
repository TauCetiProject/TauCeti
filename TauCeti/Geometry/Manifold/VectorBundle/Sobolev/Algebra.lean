/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp

/-!
# The algebra property of Sobolev spaces of sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E` of dimension `n`, and let `Q : W × W' → W₂` be a smooth fibrewise bilinear map of vector
bundles over `M`, a smooth section of `Hom(W, Hom(W', W₂))`. On a compact manifold the Sobolev
spaces `H^s` and the Bessel-potential spaces `H^{s,p}` of distributional sections are those of
square chart partitions of the dual-density bundles
(`TauCeti.SquareChartPartition.MemSobolev`, `TauCeti.SquareChartPartition.MemBesselPotential`).
This file proves that `Q` maps these spaces into themselves above the critical order, for locally
integrable sections `u` of `W` and `v` of `W'`:

* if `n < 2 s` and the distributional sections of `u` and `v` are `H^s`, then so is the
  distributional section of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul`);
* if `n < p < ∞`, `1 < p`, `k ≥ 1` is an integer and the distributional sections of `u` and `v`
  are `H^{k,p}`, then so is that of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin`).

Membership in these spaces with respect to a square chart partition is local regularity at every
point (`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`,
`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), and so the
two statements are the pointwise product rules
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul` and
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin`. They do not depend on the
partitions: the three bundles may carry different ones.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
-/

public section

noncomputable section

open Bundle Module
open scoped ENNReal NNReal Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ I]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ κ' κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₂]
  {A : SquareChartPartition κ I (G →L[ℝ] ℝ) fun x ↦ W x →L[ℝ] DensityBundle I M x}
  {A' : SquareChartPartition κ' I (G' →L[ℝ] ℝ) fun x ↦ W' x →L[ℝ] DensityBundle I M x}
  (A₂ : SquareChartPartition κ₂ I (G₂ →L[ℝ] ℝ) fun x ↦ W₂ x →L[ℝ] DensityBundle I M x)
  (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
  {u : (x : M) → W x} {v : (x : M) → W' x}

/-- **`H^s` sections form an algebra above half the dimension.** Let `Q : W × W' → W₂` be a smooth
fibrewise bilinear map and `n < 2 s`, where `n` is the dimension of `M`, for a real order `s`. If
the distributional sections of the locally integrable sections `u` of `W` and `v` of `W'` are
`H^s` with respect to square chart partitions `A` and `A'`, then the distributional section of
`y ↦ Q y (u y) (v y)` is `H^s` with respect to every square chart partition `A₂`. -/
theorem memSobolev_ofSection_bilin_of_finrank_lt_two_mul {s : ℝ} (hs : finrank ℝ E < 2 * s)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemSobolev s (ofSection I G u)) (hvA : A'.MemSobolev s (ofSection I G' v)) :
    A₂.MemSobolev s (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  rw [A.memSobolev_iff_forall_isLocallySobolevAt] at huA
  rw [A'.memSobolev_iff_forall_isLocallySobolevAt] at hvA
  rw [A₂.memSobolev_iff_forall_isLocallySobolevAt]
  exact fun x ↦ BundleTest.isLocallyMemSobolevAt_two_iff.1 <|
    isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul hs Q hu hv
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (huA x))
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (hvA x))

/-- **`H^{k,p}` sections form an algebra above the critical exponent.** Let `Q : W × W' → W₂` be a
smooth fibrewise bilinear map, `n < p < ∞` with `1 < p`, where `n` is the dimension of `M`, and
`k ≥ 1` an integer. If the distributional sections of the locally integrable sections `u` of `W`
and `v` of `W'` are `H^{k,p}` with respect to square chart partitions `A` and `A'`, then the
distributional section of `y ↦ Q y (u y) (v y)` is `H^{k,p}` with respect to every square chart
partition `A₂`. -/
theorem memBesselPotential_ofSection_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (hpn : (finrank ℝ E : ℝ≥0) < p) {k : ℕ} (hk : k ≠ 0)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemBesselPotential k p (ofSection I G u))
    (hvA : A'.MemBesselPotential k p (ofSection I G' v)) :
    A₂.MemBesselPotential k p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  rw [A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at huA
  rw [A'.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at hvA
  rw [A₂.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top]
  exact fun x ↦ isLocallyMemSobolevAt_ofSection_bilin hp hpn hk Q hu hv (huA x) (hvA x)

end TauCeti.SquareChartPartition
