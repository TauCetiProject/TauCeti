/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov.DyadicPartition
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.LittleBesov
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Density of smooth sections in the Besov spaces of a compact manifold

A square chart partition `A` of the dual-density bundle `W* ⊗ |Λ|` of a smooth real vector bundle
`W` over a manifold without boundary defines the Besov spaces `B^s_{p,q}` of distributional
sections of `W` (`TauCeti.SquareChartPartition.besovSpace`); the partition has finitely many
charts, so the manifold is compact. A smooth section of `W` has empty singular support, so its
distributional section is `B^s_{p,q}` for every real `s` and all `1 ≤ p, q ≤ ∞`, and even lies in
the little Besov space `b^s_{p,∞}` (`TauCeti.SquareChartPartition.littleBesovSpace`). This gives a
real-linear injection `TauCeti.SquareChartPartition.besovOfContMDiffSection` of the smooth sections
into each Besov space, compatible with the inclusions between Besov spaces and with the
identification `B^s_{2,2} = H^s`.

Conversely, the reconstruction of a tuple of Schwartz functions on the charts is the distributional
section of a smooth section
(`TauCeti.SquareChartPartition.exists_contMDiffSection_reconstruction_schwartzMap`). The density
of these reconstructions then transfers to the smooth sections:

* for `p, q < ∞` the smooth sections are dense in `B^s_{p,q}`
  (`TauCeti.SquareChartPartition.denseRange_besovOfContMDiffSection`);
* for every `1 ≤ p ≤ ∞` their closure in `B^s_{p,∞}` is the little Besov space `b^s_{p,∞}`
  (`TauCeti.SquareChartPartition.closure_range_besovOfContMDiffSection`), so they are not dense in
  `B^s_{p,∞}` whenever `b^s_{p,∞}` is a proper subspace. At `p = q = ∞` this says that the closure
  of the smooth sections in the Hölder–Zygmund space `𝒞^s` is the little Hölder–Zygmund space;
* through any smooth dyadic partition `ψ`, an element of `B^s_{p,∞}` lies in this closure exactly
  when the blocks `2^{ks} ψₖ(D) (χᵢ Tᵢⱼ)` of each localization tend to `0` in `Lᵖ`
  (`TauCeti.SquareChartPartition.mem_closure_range_besovOfContMDiffSection_iff_tendsto`).

Since the Besov spaces and the little Besov spaces of two partitions are isomorphic through maps
that do not change the represented distribution (`TauCeti.SquareChartPartition.besovSpaceCongr`,
`TauCeti.SquareChartPartition.littleBesovSpaceCongr`), these statements do not depend on the
partition.

## Main declarations

* `TauCeti.SquareChartPartition.memBesov_ofSection`,
  `TauCeti.SquareChartPartition.memLittleBesov_ofSection`: smooth sections are `B^s_{p,q}` and
  `b^s_{p,∞}` of every order.
* `TauCeti.SquareChartPartition.besovOfContMDiffSection`: the inclusion of smooth sections into
  the Besov space.
* `TauCeti.SquareChartPartition.range_ofContMDiffSection_le_range_besovToDistribution`,
  `TauCeti.SquareChartPartition.range_ofContMDiffSection_le_range_littleBesovToDistribution`: the
  represented distributional sections include the smooth sections.
* `TauCeti.SquareChartPartition.denseRange_besovOfContMDiffSection`: density for `p, q < ∞`.
* `TauCeti.SquareChartPartition.closure_range_besovOfContMDiffSection`: the closure of the smooth
  sections in `B^s_{p,∞}` is `b^s_{p,∞}`.
* `TauCeti.SquareChartPartition.mem_closure_range_besovOfContMDiffSection_iff_tendsto`: the closure
  through any dyadic partition.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976,
  Theorem 3.4.2(b, c) (density of the Schwartz functions in `B^s_{p,q}` for `p, q < ∞`, and their
  closure for `q = ∞`).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM ENNReal

namespace TauCeti.SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]

variable (A : SquareChartPartition ι I (G →L[ℝ] ℝ)
  (fun x ↦ W x →L[ℝ] DensityBundle I M x)) (φ : ContDiffBump (0 : E))

/-! ### Smooth sections in the Besov spaces -/

section MemBesov

variable (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Smooth sections are Besov of every order.** The distributional section of a smooth section is
`B^s_{p,q}` with respect to `A` for every real `s` and all `1 ≤ p, q ≤ ∞`. -/
theorem memBesov_ofSection (u : Cₛ^∞⟮I; G, W⟯) :
    A.MemBesov φ s p q (BundleDistribution.ofSection I G u) :=
  A.memBesov_of_singularSupport_eq_empty φ
    (BundleDistribution.singularSupport_ofSection_eq_empty u.contMDiff)

/-- **Smooth sections are little Besov of every order.** The distributional section of a smooth
section is `b^s_{p,∞}` with respect to `A` for every real `s` and every `1 ≤ p ≤ ∞`. -/
theorem memLittleBesov_ofSection (u : Cₛ^∞⟮I; G, W⟯) :
    A.MemLittleBesov φ s p (BundleDistribution.ofSection I G u) :=
  A.memLittleBesov_of_singularSupport_eq_empty φ
    (BundleDistribution.singularSupport_ofSection_eq_empty u.contMDiff)

/-- The canonical real-linear map from smooth sections to the Besov space `B^s_{p,q}` of `A`,
sending a smooth section to the element representing its distributional section
(`TauCeti.SquareChartPartition.besovToDistribution_besovOfContMDiffSection`). -/
def besovOfContMDiffSection : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] A.besovSpace φ s p q where
  toFun u := A.ofMemBesov φ (A.memBesov_ofSection φ s p q u)
  map_add' u v := by
    apply A.besovToDistribution_injective φ
    rw [map_add, besovToDistribution_ofMemBesov, besovToDistribution_ofMemBesov,
      besovToDistribution_ofMemBesov]
    exact BundleDistribution.ofSection_add (u.contMDiff.continuous.locallyIntegrableSection I)
      (v.contMDiff.continuous.locallyIntegrableSection I)
  map_smul' a u := by
    apply A.besovToDistribution_injective φ
    rw [map_smul, RingHom.id_apply, besovToDistribution_ofMemBesov,
      besovToDistribution_ofMemBesov]
    exact BundleDistribution.ofSection_smul u a

/-- A smooth section in the Besov space represents its distributional section. -/
@[simp]
theorem besovToDistribution_besovOfContMDiffSection (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovToDistribution φ s p q (A.besovOfContMDiffSection φ s p q u) =
      BundleDistribution.ofSection I G u :=
  A.besovToDistribution_ofMemBesov φ (A.memBesov_ofSection φ s p q u)

/-- The distributional sections represented by elements of `B^s_{p,q}` include the smooth
sections. -/
theorem range_ofContMDiffSection_le_range_besovToDistribution :
    LinearMap.range (BundleDistribution.ofContMDiffSection I G W) ≤
      LinearMap.range (A.besovToDistribution φ s p q) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨A.besovOfContMDiffSection φ s p q u, by simp⟩

/-- Distinct smooth sections give distinct elements of the Besov space. -/
theorem besovOfContMDiffSection_injective :
    Function.Injective (A.besovOfContMDiffSection φ s p q) := by
  intro u v h
  have heq : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v := by
    simpa using congrArg (A.besovToDistribution φ s p q) h
  ext x
  exact congrFun (BundleDistribution.ofSection_injective_of_continuous
    u.contMDiff.continuous v.contMDiff.continuous heq) x

variable {s q} in
/-- The inclusion `B^s_{p,q} ⊆ B^{s'}_{p,q'}` commutes with the smooth-section inclusions. -/
@[simp]
theorem besovInclusion_besovOfContMDiffSection {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')]
    (hs : s' ≤ s) (hq : q ≤ q') (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovInclusion φ p hs hq (A.besovOfContMDiffSection φ s p q u) =
      A.besovOfContMDiffSection φ s' p q' u :=
  A.besovToDistribution_injective φ (by simp)

variable {s p} in
/-- The Bernstein embedding `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}` commutes with the
smooth-section inclusions. -/
@[simp]
theorem besovInclusionOfExponentLE_besovOfContMDiffSection {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r)
    (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovInclusionOfExponentLE φ q hpr (A.besovOfContMDiffSection φ s p q u) =
      A.besovOfContMDiffSection φ _ r q u :=
  A.besovToDistribution_injective φ (by simp)

/-- The identification of the Besov spaces of two partitions sends a smooth section of one to the
same smooth section of the other. -/
@[simp]
theorem besovSpaceCongr_besovOfContMDiffSection {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x))
    (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovSpaceCongr φ s p q B (A.besovOfContMDiffSection φ s p q u) =
      B.besovOfContMDiffSection φ s p q u :=
  B.besovToDistribution_injective φ (by simp)

/-- The change of bump function sends a smooth section of the Besov space to the same smooth
section. -/
@[simp]
theorem besovBumpEquiv_besovOfContMDiffSection (φ' : ContDiffBump (0 : E))
    (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovBumpEquiv φ s p q φ' (A.besovOfContMDiffSection φ s p q u) =
      A.besovOfContMDiffSection φ' s p q u :=
  A.besovToDistribution_injective φ' (by simp)

/-- The identification `B^s_{2,2} = H^s` sends a smooth section of the Besov space to the same
smooth section of the Sobolev space. -/
@[simp]
theorem besovSpaceEquivSobolevSpace_besovOfContMDiffSection (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovSpaceEquivSobolevSpace φ s (A.besovOfContMDiffSection φ s 2 2 u) =
      A.ofContMDiffSection s u :=
  A.toDistribution_injective s (by simp)

/-- **Reconstructions of Schwartz tuples are smooth sections.** Every element of the Besov space
reconstructed from a tuple of Schwartz functions on the charts is the image of a smooth section. -/
theorem range_besovReconstruction_toBesovSpaceCLM_subset :
    (range fun f : ι × Fin (Module.finrank ℝ (G →L[ℝ] ℝ)) → 𝓢(E, ℂ) ↦
      A.besovReconstruction φ s p q (fun k ↦ SchwartzMap.toBesovSpaceCLM ℂ φ s p q (f k))) ⊆
      range (A.besovOfContMDiffSection φ s p q) := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨u, hu⟩ := A.exists_contMDiffSection_reconstruction_schwartzMap f
  refine ⟨u, A.besovToDistribution_injective φ ?_⟩
  dsimp only
  rw [besovToDistribution_besovOfContMDiffSection, besovReconstruction_toBesovSpaceCLM,
    besovToDistribution_ofMemBesov, hu]

/-- **Smooth sections are dense in `B^s_{p,q}` for `p, q < ∞`.** -/
theorem denseRange_besovOfContMDiffSection (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    DenseRange (A.besovOfContMDiffSection φ s p q) :=
  (A.denseRange_besovReconstruction_toBesovSpaceCLM φ s p q hp hq).mono
    (A.range_besovReconstruction_toBesovSpaceCLM_subset φ s p q)

end MemBesov

/-! ### The closure of the smooth sections in `B^s_{p,∞}` -/

section LittleBesov

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A smooth section in the Besov space `B^s_{p,∞}` lies in the little Besov space `b^s_{p,∞}`. -/
theorem besovOfContMDiffSection_mem_littleBesovSpace (u : Cₛ^∞⟮I; G, W⟯) :
    A.besovOfContMDiffSection φ s p ∞ u ∈ A.littleBesovSpace φ s p := by
  rw [mem_littleBesovSpace_iff_memLittleBesov, besovToDistribution_besovOfContMDiffSection]
  exact A.memLittleBesov_ofSection φ s p u

/-- The distributional sections represented by elements of `b^s_{p,∞}` include the smooth
sections. -/
theorem range_ofContMDiffSection_le_range_littleBesovToDistribution :
    LinearMap.range (BundleDistribution.ofContMDiffSection I G W) ≤
      LinearMap.range (A.littleBesovToDistribution φ s p) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨_, A.besovOfContMDiffSection_mem_littleBesovSpace φ s p u⟩, by simp⟩

/-- **The little Besov space is the closure of the smooth sections.** For every real `s` and every
`1 ≤ p ≤ ∞`, the closure of the smooth sections in the Besov space `B^s_{p,∞}` of `A` is the little
Besov space `b^s_{p,∞}`. -/
theorem closure_range_besovOfContMDiffSection :
    closure (range (A.besovOfContMDiffSection φ s p ∞)) = A.littleBesovSpace φ s p := by
  refine subset_antisymm ((A.isClosed_littleBesovSpace φ s p).closure_subset_iff.2 ?_) ?_
  · rintro _ ⟨u, rfl⟩
    exact A.besovOfContMDiffSection_mem_littleBesovSpace φ s p u
  · rw [← A.closure_range_besovReconstruction_toBesovSpaceCLM φ s p]
    exact closure_mono (A.range_besovReconstruction_toBesovSpaceCLM_subset φ s p ∞)

variable {A φ s p} in
/-- **The closure of the smooth sections in `B^s_{p,∞}` through any dyadic partition.** Let
`1 ≤ p ≤ ∞`, and let `ψ` be a smooth dyadic partition. A distributional section `T` of `W` in
`B^s_{p,∞}` is a limit of smooth sections in the norm of `B^s_{p,∞}` exactly when the blocks
`2^{ks} ψₖ(D) (χᵢ Tᵢⱼ)` of each of its localizations tend to `0` in `Lᵖ` as `k → ∞`. For `p = ∞`
this describes the closure of the smooth sections in the Hölder–Zygmund space `𝒞^s`. -/
theorem mem_closure_range_besovOfContMDiffSection_iff_tendsto {ψ : ℕ → E → ℝ}
    (hψ : IsDyadicPartition ψ) {u : A.besovSpace φ s p ∞} :
    u ∈ closure (range (A.besovOfContMDiffSection φ s p ∞)) ↔
      ∀ k, Tendsto (fun n ↦ ‖A.besovWeightedDyadicBlocks hψ u k n‖) atTop (𝓝 0) := by
  rw [closure_range_besovOfContMDiffSection, SetLike.mem_coe,
    mem_littleBesovSpace_iff_tendsto_norm_besovWeightedDyadicBlocks hψ]

end LittleBesov

end TauCeti.SquareChartPartition
