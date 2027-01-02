/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Real
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Algebra.Module.LinearMap.Index.Bijective
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.BundleDistribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.LinearAlgebra.LinearMap.DomRestrict

/-!
# Real elliptic pseudodifferential operators on the spaces `H^{s,p}`

Let `V` and `W` be smooth real vector bundles of finite rank over a compact manifold `M` of positive
dimension, and let `D : Γ(V) → Γ(W)` be a real operator whose complexification is an elliptic
classical pseudodifferential operator of real order `m`, for instance a parametrix or a power of a
real elliptic differential operator. Let `1 < p < ∞`, let `t` be real and `s = t + m`. This file
develops the elliptic theory of the bounded operator `D : H^{s,p}(V) → H^{t,p}(W)`
(`TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM`).

**The Fredholm property.** By local elliptic regularity, a distributional section `v` of `V` is
`H^{s,p}` exactly when `D v` is `H^{t,p}`. So the theory on all distributional sections
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.BundleDistribution`)
restricts to the spaces `H^{s,p}`: the solutions of `D u = 0` are smooth, and every element of
`H^{t,p}(W)` is the sum of an element of `D H^{s,p}(V)` and a smooth section. Hence the kernel and
the cokernel of `D` on `H^{s,p}` are those of `D` on smooth sections, which are finite-dimensional.
So `D` is Fredholm, and its index is the index of `D` on smooth sections. It depends neither on `s`
nor on `p`, and counts real dimensions.

**Estimates.** The range of a Fredholm operator is closed, which gives the elliptic estimate
`‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖j u‖)` for every continuous linear map `j` which is injective
on the smooth solutions of `D v = 0`, for instance the inclusion into a space `H^{r,p}(V)`. On the
`L²`-orthogonal complement of these solutions, `‖u‖_{H^{s,p}} ≤ C ‖D u‖_{H^{t,p}}`.

**Solvability.** For `f ∈ H^{t,p}(W)`, the equation `D u = f` has a solution `u ∈ H^{s,p}(V)`
exactly when `f` vanishes at the dual-density tests `φ` of `W` with `Dᵗ φ = 0`. If `M` and the
bundles carry Riemannian metrics and `D'` is a formal adjoint of `D`, this says that
`∫ ⟪w, f⟫ dV = 0` for every smooth `w` with `D' w = 0`.

**The Fredholm alternative.** A complement of `D Γ(V)` in `Γ(W)` is also one of `D H^{s,p}(V)` in
`H^{t,p}(W)`. For a finite measure on `M` with a smooth positive density and a formal adjoint `D'`
of `D` for this measure and smooth Riemannian metrics on `V` and `W`, the splitting
`Γ(W) = D Γ(V) ⊕ ker D'` of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel` thus gives
`H^{t,p}(W) = D H^{s,p}(V) ⊕ ker D'`. Nothing is assumed of `D'` beyond being a formal adjoint.

For differential operators, on manifolds of any dimension, these results are in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.BesselPotential` and
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.Solvability`.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `memBesselPotential_extendBundleDistributionCLM_real_iff`,
  `exists_besselPotentialOfContMDiffSection_eq_of_complexifyLinearMap`: elliptic regularity.
* `isFredholm_besselPotentialRealSectionPseudodifferentialCLM`,
  `index_besselPotentialRealSectionPseudodifferentialCLM`: the operator is Fredholm, with the index
  of `D` on smooth sections.
* `exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_add_norm`,
  `exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_of_orthogonal`: the
  elliptic estimates.
* `mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff`,
  `mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`: solvability.
* `isTopCompl_range_besselPotentialRealSectionPseudodifferentialCLM_map`: a complement of the range
  of `D` on smooth sections is one on the spaces `H^{s,p}`.
* `isTopCompl_range_besselPotentialRealSectionPseudodifferentialCLM`: the Fredholm alternative.
* `existsUnique_besselPotentialRealSectionPseudodifferentialCLM_eq`: the solution orthogonal to the
  kernel.
* `index_besselPotentialRealSectionPseudodifferentialCLM_eq_finrank_sub`: the index is
  `dim ker D - dim ker D'`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property and the independence of the index from the Sobolev
  order).
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (operators on the spaces `H^{s,p}`).
-/

public section

noncomputable section

open Bundle ContMDiffSection MeasureTheory TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct ENNReal RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

/-! ### Regularity and the Fredholm property -/

section Fredholm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {m r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

include hDe hp hp_top in
/-- **Elliptic regularity for distributional sections in `H^{s,p}`.** Let `1 < p < ∞` and let `D` be
a real operator whose complexification is an elliptic classical pseudodifferential operator of order
`m`. For `s = t + m`, a distributional section `v` of `V` is `H^{s,p}` exactly when `D v` is
`H^{t,p}`. -/
theorem memBesselPotential_extendBundleDistributionCLM_real_iff [SigmaCompactSpace M]
    (h : t + m = s) {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} :
    B.MemBesselPotential t p
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ↔
      A.MemBesselPotential s p v := by
  obtain rfl : t = s - m := by linarith
  simp only [SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top,
    hDe.isLocallyMemSobolevAt_extendBundleDistributionCLM_real_iff hD hp hp_top]

include hDe in
/-- **Elliptic regularity on the scale `H^{s,p}`.** Let `1 < p < ∞` and let `D` be elliptic of order
`m`. If `f ∈ H^{r,p}(V)` and `D f` is the element `g` of `H^{t,p}(W)`, then `f` is the element of
`H^{s,p}(V)`, for `s = t + m`, whose image under `D` is `g`. -/
theorem exists_besselPotentialInclusion_eq_and_besselPotentialRealSectionPseudodifferentialCLM_eq
    [SigmaCompactSpace M] {q : ℝ} (h : q + m ≤ r) (hqt : q ≤ t) (hs : t + m = s) (hrs : r ≤ s)
    {f : A.besselPotentialSpace r p} {g : B.besselPotentialSpace t p}
    (hf : A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h f =
      B.besselPotentialInclusion hqt g) :
    ∃ u : A.besselPotentialSpace s p, A.besselPotentialInclusion hrs u = f ∧
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD hs.le u = g := by
  have hdist : (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
      (A.besselPotentialToDistribution r p f) = B.besselPotentialToDistribution t p g := by
    simpa using congrArg (B.besselPotentialToDistribution q p) hf
  have hmem : A.MemBesselPotential s p (A.besselPotentialToDistribution r p f) :=
    (hDe.memBesselPotential_extendBundleDistributionCLM_real_iff A B hD hp hp_top hs).1
      (hdist ▸ B.memBesselPotential_besselPotentialToDistribution g)
  exact ⟨A.ofMemBesselPotential hmem, A.besselPotentialToDistribution_injective (by simp),
    B.besselPotentialToDistribution_injective (by simp [hdist])⟩

variable [CompactSpace M]

include hDe in
/-- **Smoothness of solutions.** Let `1 < p < ∞`. An element `u` of `H^{s,p}(V)` for which `D u` is
a smooth section `f`, with `D` elliptic, is a smooth section `v`, and `D v = f`. -/
theorem exists_besselPotentialOfContMDiffSection_eq_of_complexifyLinearMap (h : t + m ≤ s)
    {u : A.besselPotentialSpace s p} {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hu : A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h u =
      B.besselPotentialOfContMDiffSection t hp hp_top f) :
    ∃ v, A.besselPotentialOfContMDiffSection s hp hp_top v = u ∧ D v = f := by
  obtain ⟨v, hv⟩ := hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD
    (v := A.besselPotentialToDistribution s p u) (f := f)
    (by simpa using congrArg (B.besselPotentialToDistribution t p) hu)
  obtain rfl : A.besselPotentialOfContMDiffSection s hp hp_top v = u :=
    A.besselPotentialToDistribution_injective (by simpa using hv)
  exact ⟨v, rfl, B.besselPotentialOfContMDiffSection_injective t hp hp_top (by simpa using hu)⟩

include hDe in
/-- Smoothness of solutions in the form of the regularity hypothesis of the comparison lemmas for
commutative squares. -/
private theorem forall_exists_besselPotentialOfContMDiffSection_eq (h : t + m ≤ s) :
    ∀ u f, A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h u =
      B.besselPotentialOfContMDiffSection t hp hp_top f →
        ∃ v, A.besselPotentialOfContMDiffSection s hp hp_top v = u :=
  fun _ _ hu ↦ (hDe.exists_besselPotentialOfContMDiffSection_eq_of_complexifyLinearMap A B hD hp
    hp_top h hu).imp fun _ ↦ And.left

include hDe in
/-- **The kernel consists of smooth sections.** Let `1 < p < ∞`. The solutions of `D u = 0` in any
space `H^{s,p}(V)`, for an elliptic operator `D`, are the smooth ones. -/
theorem ker_besselPotentialRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h).ker =
      (LinearMap.ker D).map (A.besselPotentialOfContMDiffSection s hp hp_top) :=
  (LinearMap.map_ker_eq_ker_of_regularity
    (f := (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h).toLinearMap)
    (j := B.besselPotentialOfContMDiffSection t hp hp_top) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h)).symm

include hDe in
/-- **Solvability with smooth data.** Let `1 < p < ∞`. A smooth section of `W` is `D u` for some
`u ∈ H^{s,p}(V)`, with `D` elliptic, exactly when it is `D v` for a smooth section `v`. -/
theorem comap_range_besselPotentialRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h).range.comap
      (B.besselPotentialOfContMDiffSection t hp hp_top) = LinearMap.range D :=
  LinearMap.comap_range_eq_range_of_regularity
    (f := (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h).toLinearMap)
    (i := A.besselPotentialOfContMDiffSection s hp hp_top) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h)

include hDe in
/-- **Elliptic equations are solvable on `H^{s,p}` modulo smooth sections.** Let `1 < p < ∞` and
`s = t + m`. Every element of `H^{t,p}(W)` is the sum of `D u`, for some `u ∈ H^{s,p}(V)`, and a
smooth section. -/
theorem range_besselPotentialRealSectionPseudodifferentialCLM_sup_range_eq_top (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range ⊔
      LinearMap.range (B.besselPotentialOfContMDiffSection t hp hp_top) = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- Solve `D v + g = f` for a distributional section `v` and a smooth section `g`.
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨g, rfl⟩, hvg⟩ := Submodule.mem_sup.1
    (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top hD ▸
      Submodule.mem_top (x := B.besselPotentialToDistribution t p f))
  rw [ContinuousLinearMap.coe_coe] at hvg
  -- Then `D v = f - g` is `H^{t,p}`, so `v` is `H^{s,p}`.
  have hDv : (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v =
      B.besselPotentialToDistribution t p
        (f - B.besselPotentialOfContMDiffSection t hp hp_top g) := by
    simpa using eq_sub_of_add_eq hvg
  have hv := (hDe.memBesselPotential_extendBundleDistributionCLM_real_iff A B hD hp hp_top h).1
    (hDv ▸ B.memBesselPotential_besselPotentialToDistribution _)
  refine Submodule.mem_sup.2 ⟨_, ⟨A.ofMemBesselPotential hv, rfl⟩, _, ⟨g, rfl⟩,
    B.besselPotentialToDistribution_injective ?_⟩
  simpa using hvg

include hDe in
/-- **Real elliptic pseudodifferential operators are Fredholm on the spaces `H^{s,p}`**, as
operators `H^{t + m,p}(V) → H^{t,p}(W)`, for `1 < p < ∞` and every real `t`. No measure, metric or
formal adjoint enters. -/
theorem isFredholm_besselPotentialRealSectionPseudodifferentialCLM (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).IsFredholm := by
  have := hDe.finiteDimensional_ker_of_complexifyLinearMap hD
  have := hDe.finiteDimensional_coker_of_complexifyLinearMap hD
  have hcomm (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
      (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).toLinearMap
        (A.besselPotentialOfContMDiffSection s hp hp_top u) =
      B.besselPotentialOfContMDiffSection t hp hp_top (D u) := by simp
  have hj := B.besselPotentialOfContMDiffSection_injective t hp hp_top
  have hreg := hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h.le
  exact .of_finite_ker_coker _
    (LinearMap.kerEquivOfRegularity hcomm (A.besselPotentialOfContMDiffSection_injective s hp
      hp_top) hj hreg).finiteDimensional
    (LinearMap.cokerEquivOfRegularity hcomm hj hreg
      (hDe.range_besselPotentialRealSectionPseudodifferentialCLM_sup_range_eq_top A B hD hp hp_top
        h)).finiteDimensional

include hDe in
/-- **The index on `H^{s,p}` is the index on smooth sections.** Let `1 < p < ∞`. The index of a real
elliptic operator `D : H^{t + m,p}(V) → H^{t,p}(W)` is the index `dim ker D - dim (Γ(W) ⧸ D Γ(V))`
of `D` acting on smooth sections (`LinearMap.index`). In particular it depends neither on the order
`t`, nor on the exponent `p`, nor on the chart partitions. -/
theorem index_besselPotentialRealSectionPseudodifferentialCLM (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).index = D.index := by
  rw [ContinuousLinearMap.index_def]
  exact (LinearMap.index_eq_of_regularity (fun u ↦ by simp)
    (A.besselPotentialOfContMDiffSection_injective s hp hp_top)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h.le)
    (hDe.range_besselPotentialRealSectionPseudodifferentialCLM_sup_range_eq_top A B hD hp hp_top
      h)).symm

include hDe in
/-- **A complement of the smooth range is one of the range on `H^{s,p}`.** Let `1 < p < ∞`. If a
space `K` of smooth sections is a complement of the range of the elliptic operator `D` on smooth
sections, then its image is a topological complement of the range of
`D : H^{t + m,p}(V) → H^{t,p}(W)`. The space `K` is finite-dimensional, as the cokernel of `D` is.
No measure or metric is involved. -/
theorem isTopCompl_range_besselPotentialRealSectionPseudodifferentialCLM_map (h : t + m = s)
    {K : Submodule ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} (hK : IsCompl (LinearMap.range D) K) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range.IsTopCompl
      (K.map (B.besselPotentialOfContMDiffSection t hp hp_top)) := by
  have := hDe.finiteDimensional_coker_of_complexifyLinearMap hD
  have : FiniteDimensional ℝ K := (Submodule.quotientEquivOfIsCompl _ _ hK).finiteDimensional
  have hcl := (hDe.isFredholm_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top
    h).isClosed_range
  refine Submodule.IsCompl.isTopCompl_of_isClosed ?_ hcl (Submodule.isClosed_of_finiteDimensional _)
  exact ContinuousLinearMap.isCompl_range_map_of_regularity
    (T' := D) (i := A.besselPotentialOfContMDiffSection s hp hp_top) hcl (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (B.denseRange_besselPotentialOfContMDiffSection t hp hp_top)
    (hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h.le) hK

include hDe in
/-- **Lower-order perturbations do not change the index.** Let `1 < p < ∞`. If `D` is elliptic of
order `m` and `D'` differs from `D` by an operator of order `m' < m`, then `D'` and `D` have the
same index as operators `H^{t + m,p}(V) → H^{t,p}(W)`, since they differ by a compact operator. -/
theorem index_besselPotentialRealSectionPseudodifferentialCLM_eq_of_sub_mem
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m) {m' : ℝ}
    (hsub : complexifyLinearMap (D' - D) ∈ sectionClassicalPseudodifferentialOperators m')
    (hm' : m' < m) (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD' h.le).index =
      (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).index := by
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator
    (hDe.isFredholm_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top h)
    (A.isCompactOperator_besselPotentialRealSectionPseudodifferentialCLM_sub B hp hp_top hD hD' hsub
      h.le h.le (by linarith))
  rwa [add_sub_cancel] at hindex

include hDe in
/-- **Invertibility depends neither on the order nor on the exponent.** For `1 < p < ∞`, an elliptic
operator `D` of order `m` is bijective as an operator `H^{t + m,p}(V) → H^{t,p}(W)` exactly when it
is bijective on smooth sections. -/
theorem bijective_besselPotentialRealSectionPseudodifferentialCLM_iff (h : t + m = s) :
    Function.Bijective (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le) ↔
      Function.Bijective D :=
  LinearMap.bijective_iff_of_regularity
    (f := (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).toLinearMap)
    (fun u ↦ by simp) (A.besselPotentialOfContMDiffSection_injective s hp hp_top)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (hDe.forall_exists_besselPotentialOfContMDiffSection_eq A B hD hp hp_top h.le)
    (hDe.range_besselPotentialRealSectionPseudodifferentialCLM_sup_range_eq_top A B hD hp hp_top h)

/-! ### Estimates -/

include hDe in
/-- **The elliptic estimate transverse to the kernel.** Let `1 < p < ∞`, let `D` be an elliptic
operator of order `m` and let `j` be a continuous linear map on `H^{s,p}(V)`, `s = t + m`, which is
injective on the smooth solutions of `D v = 0`, for instance the pairings with a basis of them. Then
`‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖j u‖)`. -/
theorem exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_add_norm
    (h : t + m = s) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : A.besselPotentialSpace s p →L[ℝ] Z)
    (hj : ∀ v, D v = 0 → j (A.besselPotentialOfContMDiffSection s hp hp_top v) = 0 → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besselPotentialSpace s p, ‖u‖ ≤
      C * (‖A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le u‖ + ‖j u‖) := by
  have hF := hDe.isFredholm_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top h
  have := hF.finite_ker
  obtain ⟨_, _, hK, hbound⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hF.isClosed_range
  refine ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate _ hK hbound ?_
  rw [hDe.ker_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top h.le,
    Submodule.disjoint_def]
  rintro _ ⟨v, hv, rfl⟩ hjv
  rw [hj v hv hjv, map_zero]

include hDe in
/-- **The elliptic estimate on `H^{s,p}`.** Let `1 < p < ∞`. For an elliptic operator `D` of order
`m` and `r ≤ s = t + m`, `‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖u‖_{H^{r,p}})`. -/
theorem exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_add
    (h : t + m = s) (hrs : r ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besselPotentialSpace s p, ‖u‖ ≤
      C * (‖A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le u‖ +
        ‖A.besselPotentialInclusion hrs u‖) :=
  hDe.exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_add_norm A B hD hp
    hp_top h (A.besselPotentialInclusion hrs) fun v _ hv ↦
      A.besselPotentialOfContMDiffSection_injective r hp hp_top (by simpa using hv)

/-! ### Solvability -/

include hDe in
/-- **Solvability of real elliptic equations on `H^{s,p}`.** Let `1 < p < ∞` and `s = t + m`. An
element `f` of `H^{t,p}(W)` is `D u` for some `u ∈ H^{s,p}(V)` exactly when the distributional
section it represents vanishes at every dual-density test `φ` of `W` with `Dᵗ φ = 0`. These `φ` form
a finite-dimensional space
(`finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM`). -/
theorem mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff (h : t + m = s)
    {f : B.besselPotentialSpace t p} :
    f ∈ (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
        (realSectionPseudodifferentialCLM D hD).densityTranspose φ = 0 →
          B.besselPotentialToDistribution t p f φ = 0 := by
  rw [← hDe.mem_range_extendBundleDistributionCLM_real_iff hD]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨A.besselPotentialToDistribution s p u, ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · simp [← hu]
  · rw [ContinuousLinearMap.coe_coe] at hv
    -- By elliptic regularity, a distributional solution is `H^{s,p}`.
    have hmem := (hDe.memBesselPotential_extendBundleDistributionCLM_real_iff A B hD hp hp_top h).1
      (hv ▸ B.memBesselPotential_besselPotentialToDistribution f)
    exact ⟨A.ofMemBesselPotential hmem, B.besselPotentialToDistribution_injective (by simp [hv])⟩

end Fredholm

/-! ### The orthogonal complement of the kernel -/

section Orthogonal

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {m s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Kernel

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

include hDe in
/-- **The orthogonal complement of the kernel.** Let `1 < p < ∞`. For an elliptic operator `D`, the
space `H^{s,p}(V)` is the topological direct sum of the kernel of `D` and of the elements that are
orthogonal, for the `L²` pairing of a smooth fibre metric `g`, to every smooth solution of
`D v = 0`. -/
theorem isTopCompl_ker_besselPotentialRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h).ker.IsTopCompl
      (⨅ v : LinearMap.ker D, (A.besselPotentialMetricPairing s p g v).ker) := by
  have := hDe.finiteDimensional_ker_of_complexifyLinearMap hD
  rw [hDe.ker_besselPotentialRealSectionPseudodifferentialCLM A B hD]
  exact isTopCompl_map_iInf_ker
    fun _ _ hv ↦ (A.besselPotentialMetricPairing_self_eq_zero_iff g hp hp_top).1 hv

include hDe in
/-- **The elliptic estimate orthogonal to the kernel.** Let `1 < p < ∞`, let `D` be an elliptic
operator of order `m` and `s = t + m`. There is a constant `C` with
`‖u‖_{H^{s,p}} ≤ C ‖D u‖_{H^{t,p}}` for every `u ∈ H^{s,p}(V)` which is orthogonal, for the `L²`
pairing of a smooth fibre metric `g`, to every smooth solution of `D v = 0`. -/
theorem exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_of_orthogonal
    (h : t + m = s) :
    ∃ C > 0, ∀ u : A.besselPotentialSpace s p,
      (∀ v, D v = 0 → A.besselPotentialMetricPairing s p g v u = 0) →
        ‖u‖ ≤ C * ‖A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le u‖ := by
  obtain ⟨C, hC, hle⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem _
    (hDe.isFredholm_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top
      h).isClosed_range
    (hDe.isTopCompl_ker_besselPotentialRealSectionPseudodifferentialCLM A B g hD hp hp_top h.le)
  exact ⟨C, hC, fun u hu ↦ hle u ((Submodule.mem_iInf _).2 fun v ↦ hu v v.property)⟩

end Kernel

/-! ### Solvability with a formal adjoint -/

section FormalAdjoint

variable [MeasurableSpace M] [BorelSpace M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
  (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
  (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

include hgW hDe hDD' in
/-- **Solvability of elliptic equations through a formal adjoint.** Let `D : Γ(V) → Γ(W)` be a real
elliptic pseudodifferential operator of order `m` between bundles with smooth Riemannian metrics
over a compact Riemannian manifold, and `D'` a formal adjoint of `D`. For `1 < p < ∞` and
`s = t + m`, an element `f` of `H^{t,p}(W)` is `D u` for some `u ∈ H^{s,p}(V)` exactly when
`∫ ⟪w, f⟫ dV = 0` for every smooth section `w` with `D' w = 0`. -/
theorem mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint
    (h : t + m = s) {f : B.besselPotentialSpace t p} :
    f ∈ (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range ↔
      ∀ w, D' w = 0 → B.besselPotentialMetricPairing t p gW w f = 0 := by
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, CoordinateSpace n) ∞ F V
  have hadj := A.besselPotentialMetricPairing_besselPotentialRealSectionPseudodifferentialCLM B g
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner gW hgW hDD' hp hp_top hD h.le
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ w hw
    simp [hadj, hw]
  rw [hDe.mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff A B hD hp hp_top h]
  intro φ hφ
  -- The test `φ` is `⟪w, ·⟫ ρ` for a smooth section `w`, for the Riemannian density `ρ`.
  obtain ⟨w, rfl⟩ := (dualDensityCLE gW riemannianDensitySection_ne_zero).surjective φ
  obtain ⟨w, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) G W).surjective w
  rw [← B.besselPotentialMetricPairing_apply]
  -- Since `Dᵗ φ = 0`, the section `D' w` is orthogonal to itself.
  refine hf w ((A.besselPotentialMetricPairing_self_eq_zero_iff (s := s) g hp hp_top).1 ?_)
  rw [← hadj, B.besselPotentialMetricPairing_apply]
  rw [A.besselPotentialToDistribution_besselPotentialRealSectionPseudodifferentialCLM B,
    ContinuousLinearMap.extendBundleDistributionCLM_apply, hφ, map_zero]

include hgW hDe hDD' in
/-- **The range of a real elliptic operator on `H^{s,p}`** is the common kernel of the `L²` pairings
with the smooth solutions of `D' w = 0`, for a formal adjoint `D'`. -/
theorem range_besselPotentialRealSectionPseudodifferentialCLM_eq_iInf_ker (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range =
      ⨅ w : LinearMap.ker D', (B.besselPotentialMetricPairing t p gW w).ker := by
  ext f
  rw [hDe.mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint A B gW
    hgW hD hDD' hp hp_top h, Submodule.mem_iInf]
  exact ⟨fun hf w ↦ hf w w.property, fun hf w hw ↦ hf ⟨w, hw⟩⟩

include hgW hDe hDD' in
/-- **The solution orthogonal to the kernel.** In the setting of
`mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, if
`f ∈ H^{t,p}(W)` is orthogonal to the smooth solutions of `D' w = 0`, then `D u = f` has exactly one
solution `u ∈ H^{s,p}(V)` orthogonal, for the `L²` pairing of any smooth fibre metric `gV` on `V`,
to the smooth solutions of `D v = 0`. By
`exists_norm_le_mul_norm_besselPotentialRealSectionPseudodifferentialCLM_of_orthogonal`, it
satisfies `‖u‖ ≤ C ‖f‖` with a constant `C` independent of `f`. -/
theorem existsUnique_besselPotentialRealSectionPseudodifferentialCLM_eq (h : t + m = s)
    {f : B.besselPotentialSpace t p}
    (hf : ∀ w, D' w = 0 → B.besselPotentialMetricPairing t p gW w f = 0) :
    ∃! u : A.besselPotentialSpace s p,
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le u = f ∧
        ∀ v, D v = 0 → A.besselPotentialMetricPairing s p gV v u = 0 := by
  simpa [Submodule.mem_iInf] using LinearMap.existsUnique_apply_eq_and_mem_of_isCompl _
    (hDe.isTopCompl_ker_besselPotentialRealSectionPseudodifferentialCLM A B gV hD hp hp_top
      h.le).isCompl
    ((hDe.mem_range_besselPotentialRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint A B gW
      hgW hD hDD' hp hp_top h).2 hf)

end FormalAdjoint

end Orthogonal

/-! ### The Fredholm alternative -/

section FredholmAlternative

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {m s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
  (hDD' : D.IsFormalAdjoint D' μ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

include hμ hDe hDD' in
/-- **The Fredholm alternative on `H^{s,p}`.** On a compact manifold with a finite measure `μ`
having a smooth positive density, let `D : Γ(V) → Γ(W)` be a real elliptic pseudodifferential
operator of order `m` between bundles with smooth Riemannian metrics, and `D'` a formal adjoint of
`D`. Then `H^{t,p}(W) = D H^{t + m,p}(V) ⊕ ker D'` topologically, for `1 < p < ∞` and every real
`t`, where `ker D'` consists of smooth sections. On smooth sections this is
`isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap`. -/
theorem isTopCompl_range_besselPotentialRealSectionPseudodifferentialCLM (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).range.IsTopCompl
      ((LinearMap.ker D').map (B.besselPotentialOfContMDiffSection t hp hp_top)) :=
  hDe.isTopCompl_range_besselPotentialRealSectionPseudodifferentialCLM_map A B hD hp hp_top h
    (hDe.isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap hμ hD hDD')

include hμ hDe hDD' in
/-- **The index of a real elliptic operator on `H^{s,p}`** is `dim ker D - dim ker D'`, for the
kernels on smooth sections and a formal adjoint `D'` of `D` for a finite measure with a smooth
positive density. Both kernels are finite-dimensional
(`finiteDimensional_ker_of_complexifyLinearMap`,
`finiteDimensional_ker_of_isFormalAdjoint_of_complexifyLinearMap`). -/
theorem index_besselPotentialRealSectionPseudodifferentialCLM_eq_finrank_sub (h : t + m = s) :
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le).index =
      (Module.finrank ℝ (LinearMap.ker D) : ℤ) - Module.finrank ℝ (LinearMap.ker D') :=
  (hDe.index_besselPotentialRealSectionPseudodifferentialCLM A B hD hp hp_top h).trans
    (LinearMap.index_eq_finrank_sub_of_isCompl D
      (hDe.isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap hμ hD hDD'))

end FredholmAlternative

end TauCeti.IsSectionClassicalElliptic
