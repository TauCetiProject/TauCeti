/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.BesselPotential
import TauCeti.Algebra.Module.LinearMap.Index.Bijective
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Normed.Operator.Banach.APriori
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Elliptic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp

/-!
# Elliptic differential operators on the spaces `H^{s,p}` of distributional sections

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M`, let
`D : Γ(V) → Γ(W)` be an elliptic differential operator of order at most `m`, and let `1 < p < ∞`.
This file develops the elliptic theory of `D` on the Bessel-potential spaces `H^{s,p}` of
distributional sections, for all real orders. For `p = 2` these are the results on the Sobolev
spaces `H^s` of
`TauCeti/Geometry/Manifold/VectorBundle/Sobolev/DifferentialOperator/Elliptic.lean`.

**Regularity and the estimate.** If `D T` is `H^{t,p}`, then `T` is `H^{t + m,p}`: this is a local
statement, proved with a parametrix. The estimate
`‖T‖_{H^{t + m,p}} ≤ C (‖D T‖_{H^{t,p}} + ‖T‖_{H^{r,p}})`, for any real
`r`, follows from regularity by the closed graph theorem
(`ContinuousLinearMap.exists_norm_le_mul_add_of_forall_exists`). The pairs `(D T, T)` form a closed
subspace of `H^{t,p}(W) × H^{r,p}(V)`, since `D` is continuous on distributional sections, and by
regularity `(D T, T) ↦ T` is a linear map from it to `H^{t + m,p}(V)`, whose graph is closed.

**The Fredholm property.** Let `M` be compact. The bounded operator `D : H^{t + m,p}(V) →
H^{t,p}(W)` (`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`) has closed
range, by the estimate and Rellich's theorem. A solution `u ∈ H^{s,p}` of `D u = f` with `f` smooth
is smooth, so the kernel of `D` on `H^{s,p}` is its kernel on smooth sections. Smooth sections are
dense in `H^{t,p}(W)`, and the cokernel of `D` on smooth sections is finite-dimensional
(`TauCeti.IsSectionElliptic.finiteDimensional_coker`), so a complement of `D Γ(V)` in `Γ(W)` is also
one of `D H^{t + m,p}(V)` in `H^{t,p}(W)`. Hence `D` is Fredholm, and its kernel, cokernel and index
are those of `D` on smooth sections: they depend neither on the order `t` nor on the exponent `p`.
No measure or metric is involved, and no action of a parametrix on distributional sections.

**The Fredholm alternative.** For a finite measure `μ` with a smooth positive density and a formal
adjoint `D'` of `D` for `μ` and smooth Riemannian metrics on `V` and `W`,

`H^{t,p}(W) = D H^{t + m,p}(V) ⊕ ker D'`,

where `ker D'` consists of smooth sections.

## Main results

* `TauCeti.IsSectionElliptic.memBesselPotential_of_differentialOperatorCLM`,
  `TauCeti.IsSectionElliptic.exists_besselPotentialOfContMDiffSection_eq`,
  `exists_besselPotentialInclusion_eq_and_besselPotentialDifferentialOperatorCLM_eq` in the
  namespace `TauCeti.IsSectionElliptic`: elliptic regularity.
* `TauCeti.IsSectionElliptic.exists_norm_ofMemBesselPotential_le`: the elliptic estimate for
  distributional sections.
* `TauCeti.IsSectionElliptic.exists_norm_besselPotentialOfContMDiffSection_le`: the elliptic
  estimate for smooth sections on a compact manifold.
* `exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_add_norm` in the namespace
  `TauCeti.IsSectionElliptic`: the elliptic estimate with an error term that only has to be
  injective on the kernel.
* `TauCeti.IsSectionElliptic.ker_besselPotentialDifferentialOperatorCLM`,
  `TauCeti.IsSectionElliptic.isClosed_range_besselPotentialDifferentialOperatorCLM`: the kernel
  consists of smooth sections, and the range is closed.
* `TauCeti.IsSectionElliptic.isCompl_range_besselPotentialDifferentialOperatorCLM_map`: a complement
  of the range of `D` on smooth sections is one on the spaces `H^{s,p}`.
* `TauCeti.IsSectionElliptic.isFredholm_besselPotentialDifferentialOperatorCLM`: elliptic operators
  are Fredholm on the spaces `H^{s,p}`.
* `TauCeti.IsSectionElliptic.index_besselPotentialDifferentialOperatorCLM_eq_index`: their index is
  the index of `D` on smooth sections.
* `TauCeti.IsSectionElliptic.index_besselPotentialDifferentialOperatorCLM_eq_of_sub_mem`:
  lower-order perturbations do not change their index.
* `TauCeti.IsSectionElliptic.injective_besselPotentialDifferentialOperatorCLM_iff`,
  `TauCeti.IsSectionElliptic.surjective_besselPotentialDifferentialOperatorCLM_iff`,
  `TauCeti.IsSectionElliptic.bijective_besselPotentialDifferentialOperatorCLM_iff`: they are
  injective, surjective or bijective exactly when `D` is on smooth sections.
* `TauCeti.IsSectionElliptic.isCompl_range_besselPotentialDifferentialOperatorCLM`,
  `TauCeti.IsSectionElliptic.index_besselPotentialDifferentialOperatorCLM`: the Fredholm
  alternative, and the index `dim ker D - dim ker D'`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic regularity and the elliptic estimate for `p = 2`).
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (operators on the spaces `H^{s,p}`).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff CompactConvergenceCLM ENNReal

namespace TauCeti

namespace IsSectionElliptic

/-! ### Regularity and the elliptic estimate -/

section Regularity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Elliptic regularity for distributional sections in `H^{s,p}`.** Let `1 < p < ∞`. If `D` is an
elliptic differential operator of order at most `m` and `D T` is `H^{t,p}`, then the distributional
section `T` is `H^{t + m,p}`. -/
theorem memBesselPotential_of_differentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
    (hT : B.MemBesselPotential t p (BundleDistribution.differentialOperatorCLM hD T)) :
    A.MemBesselPotential (t + m) p T := by
  rw [SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top] at hT ⊢
  rw [BundleDistribution.differentialOperatorCLM_def] at hT
  exact fun x ↦ (isSectionElliptic_iff.1 hDe.densityTranspose
    x).isLocallyMemSobolevAt_of_localOperatorDualCLM hp hp_top _ (hT x)

/-- **The elliptic estimate in `H^{s,p}`.** Let `1 < p < ∞`, let `D` be an elliptic operator of
order at most `m`, `s = t + m`, and let `r` be a real order. There is a constant `C` with
`‖T‖_{H^{s,p}} ≤ C (‖D T‖_{H^{t,p}} + ‖T‖_{H^{r,p}})` for every distributional section `T` which is
`H^{r,p}` and for which `D T` is `H^{t,p}`; such a `T` is `H^{s,p}`
(`TauCeti.IsSectionElliptic.memBesselPotential_of_differentialOperatorCLM`). -/
theorem exists_norm_ofMemBesselPotential_le (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
      (hs : A.MemBesselPotential s p T)
      (hDT : B.MemBesselPotential t p (BundleDistribution.differentialOperatorCLM hD T))
      (hr : A.MemBesselPotential r p T),
      ‖A.ofMemBesselPotential hs‖ ≤
        C * (‖B.ofMemBesselPotential hDT‖ + ‖A.ofMemBesselPotential hr‖) := by
  -- The distributional sections, as functions on test sections, continuously in each space.
  let i : B.besselPotentialSpace t p →L[ℝ] DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W → ℝ :=
    { toFun T φ := B.besselPotentialToDistribution t p T φ
      map_add' T T' := funext fun φ ↦ by simp
      map_smul' c T := funext fun φ ↦ by simp
      cont := continuous_pi (B.continuous_besselPotentialToDistribution_apply t p) }
  let P : A.besselPotentialSpace r p →L[ℝ] DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W → ℝ :=
    { toFun T φ :=
        BundleDistribution.differentialOperatorCLM hD (A.besselPotentialToDistribution r p T) φ
      map_add' T T' := funext fun φ ↦ by simp
      map_smul' c T := funext fun φ ↦ by simp
      cont := continuous_pi fun φ ↦ by
        simp only [BundleDistribution.differentialOperatorCLM_apply]
        exact A.continuous_besselPotentialToDistribution_apply r p _ }
  let j (σ : ℝ) :
      A.besselPotentialSpace σ p →L[ℝ] DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F V → ℝ :=
    { toFun T φ := A.besselPotentialToDistribution σ p T φ
      map_add' T T' := funext fun φ ↦ by simp
      map_smul' c T := funext fun φ ↦ by simp
      cont := continuous_pi (A.continuous_besselPotentialToDistribution_apply σ p) }
  -- By regularity, `T` is `H^{s,p}` when `D T` is `H^{t,p}`; the closed graph theorem bounds it.
  obtain ⟨C, hC, hle⟩ := i.exists_norm_le_mul_add_of_forall_exists P (j r) (j s)
    (fun T T' hT ↦ A.besselPotentialToDistribution_injective (DFunLike.coe_injective hT))
    fun x y hxy ↦ by
      have hxy : B.besselPotentialToDistribution t p x =
          BundleDistribution.differentialOperatorCLM hD (A.besselPotentialToDistribution r p y) :=
        DFunLike.coe_injective hxy
      exact ⟨A.ofMemBesselPotential (h ▸ hDe.memBesselPotential_of_differentialOperatorCLM A B hp
        hp_top (hxy ▸ B.memBesselPotential_besselPotentialToDistribution x)),
        funext fun φ ↦ congrArg (· φ) (A.besselPotentialToDistribution_ofMemBesselPotential _)⟩
  refine ⟨C, hC, fun hs hDT hr ↦ hle _ _ _ (funext fun φ ↦ ?_) (funext fun φ ↦ ?_)⟩
  · simp only [i, P, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [B.besselPotentialToDistribution_ofMemBesselPotential,
      A.besselPotentialToDistribution_ofMemBesselPotential]
  · simp only [j, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [A.besselPotentialToDistribution_ofMemBesselPotential,
      A.besselPotentialToDistribution_ofMemBesselPotential]

/-- **The elliptic estimate in `H^{s,p}` for smooth sections.** Let `1 < p < ∞`, let `D` be an
elliptic operator of order at most `m` on a compact manifold, `s = t + m`, and let `r` be a real
order. There is a constant `C` with `‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖u‖_{H^{r,p}})` for every
smooth section `u`. -/
theorem exists_norm_besselPotentialOfContMDiffSection_le [CompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s)
    (r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u, ‖A.besselPotentialOfContMDiffSection s hp hp_top u‖ ≤
      C * (‖B.besselPotentialOfContMDiffSection t hp hp_top (D u)‖ +
        ‖A.besselPotentialOfContMDiffSection r hp hp_top u‖) := by
  obtain ⟨C, hC, hle⟩ := hDe.exists_norm_ofMemBesselPotential_le A B hp hp_top h r
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hDu : B.MemBesselPotential t p
      (BundleDistribution.differentialOperatorCLM hD
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F u)) := by
    rw [BundleDistribution.differentialOperatorCLM_ofSection]
    exact B.memBesselPotential_ofSection t hp hp_top (D u)
  have hB : B.besselPotentialOfContMDiffSection t hp hp_top (D u) = B.ofMemBesselPotential hDu :=
    B.besselPotentialToDistribution_injective (by simp)
  rw [hB, ← A.ofMemBesselPotential_eq_besselPotentialOfContMDiffSection s hp hp_top u
    (A.memBesselPotential_ofSection s hp hp_top u),
    ← A.ofMemBesselPotential_eq_besselPotentialOfContMDiffSection r hp hp_top u
      (A.memBesselPotential_ofSection r hp hp_top u)]
  exact hle _ _ _

/-- **Smoothness of solutions.** Let `1 < p < ∞` and let `M` be compact. An element `u` of
`H^{s,p}` for which `D u` is a smooth section `f`, with `D` elliptic, is a smooth section `v`, and
`D v = f`. -/
theorem exists_besselPotentialOfContMDiffSection_eq [CompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s)
    {u : A.besselPotentialSpace s p} {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hu : A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u =
      B.besselPotentialOfContMDiffSection t hp hp_top f) :
    ∃ v, A.besselPotentialOfContMDiffSection s hp hp_top v = u ∧ D v = f := by
  obtain ⟨v, hv, hDv⟩ := hDe.exists_eq_ofSection_of_differentialOperatorCLM_eq_ofSection
    (by simpa using congrArg (B.besselPotentialToDistribution t p) hu)
  exact ⟨v, A.besselPotentialToDistribution_injective (by simp [hv]), hDv⟩

/-- **Elliptic regularity on `H^{s,p}`.** Let `1 < p < ∞` and let `D` be elliptic of order at most
`m`. If `f ∈ H^{r,p}` and `D f` is the element `g` of `H^{t,p}`, then `f` is the element of
`H^{k,p}`, for `k = t + m`, whose image under `D` is `g`. -/
theorem exists_besselPotentialInclusion_eq_and_besselPotentialDifferentialOperatorCLM_eq
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {q k : ℝ}
    (h : q + m ≤ r) (hqt : q ≤ t) (hk : t + m = k) (hrk : r ≤ k)
    {f : A.besselPotentialSpace r p} {g : B.besselPotentialSpace t p}
    (hf : A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h f =
      B.besselPotentialInclusion hqt g) :
    ∃ u : A.besselPotentialSpace k p, A.besselPotentialInclusion hrk u = f ∧
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hk.le u = g := by
  have hdist := congrArg (B.besselPotentialToDistribution q p) hf
  rw [SquareChartPartition.besselPotentialToDistribution_besselPotentialInclusion,
    SquareChartPartition.besselPotentialToDistribution_besselPotentialDifferentialOperatorCLM]
    at hdist
  have hmem : A.MemBesselPotential k p (A.besselPotentialToDistribution r p f) :=
    hk ▸ hDe.memBesselPotential_of_differentialOperatorCLM A B hp hp_top
      (hdist ▸ B.memBesselPotential_besselPotentialToDistribution g)
  refine ⟨A.ofMemBesselPotential hmem, A.besselPotentialToDistribution_injective ?_,
    B.besselPotentialToDistribution_injective ?_⟩
  · rw [SquareChartPartition.besselPotentialToDistribution_besselPotentialInclusion,
      SquareChartPartition.besselPotentialToDistribution_ofMemBesselPotential]
  · rw [SquareChartPartition.besselPotentialToDistribution_besselPotentialDifferentialOperatorCLM,
      SquareChartPartition.besselPotentialToDistribution_ofMemBesselPotential, hdist]

/-- Smoothness of solutions in the form of the regularity hypothesis of the comparison lemmas in
`TauCeti/Analysis/Fredholm/Regularity.lean`: an element of `H^{s,p}` sent by `D` to a smooth
section is a smooth section. -/
private theorem forall_exists_besselPotentialOfContMDiffSection_eq [CompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s) :
    ∀ u f, A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u =
      B.besselPotentialOfContMDiffSection t hp hp_top f →
        ∃ v, A.besselPotentialOfContMDiffSection s hp hp_top v = u :=
  fun _ _ hu ↦ (hDe.exists_besselPotentialOfContMDiffSection_eq A B hp hp_top h hu).imp
    fun _ ↦ And.left

/-- **The elliptic estimate for the operator on `H^{s,p}`.** Let `1 < p < ∞`. For an elliptic
operator `D` of order at most `m` and `r ≤ s = t + m`,
`‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖u‖_{H^{r,p}})`. -/
theorem exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_add
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s)
    (hrs : r ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ u : A.besselPotentialSpace s p,
      ‖u‖ ≤ C * (‖A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u‖ +
        ‖A.besselPotentialInclusion hrs u‖) := by
  obtain ⟨C, hC, hle⟩ := hDe.exists_norm_ofMemBesselPotential_le A B hp hp_top h r
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hu := A.memBesselPotential_besselPotentialToDistribution u
  have hDu := hu.differentialOperatorCLM B hp hp_top hD h.le
  have hr := hu.of_le hrs
  have h₁ : A.ofMemBesselPotential hu = u := A.besselPotentialToDistribution_injective (by simp)
  have h₂ : B.ofMemBesselPotential hDu =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u :=
    B.besselPotentialToDistribution_injective (by simp)
  have h₃ : A.ofMemBesselPotential hr = A.besselPotentialInclusion hrs u :=
    A.besselPotentialToDistribution_injective (by simp)
  simpa only [h₁, h₂, h₃] using hle hu hDu hr

/-- An elliptic operator `H^{t + m,p}(V) → H^{t,p}(W)` satisfies an estimate whose error term is a
compact operator, by Rellich's theorem. -/
private theorem exists_compact_estimate (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    ∃ (C : ℝ) (K : A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace (s - 1) p),
      IsCompactOperator K ∧ ∀ u,
        ‖u‖ ≤ C * ‖A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u‖ + ‖K u‖ := by
  obtain ⟨C, -, hC⟩ := hDe.exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_add A B
    hp hp_top h (sub_one_lt s).le
  exact ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm
    (A.isCompactOperator_besselPotentialInclusion hp hp_top (sub_one_lt s)) hC

/-- **Closed range.** Let `1 < p < ∞`. An elliptic operator `D` of order at most `m` has closed
range as an operator `H^{t + m,p}(V) → H^{t,p}(W)`. -/
theorem isClosed_range_besselPotentialDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    IsClosed ((A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range :
      Set (B.besselPotentialSpace t p)) := by
  obtain ⟨_, _, hK, hbound⟩ := hDe.exists_compact_estimate A B hp hp_top h
  exact ContinuousLinearMap.isClosed_range_of_compact_estimate _ hK hbound

/-- **The kernel consists of smooth sections.** Let `1 < p < ∞`. The solutions of `D u = 0` in any
space `H^{s,p}`, for an elliptic operator `D`, are the smooth ones. -/
theorem ker_besselPotentialDifferentialOperatorCLM [CompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).ker =
      (LinearMap.ker D).map (A.besselPotentialOfContMDiffSection s hp hp_top) :=
  (LinearMap.map_ker_eq_ker_of_regularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).toLinearMap)
    (j := B.besselPotentialOfContMDiffSection t hp hp_top) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h)).symm

/-- **The elliptic estimate transverse to the kernel.** Let `1 < p < ∞`, let `D` be an elliptic
operator of order at most `m` and let `j` be a continuous linear map on `H^{s,p}`, `s = t + m`,
which is injective on the smooth solutions of `D v = 0`, for instance the pairings with a basis of
them. Then `‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖j u‖)`. -/
theorem exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_add_norm [CompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : A.besselPotentialSpace s p →L[ℝ] Z)
    (hj : ∀ v, D v = 0 → j (A.besselPotentialOfContMDiffSection s hp hp_top v) = 0 → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besselPotentialSpace s p,
      ‖u‖ ≤ C * (‖A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u‖ + ‖j u‖) := by
  obtain ⟨_, _, hK, hbound⟩ := hDe.exists_compact_estimate A B hp hp_top h
  refine ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate _ hK hbound ?_
  rw [hDe.ker_besselPotentialDifferentialOperatorCLM A B hp hp_top h.le, Submodule.disjoint_def]
  rintro _ ⟨v, hv, rfl⟩ hjv
  rw [hj v hv hjv, map_zero]

end Regularity

/-! ### The Fredholm property -/

section Fredholm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A complement of the smooth range is one of the range on `H^{s,p}`.** Let `1 < p < ∞`. If a
space `K` of smooth sections is a complement of the range of the elliptic operator `D` on smooth
sections, then its image is a complement of the range of `D : H^{t + m,p}(V) → H^{t,p}(W)`. The
space `K` is finite-dimensional, as the cokernel of `D` is. No measure or metric is involved. -/
theorem isCompl_range_besselPotentialDifferentialOperatorCLM_map (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s)
    {K : Submodule ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} (hK : IsCompl (LinearMap.range D) K) :
    IsCompl (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range
      (K.map (B.besselPotentialOfContMDiffSection t hp hp_top)) := by
  have := finiteDimensional_coker hD hDe
  exact ContinuousLinearMap.isCompl_range_map_of_regularity
    (T' := D) (i := A.besselPotentialOfContMDiffSection s hp hp_top)
    (hDe.isClosed_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (B.denseRange_besselPotentialOfContMDiffSection t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h.le) hK

/-- **Elliptic operators are Fredholm on the spaces `H^{s,p}`**, as operators
`H^{t + m,p}(V) → H^{t,p}(W)`, for `1 < p < ∞` and every real `t`. No measure, metric or formal
adjoint enters. -/
theorem isFredholm_besselPotentialDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).IsFredholm := by
  have := finiteDimensional_ker hD hDe
  have := finiteDimensional_coker hD hDe
  exact .of_regularity_of_isClosed_range (T' := D)
    (i := A.besselPotentialOfContMDiffSection s hp hp_top)
    (hDe.isClosed_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (B.denseRange_besselPotentialOfContMDiffSection t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h.le)

/-- The kernel of an elliptic operator on `H^{s,p}` has the dimension of its kernel on smooth
sections. -/
theorem finrank_ker_besselPotentialDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s) :
    Module.finrank ℝ (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).ker =
      Module.finrank ℝ (LinearMap.ker D) := by
  exact (LinearMap.kerEquivOfRegularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).toLinearMap)
    (fun u ↦ by simp) (A.besselPotentialOfContMDiffSection_injective s hp hp_top)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h)).finrank_eq.symm

/-- The range of an elliptic operator `D : H^{t + m,p}(V) → H^{t,p}(W)` and the smooth sections span
`H^{t,p}(W)`. -/
private theorem range_sup_range_besselPotentialOfContMDiffSection_eq_top
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range ⊔
      LinearMap.range (B.besselPotentialOfContMDiffSection t hp hp_top) = ⊤ := by
  have := finiteDimensional_coker hD hDe
  exact ContinuousLinearMap.range_sup_range_eq_top_of_isClosed_range (T' := D)
    (i := A.besselPotentialOfContMDiffSection s hp hp_top) (fun u ↦ by simp)
    (B.denseRange_besselPotentialOfContMDiffSection t hp hp_top)
    (hDe.isClosed_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h)

/-- The cokernel of an elliptic operator `D : H^{t + m,p}(V) → H^{t,p}(W)` has the dimension of its
cokernel on smooth sections. -/
theorem finrank_quotient_range_besselPotentialDifferentialOperatorCLM
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    Module.finrank ℝ (B.besselPotentialSpace t p ⧸
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range) =
      Module.finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ ⧸ LinearMap.range D) :=
  (LinearMap.cokerEquivOfRegularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).toLinearMap)
    (i := A.besselPotentialOfContMDiffSection s hp hp_top) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h.le)
    (range_sup_range_besselPotentialOfContMDiffSection_eq_top A B hDe hp hp_top h)).finrank_eq.symm

/-- **The index on `H^{s,p}` is the index on smooth sections.** Let `1 < p < ∞`. The index of an
elliptic operator `D : H^{t + m,p}(V) → H^{t,p}(W)` is the index
`dim ker D - dim (Γ(W) ⧸ D Γ(V))` of `D` acting on smooth sections (`LinearMap.index`). In
particular it depends neither on the order `t`, nor on the exponent `p`, nor on the chart
partitions. -/
theorem index_besselPotentialDifferentialOperatorCLM_eq_index (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).index = D.index := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    hDe.finrank_ker_besselPotentialDifferentialOperatorCLM A B hp hp_top h.le,
    hDe.finrank_quotient_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h]

/-- **Lower-order perturbations do not change the index.** Let `1 < p < ∞`. If `D` is elliptic of
order at most `m` and `D'` differs from `D` by an operator of order `k < m`, then `D'` and `D` have
the same index as operators `H^{t + m,p}(V) → H^{t,p}(W)`, since they differ by a compact
operator. -/
theorem index_besselPotentialDifferentialOperatorCLM_eq_of_sub_mem
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m) {k : ℕ}
    (hsub : D' - D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)
    (hk : k < m) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD' h.le).index =
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).index := by
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator
    (hDe.isFredholm_besselPotentialDifferentialOperatorCLM A B hp hp_top h)
    (A.isCompactOperator_besselPotentialDifferentialOperatorCLM_sub B hp hp_top hD hD' hsub h.le
      h.le (by rw [← h]; gcongr))
  rwa [add_sub_cancel] at hindex

/-- **Injectivity depends neither on the order nor on the exponent.** For `1 < p < ∞`, an elliptic
operator `D` is injective on `H^{s,p}` exactly when it is injective on smooth sections. -/
theorem injective_besselPotentialDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s) :
    Function.Injective (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h) ↔
      Function.Injective D :=
  LinearMap.injective_iff_of_regularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).toLinearMap)
    (fun u ↦ by simp) (A.besselPotentialOfContMDiffSection_injective s hp hp_top)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h)

/-- **Surjectivity depends neither on the order nor on the exponent.** For `1 < p < ∞`, an elliptic
operator `D` of order at most `m` is surjective as an operator `H^{t + m,p}(V) → H^{t,p}(W)` exactly
when it is surjective on smooth sections. -/
theorem surjective_besselPotentialDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    Function.Surjective (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le) ↔
      Function.Surjective D :=
  LinearMap.surjective_iff_of_regularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).toLinearMap)
    (i := A.besselPotentialOfContMDiffSection s hp hp_top) (fun u ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h.le)
    (range_sup_range_besselPotentialOfContMDiffSection_eq_top A B hDe hp hp_top h)

/-- **Invertibility depends neither on the order nor on the exponent.** For `1 < p < ∞`, an elliptic
operator `D` of order at most `m` is bijective as an operator `H^{t + m,p}(V) → H^{t,p}(W)` exactly
when it is bijective on smooth sections. -/
theorem bijective_besselPotentialDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    Function.Bijective (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le) ↔
      Function.Bijective D :=
  LinearMap.bijective_iff_of_regularity
    (f := (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).toLinearMap)
    (fun u ↦ by simp) (A.besselPotentialOfContMDiffSection_injective s hp hp_top)
    (B.besselPotentialOfContMDiffSection_injective t hp hp_top)
    (forall_exists_besselPotentialOfContMDiffSection_eq A B hDe hp hp_top h.le)
    (range_sup_range_besselPotentialOfContMDiffSection_eq_top A B hDe hp hp_top h)

end Fredholm

/-! ### The Fredholm alternative -/

section FredholmAlternative

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {m : ℕ}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Fredholm alternative on `H^{s,p}`.** On a compact manifold with a finite measure `μ`
having a smooth positive density, let `D : Γ(V) → Γ(W)` be an elliptic differential operator of
order at most `m` between bundles with smooth Riemannian metrics, and `D'` a formal adjoint of `D`.
Then `H^{t,p}(W) = D H^{t + m,p}(V) ⊕ ker D'` for `1 < p < ∞` and every real `t`, where `ker D'`
consists of smooth sections. On smooth sections this is
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`. -/
theorem isCompl_range_besselPotentialDifferentialOperatorCLM
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    IsCompl (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range
      ((LinearMap.ker D').map (B.besselPotentialOfContMDiffSection t hp hp_top)) :=
  hDe.isCompl_range_besselPotentialDifferentialOperatorCLM_map A B hp hp_top h
    (isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD')

/-- **The index of an elliptic operator on `H^{s,p}`** is `dim ker D - dim ker D'`, for the kernels
on smooth sections and a formal adjoint `D'` of `D`. -/
theorem index_besselPotentialDifferentialOperatorCLM
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).index =
      (Module.finrank ℝ (LinearMap.ker D) : ℤ) - Module.finrank ℝ (LinearMap.ker D') :=
  (hDe.index_besselPotentialDifferentialOperatorCLM_eq_index A B hp hp_top h).trans
    (index_eq_finrank_sub_of_isFormalAdjoint hμ hD hDe hDD')

end FredholmAlternative

end TauCeti.IsSectionElliptic
