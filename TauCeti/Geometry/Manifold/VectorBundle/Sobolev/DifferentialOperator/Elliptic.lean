/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Algebra.Module.LinearMap.Index.Bijective
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Elliptic
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential
import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Elliptic differential operators on the Sobolev spaces of distributional sections

Let `M` be a compact manifold modelled on `ℝⁿ`, `V` and `W` smooth real vector bundles of finite
rank over `M`, and `D : Γ(V) → Γ(W)` an elliptic differential operator of order at most `m`
(`TauCeti.IsSectionElliptic`). It acts on the Sobolev spaces of distributional sections as a bounded
operator `D : H^s(V) → H^t(W)` for all real orders with `t + m ≤ s`
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`). This file develops its elliptic
theory on this scale.

**Regularity.** If `D T` is `H^t` then `T` is `H^(t + m)`
(`TauCeti.IsSectionElliptic.memSobolev_of_differentialOperatorCLM`), and a solution `u ∈ H^s` of
`D u = f` with `f` smooth is smooth (`TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq`). In
particular the kernel of `D` on `H^s` is its kernel on smooth sections. Regularity also gives the
elliptic estimate `‖u‖_{H^s} ≤ C (‖D u‖_{H^t} + ‖u‖_{H^r})`, for `s = t + m` and any `r ≤ s`: it
identifies the range of the injection `u ↦ (D u, u)` into `H^t × H^r` with the closed subspace of
the pairs `(f, v)` with `D v = f`. By Rellich's theorem the range of `D` is then closed.

**The Fredholm property.** On a compact manifold `D : H^(t + m)(V) → H^t(W)` is Fredholm
(`TauCeti.IsSectionElliptic.isFredholm_sobolevDifferentialOperatorCLM`), with no measure, metric or
formal adjoint involved. Its kernel consists of smooth sections, and the cokernel of `D` on smooth
sections is finite-dimensional (`TauCeti.IsSectionElliptic.finiteDimensional_coker`). The image in
`H^t(W)` of a finite-dimensional complement of the smooth range, plus the range of `D`, is closed
and contains the smooth sections, which are dense, so it is all of `H^t(W)`. So the index of `D` on
Sobolev spaces is its index `dim ker D - dim (Γ(W) ⧸ D Γ(V))` on smooth sections
(`TauCeti.IsSectionElliptic.index_sobolevDifferentialOperatorCLM_eq_index`).

**The Fredholm alternative.** Let `μ` be a finite measure on `M` with a smooth positive density and
`D'` a formal adjoint of `D` for `μ` and smooth Riemannian metrics on `V` and `W`. Then

`H^t(W) = D H^(t + m)(V) ⊕ ker D'`

for every real `t`, where `ker D'` is the finite-dimensional space of smooth solutions of `D' f = 0`
(`TauCeti.IsSectionElliptic.isCompl_range_sobolevDifferentialOperatorCLM`). The two summands meet
trivially by regularity and the Fredholm alternative on smooth sections, and their sum is closed and
contains the smooth sections, which are dense. Hence the index of `D` is `dim ker D - dim ker D'`
at every order.

**Splittings by operators that need not be elliptic.** Let `D : Γ(V) → Γ(W)` and `D' : Γ(W) → Γ(V)`
be formal adjoints of each other such that only `D' ∘ D` is elliptic, for instance a connection `∇`
and its formal adjoint `∇*`. Then `H^s(W)` is the topological direct sum

`H^s(W) = D H^r(V) ⊕ ker (D' : H^s(W) → H^t(V))`,

where `r = t + k` for the order `k` of `D' ∘ D`
(`IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_isFormalAdjoint`), and
the same holds on smooth sections (`TauCeti.IsSectionElliptic.isCompl_range_ker_of_disjoint`). Both
summands are infinite-dimensional in general. The point is that `D' w` lies in the
closed range of `D' ∘ D` for every `w`: this holds for smooth `w` by the Fredholm alternative for
`D' ∘ D` and linear algebra (`LinearMap.range_le_range_comp_of_codisjoint`), and extends by
density. The metric on `W` only enters through the disjointness of the
range of `D` from the kernel of `D'` and of the range of `D'` from the kernel of `D`, so the
splitting is stated first under these hypotheses
(`TauCeti.IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint`).

The realizations of a real elliptic operator on another scale of real Sobolev spaces, the fixed
points of conjugation in complex ones, are studied in
`TauCeti/Analysis/Pseudodifferential/Manifold/VectorBundle/Elliptic/Real/Realization.lean`.

## Main results

* `TauCeti.IsSectionElliptic.memSobolev_of_differentialOperatorCLM`,
  `TauCeti.IsSectionElliptic.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq`,
  `TauCeti.IsSectionElliptic.exists_eq_ofSection_of_differentialOperatorCLM_eq_ofSection`,
  `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq`: elliptic regularity.
* `TauCeti.IsSectionElliptic.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add`: the
  elliptic estimate.
* `TauCeti.IsSectionElliptic.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add_norm`: the
  elliptic estimate with an error term that only has to be injective on the kernel.
* `TauCeti.IsSectionElliptic.injective_sobolevDifferentialOperatorCLM_iff`,
  `TauCeti.IsSectionElliptic.surjective_sobolevDifferentialOperatorCLM_iff`,
  `TauCeti.IsSectionElliptic.bijective_sobolevDifferentialOperatorCLM_iff`: an elliptic operator is
  injective, surjective or bijective on Sobolev spaces exactly when it is on smooth sections.
* `TauCeti.IsSectionElliptic.exists_antilipschitzWith_sobolevDifferentialOperatorCLM`: an elliptic
  operator which is injective on smooth sections is bounded below on Sobolev spaces.
* `TauCeti.IsSectionElliptic.sobolevDifferentialOperatorCLM_mem_range_of_range_le`: an inclusion
  of ranges on smooth sections, into the range of an elliptic operator, persists on Sobolev spaces.
* `TauCeti.IsSectionElliptic.isCompl_range_sobolevDifferentialOperatorCLM_map`: a complement of
  the range of `D` on smooth sections is one on Sobolev spaces.
* `TauCeti.IsSectionElliptic.finrank_ker_sobolevDifferentialOperatorCLM`,
  `TauCeti.IsSectionElliptic.finrank_quotient_range_sobolevDifferentialOperatorCLM`: the kernel and
  the cokernel have the same dimensions on Sobolev spaces as on smooth sections.
* `TauCeti.IsSectionElliptic.isCompl_range_sobolevDifferentialOperatorCLM`: the Fredholm alternative
  on Sobolev spaces.
* `TauCeti.IsSectionElliptic.isFredholm_sobolevDifferentialOperatorCLM`: elliptic operators are
  Fredholm on Sobolev spaces.
* `TauCeti.IsSectionElliptic.index_sobolevDifferentialOperatorCLM_eq_of_sub_mem`: lower-order
  perturbations do not change their index.
* `TauCeti.IsSectionElliptic.index_sobolevDifferentialOperatorCLM_eq_index`: their index is the
  index of `D` on smooth sections.
* `TauCeti.IsSectionElliptic.index_sobolevDifferentialOperatorCLM`: their index is
  `dim ker D - dim ker D'`.
* `TauCeti.IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint`,
  `IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_isFormalAdjoint`: the
  splitting `H^s(W) = D H^r(V) ⊕ ker D'` when `D' ∘ D` is elliptic.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic regularity and the Fredholm property on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff CompactConvergenceCLM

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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {r s t : ℝ}

/-- **Elliptic regularity for distributional sections.** If `D` is an elliptic differential
operator of order at most `m` and `D T` is `H^t`, then the distributional section `T` is
`H^(t + m)`. -/
theorem memSobolev_of_differentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    {T : BundleDistribution I₀ M F V}
    (hT : B.MemSobolev t (BundleDistribution.differentialOperatorCLM hD T)) :
    A.MemSobolev (t + m) T := by
  rw [SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt] at hT ⊢
  rw [BundleDistribution.differentialOperatorCLM_def] at hT
  exact fun x ↦ (isSectionElliptic_iff.1 hDe.densityTranspose
    x).isLocallySobolevAt_of_localOperatorDualCLM _ (hT x)

/-- **Smoothness of distributional solutions.** If `D` is an elliptic differential operator and the
image `D T` of a distributional section `T` is a smooth section `f`, then `T` is a smooth section
`v`, and `D v = f`: `D T` is `H^q` near every point for every `q`, hence so is `T`. -/
theorem exists_eq_ofSection_of_differentialOperatorCLM_eq_ofSection
    (hDe : IsSectionElliptic ⟨D, hD⟩) {T : BundleDistribution I₀ M F V} {f : Cₛ^∞⟮I₀; G, W⟯}
    (hT : BundleDistribution.differentialOperatorCLM hD T = BundleDistribution.ofSection I₀ G f) :
    ∃ v : Cₛ^∞⟮I₀; F, V⟯, T = BundleDistribution.ofSection I₀ F v ∧ D v = f := by
  have hf (y : M) (q : ℝ) :
      BundleTest.IsLocallySobolevAt q (BundleDistribution.differentialOperatorCLM hD T) y := by
    have hy : y ∉ BundleTest.singularSupport I₀ (BundleDistribution.ofSection I₀ G f) := by
      simp [BundleDistribution.singularSupport_ofSection_eq_empty f.contMDiff]
    exact (BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.1
      (hT ▸ hy)).self_of_nhds q
  obtain ⟨v, rfl⟩ := BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection.1 <|
    eq_empty_iff_forall_notMem.2 fun x ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        .of_forall fun y q ↦ by
          have := (isSectionElliptic_iff.1 hDe.densityTranspose
            y).isLocallySobolevAt_of_localOperatorDualCLM _
              (BundleDistribution.differentialOperatorCLM_def hD ▸ hf y (q - m))
          rwa [sub_add_cancel] at this
  refine ⟨v, rfl, ContMDiffSection.ext fun x ↦ congrFun
    (BundleDistribution.ofSection_injective_of_continuous (I := I₀) (D v).contMDiff.continuous
      f.contMDiff.continuous ?_) x⟩
  rw [← BundleDistribution.differentialOperatorCLM_ofSection hD, hT]

/-- **Smoothness of solutions.** An element `u` of a Sobolev space for which `D u` is a smooth
section `f`, with `D` elliptic, is a smooth section, and it solves `D v = f`. -/
theorem exists_ofContMDiffSection_eq (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m ≤ s)
    {u : A.sobolevSpace s} {f : Cₛ^∞⟮I₀; G, W⟯}
    (hu : A.sobolevDifferentialOperatorCLM B hD h u = B.ofContMDiffSection t f) :
    ∃ v, A.ofContMDiffSection s v = u ∧ D v = f := by
  obtain ⟨v, hv, hDv⟩ := hDe.exists_eq_ofSection_of_differentialOperatorCLM_eq_ofSection
    (by simpa using congrArg (B.toDistribution t) hu)
  exact ⟨v, A.toDistribution_injective s (by simp [hv]), hDv⟩

/-- Smoothness of solutions in the form of the regularity hypothesis of the comparison lemmas in
`TauCeti/Analysis/Fredholm/Regularity.lean`: an element of `H^s` sent by `D` to a smooth section is
a smooth section. -/
private theorem forall_exists_ofContMDiffSection_eq (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m ≤ s) :
    ∀ u f, A.sobolevDifferentialOperatorCLM B hD h u = B.ofContMDiffSection t f →
      ∃ v, A.ofContMDiffSection s v = u :=
  fun _ _ hu ↦ (hDe.exists_ofContMDiffSection_eq A B h hu).imp fun _ ↦ And.left

/-- **Elliptic regularity on Sobolev spaces.** Let `D` be elliptic of order at most `m`. If
`f ∈ H^r` and `D f` is the element `g` of `H^t`, then `f` is the element of `H^k`, for
`k = t + m`, whose image under `D` is `g`. -/
theorem exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq (hDe : IsSectionElliptic ⟨D, hD⟩)
    {q k : ℝ} (h : q + m ≤ r) (hqt : q ≤ t) (hk : t + m = k) (hrk : r ≤ k)
    {f : A.sobolevSpace r} {g : B.sobolevSpace t}
    (hf : A.sobolevDifferentialOperatorCLM B hD h f = B.inclusion hqt g) :
    ∃ u : A.sobolevSpace k, A.inclusion hrk u = f ∧
      A.sobolevDifferentialOperatorCLM B hD hk.le u = g := by
  have hdist := congrArg (B.toDistribution q) hf
  rw [SquareChartPartition.toDistribution_inclusion,
    SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM] at hdist
  have hmem : A.MemSobolev k (A.toDistribution r f) :=
    hk ▸ hDe.memSobolev_of_differentialOperatorCLM A B (hdist ▸ B.memSobolev_toDistribution t g)
  refine ⟨A.ofMemSobolev k hmem, A.toDistribution_injective r ?_, B.toDistribution_injective t ?_⟩
  · rw [SquareChartPartition.toDistribution_inclusion,
      SquareChartPartition.toDistribution_ofMemSobolev]
  · rw [SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM,
      SquareChartPartition.toDistribution_ofMemSobolev, hdist]

/-- **The kernel consists of smooth sections.** The solutions of `D u = 0` in any Sobolev space, for
an elliptic operator `D`, are the smooth ones. -/
theorem ker_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m ≤ s) :
    (A.sobolevDifferentialOperatorCLM B hD h).ker =
      (LinearMap.ker D).map (A.ofContMDiffSection s) := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hv0⟩ := hDe.exists_ofContMDiffSection_eq A B h (f := 0) (by simpa using hu)
    exact ⟨v, hv0, hv⟩
  · rintro ⟨v, hv, rfl⟩
    simp [hv]

/-- **Smoothness of the kernel when `D' ∘ D` is elliptic.** If `D' ∘ D` is elliptic for some
differential operator `D'`, then the solutions of `D u = 0` in any Sobolev space are the smooth
ones, although `D` need not be elliptic. -/
theorem ker_sobolevDifferentialOperatorCLM_of_comp
    {D' : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯} {m' k : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩) (h : t + m ≤ s) :
    (A.sobolevDifferentialOperatorCLM B hD h).ker =
      (LinearMap.ker D).map (A.ofContMDiffSection s) := by
  -- `D' D` maps `H^s` to `H^q` for `q` small enough.
  set q : ℝ := min (t - m') (s - k)
  have hq : q + m' ≤ t := le_sub_iff_add_le.1 (min_le_left _ _)
  have hqk : q + k ≤ s := le_sub_iff_add_le.1 (min_le_right _ _)
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hLu : A.sobolevDifferentialOperatorCLM A hL hqk u = A.ofContMDiffSection q 0 := by
      rw [← A.sobolevDifferentialOperatorCLM_comp B A hD' hD hL hq h hqk,
        ContinuousLinearMap.comp_apply, hu, map_zero, map_zero]
    obtain ⟨v, rfl, -⟩ := hLe.exists_ofContMDiffSection_eq A A hqk hLu
    exact ⟨v, B.ofContMDiffSection_injective t (by simpa using hu), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    simp [hv]

/-- **The elliptic estimate.** For an elliptic operator `D` of order at most `m` and
`r ≤ s = t + m`, `‖u‖_{H^s} ≤ C (‖D u‖_{H^t} + ‖u‖_{H^r})`. -/
theorem exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) (hrs : r ≤ s) :
    ∃ C : ℝ, ∀ u : A.sobolevSpace s,
      ‖u‖ ≤ C * (‖A.sobolevDifferentialOperatorCLM B hD h.le u‖ + ‖A.inclusion hrs u‖) := by
  set L := A.sobolevDifferentialOperatorCLM B hD h.le
  have hrt : r - m ≤ t := by linarith
  -- By regularity the graph-type map `u ↦ (D u, u)` into `H^t × H^r` has range the closed set of
  -- the pairs `(f, v)` with `D v = f` in `H^(r - m)`.
  have hinj : Function.Injective (L.prod (A.inclusion hrs)) := fun u v huv ↦
    A.inclusion_injective hrs (congrArg Prod.snd huv)
  have hrange : range (L.prod (A.inclusion hrs)) = {p | B.inclusion hrt p.1 =
      A.sobolevDifferentialOperatorCLM B hD (sub_add_cancel r (m : ℝ)).le p.2} := by
    ext ⟨f, v⟩
    refine ⟨?_, fun hfv ↦ ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      simp [L, SquareChartPartition.inclusion_sobolevDifferentialOperatorCLM,
        SquareChartPartition.sobolevDifferentialOperatorCLM_inclusion]
    · have hT : B.toDistribution t f =
          BundleDistribution.differentialOperatorCLM hD (A.toDistribution r v) := by
        simpa using congrArg (B.toDistribution (r - m)) hfv
      have hv := hDe.memSobolev_of_differentialOperatorCLM A B
        (hT ▸ B.memSobolev_toDistribution t f)
      rw [h] at hv
      refine ⟨A.ofMemSobolev s hv, Prod.ext (B.toDistribution_injective t ?_)
        (A.toDistribution_injective r ?_)⟩ <;> simp [L, hT]
  obtain ⟨K, hK⟩ := (L.prod (A.inclusion hrs)).antilipschitz_of_injective_of_isClosed_range hinj
    (hrange ▸ isClosed_eq ((B.inclusion hrt).continuous.comp continuous_fst)
      ((A.sobolevDifferentialOperatorCLM B hD _).continuous.comp continuous_snd))
  refine ⟨K, fun u ↦ ?_⟩
  refine (ContinuousLinearMap.bound_of_antilipschitz _ hK u).trans ?_
  gcongr
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **Closed range.** An elliptic operator `D` of order at most `m` has closed range as an operator
`H^(t + m) → H^t`. -/
theorem isClosed_range_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) :
    IsClosed ((A.sobolevDifferentialOperatorCLM B hD h.le).range : Set (B.sobolevSpace t)) := by
  obtain ⟨C, hC⟩ :=
    hDe.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add A B h (sub_one_lt s).le
  obtain ⟨C', K, hK, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm
    (A.isCompactOperator_inclusion (sub_one_lt s)) hC
  exact ContinuousLinearMap.isClosed_range_of_compact_estimate _ hK hbound

/-- **The elliptic estimate transverse to the kernel.** Let `D` be an elliptic operator of order at
most `m` and let `j` be a continuous linear map on `H^s`, `s = t + m`, which is injective on the
smooth solutions of `D v = 0`, for instance the pairings with a basis of them. Then
`‖u‖_{H^s} ≤ C (‖D u‖_{H^t} + ‖j u‖)`. -/
theorem exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add_norm
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (j : A.sobolevSpace s →L[ℝ] Z)
    (hj : ∀ v, D v = 0 → j (A.ofContMDiffSection s v) = 0 → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.sobolevSpace s,
      ‖u‖ ≤ C * (‖A.sobolevDifferentialOperatorCLM B hD h.le u‖ + ‖j u‖) := by
  obtain ⟨C, hC⟩ :=
    hDe.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add A B h (sub_one_lt s).le
  obtain ⟨C', K, hK, hbound⟩ := ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm
    (A.isCompactOperator_inclusion (sub_one_lt s)) hC
  refine ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate _ hK hbound ?_
  rw [hDe.ker_sobolevDifferentialOperatorCLM A B h.le, Submodule.disjoint_def]
  rintro _ ⟨v, hv, rfl⟩ hjv
  rw [hj v hv hjv, map_zero]

/-- **Injectivity does not depend on the Sobolev order.** An elliptic operator `D` is injective on
`H^s` exactly when it is injective on smooth sections. -/
theorem injective_sobolevDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m ≤ s) :
    Function.Injective (A.sobolevDifferentialOperatorCLM B hD h) ↔ Function.Injective D :=
  LinearMap.injective_iff_of_regularity
    (f := (A.sobolevDifferentialOperatorCLM B hD h).toLinearMap) (fun u ↦ by simp)
    (A.ofContMDiffSection_injective s) (B.ofContMDiffSection_injective t)
    (forall_exists_ofContMDiffSection_eq A B hDe h)

/-- **Injective elliptic operators are bounded below.** An elliptic operator `D` of order at most
`m` which is injective on smooth sections is bounded below as an operator `H^(t + m) → H^t`: it is
injective on Sobolev spaces, and its range is closed. -/
theorem exists_antilipschitzWith_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) (hinj : Function.Injective D) :
    ∃ K, AntilipschitzWith K (A.sobolevDifferentialOperatorCLM B hD h.le) :=
  ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _
    ((hDe.injective_sobolevDifferentialOperatorCLM_iff A B h.le).2 hinj)
    (hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h)

/-- **Ranges contained in an elliptic range.** Let `D` be elliptic of order at most `m` and let `R`
be a differential operator of order at most `k` into the same bundle. If the range of `R` on smooth
sections is contained in that of `D`, then the same holds on Sobolev spaces: `R` maps `H^q` into the
range of `D : H^(t + m) → H^t`, for `t + k ≤ q`. The range of `D` is closed, and smooth sections are
dense. -/
theorem sobolevDifferentialOperatorCLM_mem_range_of_range_le (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) {ι' G' : Type*} [Fintype ι'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [FiniteDimensional ℝ G'] {U : M → Type*} [TopologicalSpace (TotalSpace G' U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle G' U] [VectorBundle ℝ G' U] [ContMDiffVectorBundle ∞ G' U I₀]
    (C : SquareChartPartition ι' I₀ (G' →L[ℝ] ℝ) (fun x ↦ U x →L[ℝ] DensityBundle I₀ M x))
    {R : Cₛ^∞⟮I₀; G', U⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯} {k : ℕ}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G', U⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hRD : LinearMap.range R ≤ LinearMap.range D) {q : ℝ} (hk : t + k ≤ q) (w : C.sobolevSpace q) :
    C.sobolevDifferentialOperatorCLM B hR hk w ∈
      (A.sobolevDifferentialOperatorCLM B hD h.le).range := by
  refine (C.denseRange_ofContMDiffSection q).induction_on
    (p := fun w ↦ C.sobolevDifferentialOperatorCLM B hR hk w ∈
      (A.sobolevDifferentialOperatorCLM B hD h.le).range) w
    ((hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h).preimage
      (C.sobolevDifferentialOperatorCLM B hR hk).continuous) fun f ↦ ?_
  obtain ⟨v, hv⟩ := hRD ⟨f, rfl⟩
  exact ⟨A.ofContMDiffSection s v, by simp [hv]⟩

end Regularity

/-! ### The Fredholm property -/

section Fredholm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {s t : ℝ}

/-- **A complement of the smooth range is one of the Sobolev range.** If a space `K` of smooth
sections is a complement of the range of the elliptic operator `D` on smooth sections, then its
image is a complement of the range of `D : H^(t + m)(V) → H^t(W)`. The space `K` is
finite-dimensional, as the cokernel of `D` is. No measure or metric is involved. -/
theorem isCompl_range_sobolevDifferentialOperatorCLM_map
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) {K : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯}
    (hK : IsCompl (LinearMap.range D) K) :
    IsCompl (A.sobolevDifferentialOperatorCLM B hD h.le).range
      (K.map (B.ofContMDiffSection t)) := by
  have := finiteDimensional_coker hD hDe
  exact ContinuousLinearMap.isCompl_range_map_of_regularity (T' := D) (i := A.ofContMDiffSection s)
    (hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h) (fun u ↦ by simp)
    (B.ofContMDiffSection_injective t) (B.denseRange_ofContMDiffSection t)
    (forall_exists_ofContMDiffSection_eq A B hDe h.le) hK

omit [CompactSpace M] in
/-- The range of an elliptic operator `D : H^(t + m)(V) → H^t(W)` and the smooth sections span
`H^t(W)`. -/
private theorem range_sup_range_ofContMDiffSection_eq_top [SigmaCompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) :
    (A.sobolevDifferentialOperatorCLM B hD h.le).range ⊔
      LinearMap.range (B.ofContMDiffSection t) = ⊤ := by
  -- `M` is compact, being covered by the compact supports of the finitely many cutoffs of `A`.
  have := A.compactSpace
  have := finiteDimensional_coker hD hDe
  exact ContinuousLinearMap.range_sup_range_eq_top_of_isClosed_range (T' := D)
    (i := A.ofContMDiffSection s) (fun u ↦ by simp) (B.denseRange_ofContMDiffSection t)
    (hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h)

omit [CompactSpace M] in
/-- **Surjectivity does not depend on the Sobolev order.** An elliptic operator `D` of order at most
`m` is surjective as an operator `H^(t + m) → H^t` exactly when it is surjective on smooth
sections. -/
theorem surjective_sobolevDifferentialOperatorCLM_iff [SigmaCompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) :
    Function.Surjective (A.sobolevDifferentialOperatorCLM B hD h.le) ↔ Function.Surjective D :=
  LinearMap.surjective_iff_of_regularity
    (f := (A.sobolevDifferentialOperatorCLM B hD h.le).toLinearMap)
    (i := A.ofContMDiffSection s) (fun u ↦ by simp) (B.ofContMDiffSection_injective t)
    (forall_exists_ofContMDiffSection_eq A B hDe h.le)
    (range_sup_range_ofContMDiffSection_eq_top A B hDe h)

omit [CompactSpace M] in
/-- **Invertibility does not depend on the Sobolev order.** An elliptic operator `D` of order at
most `m` is bijective as an operator `H^(t + m) → H^t` exactly when it is bijective on smooth
sections. -/
theorem bijective_sobolevDifferentialOperatorCLM_iff [SigmaCompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) :
    Function.Bijective (A.sobolevDifferentialOperatorCLM B hD h.le) ↔ Function.Bijective D :=
  LinearMap.bijective_iff_of_regularity
    (f := (A.sobolevDifferentialOperatorCLM B hD h.le).toLinearMap) (fun u ↦ by simp)
    (A.ofContMDiffSection_injective s) (B.ofContMDiffSection_injective t)
    (forall_exists_ofContMDiffSection_eq A B hDe h.le)
    (range_sup_range_ofContMDiffSection_eq_top A B hDe h)

/-- The kernel of an elliptic operator on Sobolev spaces has the dimension of its kernel on smooth
sections. -/
theorem finrank_ker_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m ≤ s) :
    Module.finrank ℝ (A.sobolevDifferentialOperatorCLM B hD h).ker =
      Module.finrank ℝ (LinearMap.ker D) := by
  rw [hDe.ker_sobolevDifferentialOperatorCLM]
  exact (Submodule.equivMapOfInjective _ (A.ofContMDiffSection_injective s) _).finrank_eq.symm

/-- The cokernel of an elliptic operator `D : H^(t + m)(V) → H^t(W)` on Sobolev spaces has the
dimension of its cokernel on smooth sections. -/
theorem finrank_quotient_range_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) :
    Module.finrank ℝ (B.sobolevSpace t ⧸ (A.sobolevDifferentialOperatorCLM B hD h.le).range) =
      Module.finrank ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) := by
  obtain ⟨K, hK⟩ := (LinearMap.range D).exists_isCompl
  rw [(Submodule.quotientEquivOfIsCompl _ _
      (hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h hK)).finrank_eq,
    (Submodule.quotientEquivOfIsCompl _ _ hK).finrank_eq]
  exact (Submodule.equivMapOfInjective _ (B.ofContMDiffSection_injective t) _).finrank_eq.symm

/-- **Elliptic operators are Fredholm on Sobolev spaces**, as operators `H^(t + m)(V) → H^t(W)`.
No measure, metric or formal adjoint enters: the kernel consists of smooth sections, and a
finite-dimensional complement of the range of `D` on smooth sections
(`TauCeti.IsSectionElliptic.finiteDimensional_coker`) spans `H^t(W)` together with the range of
`D` on `H^(t + m)(V)`. -/
theorem isFredholm_sobolevDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h : t + m = s) :
    (A.sobolevDifferentialOperatorCLM B hD h.le).IsFredholm := by
  have := finiteDimensional_ker hD hDe
  have := finiteDimensional_coker hD hDe
  exact .of_regularity_of_isClosed_range (T' := D) (i := A.ofContMDiffSection s)
    (hDe.isClosed_range_sobolevDifferentialOperatorCLM A B h) (fun u ↦ by simp)
    (B.ofContMDiffSection_injective t)
    (B.denseRange_ofContMDiffSection t)
    (forall_exists_ofContMDiffSection_eq A B hDe h.le)

/-- **Lower-order perturbations do not change the index.** If `D` is elliptic of order at most `m`
and `D'` differs from `D` by an operator of order `k < m`, then `D'` and `D` have the same index as
operators `H^(t + m)(V) → H^t(W)`, since they differ by a compact operator. -/
theorem index_sobolevDifferentialOperatorCLM_eq_of_sub_mem (hDe : IsSectionElliptic ⟨D, hD⟩)
    {D' : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m) {k : ℕ}
    (hsub : D' - D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hk : k < m) (h : t + m = s) :
    (A.sobolevDifferentialOperatorCLM B hD' h.le).index =
      (A.sobolevDifferentialOperatorCLM B hD h.le).index := by
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator
    (hDe.isFredholm_sobolevDifferentialOperatorCLM A B h)
    (A.isCompactOperator_sobolevDifferentialOperatorCLM_sub B hD hD' hsub h.le h.le
      (by rw [← h]; gcongr))
  rwa [add_sub_cancel] at hindex

omit [CompactSpace M] in
/-- **The index on Sobolev spaces is the index on smooth sections.** The index of an elliptic
operator `D : H^(t + m)(V) → H^t(W)` is the index `dim ker D - dim (Γ(W) ⧸ D Γ(V))` of `D` acting
on smooth sections (`LinearMap.index`). No measure or metric is involved. In particular it does not
depend on the order `t` or on the chart partitions. -/
theorem index_sobolevDifferentialOperatorCLM_eq_index [SigmaCompactSpace M]
    (hDe : IsSectionElliptic ⟨D, hD⟩) (h : t + m = s) :
    (A.sobolevDifferentialOperatorCLM B hD h.le).index = D.index := by
  -- `M` is compact, being covered by the compact supports of the finitely many cutoffs of `A`.
  have := A.compactSpace
  rw [ContinuousLinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    hDe.finrank_ker_sobolevDifferentialOperatorCLM A B h.le,
    hDe.finrank_quotient_range_sobolevDifferentialOperatorCLM A B h]

end Fredholm

/-! ### The Fredholm alternative -/

section FredholmAlternative

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  {s t : ℝ}

/-- **The Fredholm alternative on Sobolev spaces.** On a compact manifold with a finite measure `μ`
having a smooth positive density, let `D : Γ(V) → Γ(W)` be an elliptic differential operator of
order at most `m` between bundles with smooth Riemannian metrics, and `D'` a formal adjoint of `D`.
Then `H^t(W) = D H^(t + m)(V) ⊕ ker D'` for every real `t`, where `ker D'` consists of smooth
sections. On smooth sections this is
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`. -/
theorem isCompl_range_sobolevDifferentialOperatorCLM
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (h : t + m = s) :
    IsCompl (A.sobolevDifferentialOperatorCLM B hD h.le).range
      ((LinearMap.ker D').map (B.ofContMDiffSection t)) :=
  hDe.isCompl_range_sobolevDifferentialOperatorCLM_map A B h
    (isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD')

/-- **The index of an elliptic operator on Sobolev spaces** is `dim ker D - dim ker D'`, for the
kernels on smooth sections. In particular it does not depend on the order `t`. -/
theorem index_sobolevDifferentialOperatorCLM
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (h : t + m = s) :
    (A.sobolevDifferentialOperatorCLM B hD h.le).index =
      (Module.finrank ℝ (LinearMap.ker D) : ℤ) - Module.finrank ℝ (LinearMap.ker D') :=
  (hDe.index_sobolevDifferentialOperatorCLM_eq_index A B h).trans
    (index_eq_finrank_sub_of_isFormalAdjoint hμ hD hDe hDD')

end FredholmAlternative

/-! ### Splittings by operators `D` with `D' ∘ D` elliptic -/

section Splitting

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m m' k : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {r s t : ℝ}

/-- **The splitting `H^s(W) = D H^r(V) ⊕ ker D'`.** Let `D : Γ(V) → Γ(W)` and `D' : Γ(W) → Γ(V)` be
differential operators such that `D' ∘ D` is elliptic of order at most `k` and formally
self-adjoint. If the range of `D` meets the kernel of `D'` trivially and the range of `D'` meets the
kernel of `D` trivially, on smooth sections, then `H^s(W)` is the topological direct sum of the
range of `D` on `H^r(V)` and the kernel of `D' : H^s(W) → H^t(V)`, for `r = t + k`. The disjointness
hypotheses hold when `D'` is a formal adjoint of `D`
(`IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_isFormalAdjoint`). -/
theorem isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hLL : (D' ∘ₗ D).IsFormalAdjoint (D' ∘ₗ D) μ)
    (hDk : Disjoint (LinearMap.range D) (LinearMap.ker D'))
    (hD'k : Disjoint (LinearMap.range D') (LinearMap.ker D))
    (hr : s + m ≤ r) (ht : t + m' ≤ s) (h : t + k = r) :
    (A.sobolevDifferentialOperatorCLM B hD hr).range.IsTopCompl
      (B.sobolevDifferentialOperatorCLM A hD' ht).ker := by
  set S := A.sobolevDifferentialOperatorCLM B hD hr
  set S' := B.sobolevDifferentialOperatorCLM A hD' ht
  have hcomp : S'.comp S = A.sobolevDifferentialOperatorCLM A hL h.le :=
    A.sobolevDifferentialOperatorCLM_comp B A hD' hD hL ht hr h.le
  have hcomp_apply (u : A.sobolevSpace r) :
      S' (S u) = A.sobolevDifferentialOperatorCLM A hL h.le u := DFunLike.congr_fun hcomp u
  refine Submodule.isTopCompl_iff_isCompl_isClosed.2 ⟨⟨?_, ?_⟩, ?_, S'.isClosed_ker⟩
  · -- If `D' D u = 0`, then `u` is smooth, so `D u = 0`.
    rw [Submodule.disjoint_def]
    rintro _ ⟨u, rfl⟩ hu
    have hu' : u ∈ (A.sobolevDifferentialOperatorCLM A hL h.le).ker :=
      (hcomp_apply u).symm.trans hu
    rw [hLe.ker_sobolevDifferentialOperatorCLM A A h.le, LinearMap.ker_comp_eq_ker_of_disjoint hDk]
      at hu'
    obtain ⟨v, hv, rfl⟩ := hu'
    simp [S, LinearMap.mem_ker.1 hv]
  · -- The closed condition `D' w ∈ D' D H^r` holds for smooth `w`, hence for all `w`.
    have hrange (w : B.sobolevSpace s) :
        S' w ∈ (A.sobolevDifferentialOperatorCLM A hL h.le).range :=
      hLe.sobolevDifferentialOperatorCLM_mem_range_of_range_le A A h B hD'
        (LinearMap.range_le_range_comp_of_codisjoint
          (isCompl_range_ker_of_isFormalAdjoint hμ hL hLe hLL).codisjoint hDk hD'k) ht w
    -- So `D'` maps the range of `D` onto its range, that is the range of `D` and `ker D'` span.
    refine Submodule.map_eq_range_iff.1 (le_antisymm LinearMap.map_le_range ?_)
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hrange w
    exact ⟨S u, ⟨u, rfl⟩, (hcomp_apply u).trans hu⟩
  · -- The elliptic estimate for `D' D` gives one for `D`.
    obtain ⟨C, hC⟩ :=
      hLe.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add A A h (sub_one_lt r).le
    obtain ⟨C', K, hK, hbound⟩ :=
      ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm
        (A.isCompactOperator_inclusion (sub_one_lt r)) hC
    refine S.isClosed_range_of_compact_estimate (C := |C'| * ‖S'‖) hK fun u ↦
      (hbound u).trans (add_le_add_left ?_ _)
    rw [← hcomp_apply, mul_assoc]
    exact mul_le_mul (le_abs_self C') (S'.le_opNorm _) (norm_nonneg _) (abs_nonneg C')

end Splitting

section FormalAdjoint

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)] [IsContinuousRiemannianBundle G W]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m m' k : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {r s t : ℝ}

/-- **The splitting `H^s(W) = D H^r(V) ⊕ ker D'` for formal adjoints.** Let `D : Γ(V) → Γ(W)` be a
differential operator between bundles with Riemannian metrics over a compact manifold and `D'` a
formal adjoint of `D`, such that `D' ∘ D` is elliptic of order at most `k`. Then `H^s(W)` is the
topological direct sum of the range of `D` on `H^r(V)` and the kernel of `D' : H^s(W) → H^t(V)`, for
`r = t + k`. The operator `D` itself need not be elliptic. -/
theorem isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_isFormalAdjoint
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (hr : s + m ≤ r) (ht : t + m' ≤ s) (h : t + k = r) :
    (A.sobolevDifferentialOperatorCLM B hD hr).range.IsTopCompl
      (B.sobolevDifferentialOperatorCLM A hD' ht).ker := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have hDs := tsupport_differentialOperators_section_apply_subset hD
  exact hLe.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint A B hD hD' hμ
    (hDD'.symm.comp hDD' hDs hDs) hDD'.disjoint_range_ker hDD'.symm.disjoint_range_ker hr ht h

end FormalAdjoint

end IsSectionElliptic

end TauCeti
