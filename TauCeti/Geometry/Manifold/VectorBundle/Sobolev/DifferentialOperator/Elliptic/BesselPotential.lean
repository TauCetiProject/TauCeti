/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
import TauCeti.Analysis.Normed.Operator.Banach.APriori
import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Elliptic

/-!
# The elliptic estimate on the spaces `H^{s,p}` of distributional sections

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M`, let
`D : Γ(V) → Γ(W)` be an elliptic differential operator of order at most `m`, and let `1 < p < ∞`.
This file proves elliptic regularity and the elliptic estimate for `D` on the Bessel-potential
spaces `H^{s,p}` of distributional sections, for all real orders. For `p = 2` these are the results
on the Sobolev spaces `H^s` of
`TauCeti/Geometry/Manifold/VectorBundle/Sobolev/DifferentialOperator/Elliptic.lean`.

If `D T` is `H^{t,p}`, then `T` is `H^{t + m,p}`: this is a local statement, proved with a
parametrix. The estimate `‖T‖_{H^{t + m,p}} ≤ C (‖D T‖_{H^{t,p}} + ‖T‖_{H^{r,p}})`, for any real
`r`, follows from regularity by the closed graph theorem
(`ContinuousLinearMap.exists_norm_le_mul_add_of_forall_exists`). The pairs `(D T, T)` form a closed
subspace of `H^{t,p}(W) × H^{r,p}(V)`, since `D` is continuous on distributional sections, and by
regularity `(D T, T) ↦ T` is a linear map from it to `H^{t + m,p}(V)`, whose graph is closed.

## Main results

* `TauCeti.IsSectionElliptic.memBesselPotential_of_differentialOperatorCLM`: elliptic regularity.
* `TauCeti.IsSectionElliptic.exists_norm_ofMemBesselPotential_le`: the elliptic estimate for
  distributional sections.
* `TauCeti.IsSectionElliptic.exists_norm_besselPotentialOfContMDiffSection_le`: the elliptic
  estimate for smooth sections on a compact manifold.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic regularity and the elliptic estimate for `p = 2`).
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (operators on the spaces `H^{s,p}`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM ENNReal

namespace TauCeti

namespace IsSectionElliptic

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
  · change B.besselPotentialToDistribution t p (B.ofMemBesselPotential hDT) φ =
      BundleDistribution.differentialOperatorCLM hD
        (A.besselPotentialToDistribution r p (A.ofMemBesselPotential hr)) φ
    rw [B.besselPotentialToDistribution_ofMemBesselPotential,
      A.besselPotentialToDistribution_ofMemBesselPotential]
  · change A.besselPotentialToDistribution s p (A.ofMemBesselPotential hs) φ =
      A.besselPotentialToDistribution r p (A.ofMemBesselPotential hr) φ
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

end TauCeti.IsSectionElliptic
