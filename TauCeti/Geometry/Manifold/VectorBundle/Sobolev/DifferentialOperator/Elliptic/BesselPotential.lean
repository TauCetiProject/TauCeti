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
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Elliptic
import TauCeti.Topology.Algebra.OpenMapping.FSpace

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
`r`, follows from regularity by the closed graph theorem. The pairs `(D T, T)` form a closed
subspace of `H^{t,p}(W) × H^{r,p}(V)`, since `D` is continuous on distributional sections, and by
regularity `(D T, T) ↦ T` is a linear map from it to `H^{t + m,p}(V)`, whose graph is closed.

## Main results

* `TauCeti.IsSectionElliptic.memBesselPotential_of_differentialOperatorCLM`: elliptic regularity.
* `TauCeti.IsSectionElliptic.exists_norm_ofMemBesselPotential_le`: the elliptic estimate for
  distributional sections.
* `TauCeti.IsSectionElliptic.exists_norm_besselPotentialOfSection_le`: the elliptic estimate for
  smooth sections on a compact manifold.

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

/-- **A priori estimates from regularity.** Let `X`, `Y`, `Z` be Banach spaces mapped linearly to
vector spaces `D₁`, `D`, `D` of functionals, continuously for pointwise convergence and with `Z → D`
injective, and let `P : D → D₁` be a linear map for which `Y → D → D₁` is continuous for pointwise
convergence. If every `y ∈ Y` with `P y ∈ X` comes from `Z`, then the norm in `Z` is bounded by a
multiple of the sum of the norms of `P y` in `X` and of `y` in `Y`. -/
private theorem exists_norm_le_mul_add_of_forall_exists {X Y Z D D₁ α β : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup D₁] [Module ℝ D₁]
    (i : X →ₗ[ℝ] D₁) (j : Y →ₗ[ℝ] D) (k : Z →ₗ[ℝ] D) (P : D →ₗ[ℝ] D₁)
    {e : D → α → ℝ} (he : e.Injective) {e₁ : D₁ → β → ℝ} (he₁ : e₁.Injective)
    (hi : ∀ φ, Continuous fun x ↦ e₁ (i x) φ) (hj : ∀ φ, Continuous fun y ↦ e (j y) φ)
    (hk : ∀ φ, Continuous fun z ↦ e (k z) φ) (hP : ∀ φ, Continuous fun y ↦ e₁ (P (j y)) φ)
    (hkinj : Function.Injective k) (h : ∀ x y, i x = P (j y) → ∃ z, k z = j y) :
    ∃ C, 0 ≤ C ∧ ∀ x y z, i x = P (j y) → k z = j y → ‖z‖ ≤ C * (‖x‖ + ‖y‖) := by
  -- The Banach space of the pairs `(x, y)` with `P y = x`.
  let Γ : Submodule ℝ (X × Y) :=
    LinearMap.eqLocus (i ∘ₗ LinearMap.fst ℝ X Y) (P ∘ₗ j ∘ₗ LinearMap.snd ℝ X Y)
  have hclosed : IsClosed (Γ : Set (X × Y)) := by
    have : (Γ : Set (X × Y)) = ⋂ φ, {q | e₁ (i q.1) φ = e₁ (P (j q.2)) φ} := by
      ext q
      rw [mem_iInter]
      exact he₁.eq_iff.symm.trans funext_iff
    rw [this]
    exact isClosed_iInter fun φ ↦ isClosed_eq ((hi φ).comp continuous_fst)
      ((hP φ).comp continuous_snd)
  have : CompleteSpace Γ := hclosed.completeSpace_coe
  -- The map `(x, y) ↦ y` from it to `Z` is bounded by the closed graph theorem.
  choose z hz using fun q : Γ ↦ h q.val.1 q.val.2 q.property
  let R : Γ →ₗ[ℝ] Z :=
    { toFun := z
      map_add' q q' := hkinj (by simp [hz])
      map_smul' c q := hkinj (by simp [hz]) }
  have hR : Continuous R := R.continuous_of_injective_comp_eq
    (f := fun q ↦ e (j q.val.2)) (g := fun z ↦ e (k z))
    (continuous_pi fun φ ↦ (hj φ).comp (continuous_snd.comp continuous_subtypeVal))
    (continuous_pi hk) (he.comp hkinj) fun q ↦ congrArg e (hz q)
  let R' : Γ →L[ℝ] Z := ⟨R, hR⟩
  refine ⟨‖R'‖, R'.opNorm_nonneg, fun x y z' hx hy ↦ ?_⟩
  obtain rfl : R' ⟨(x, y), hx⟩ = z' := hkinj ((hz _).trans hy.symm)
  refine (R'.le_opNorm _).trans ?_
  gcongr
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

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
  obtain ⟨C, hC, h⟩ := exists_norm_le_mul_add_of_forall_exists
    (B.besselPotentialToDistribution t p) (A.besselPotentialToDistribution r p)
    (A.besselPotentialToDistribution s p)
    (BundleDistribution.differentialOperatorCLM hD).toLinearMap
    (e := fun T φ ↦ T φ) DFunLike.coe_injective (e₁ := fun T φ ↦ T φ) DFunLike.coe_injective
    (B.continuous_besselPotentialToDistribution_apply t p)
    (A.continuous_besselPotentialToDistribution_apply r p)
    (A.continuous_besselPotentialToDistribution_apply s p)
    (fun φ ↦ by
      simp only [ContinuousLinearMap.coe_coe, BundleDistribution.differentialOperatorCLM_apply]
      exact A.continuous_besselPotentialToDistribution_apply r p _)
    A.besselPotentialToDistribution_injective fun f v hfv ↦
      ⟨A.ofMemBesselPotential (h ▸ hDe.memBesselPotential_of_differentialOperatorCLM A B hp hp_top
        (by
          rw [← ContinuousLinearMap.coe_coe, ← hfv]
          exact B.memBesselPotential_besselPotentialToDistribution f)),
        A.besselPotentialToDistribution_ofMemBesselPotential _⟩
  exact ⟨C, hC, fun hs hDT hr ↦ h _ _ _ (by simp) (by simp)⟩

/-- **The elliptic estimate in `H^{s,p}` for smooth sections.** Let `1 < p < ∞`, let `D` be an
elliptic operator of order at most `m` on a compact manifold, `s = t + m`, and let `r` be a real
order. There is a constant `C` with `‖u‖_{H^{s,p}} ≤ C (‖D u‖_{H^{t,p}} + ‖u‖_{H^{r,p}})` for every
smooth section `u`. -/
theorem exists_norm_besselPotentialOfSection_le [CompactSpace M] (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u, ‖A.besselPotentialOfSection s hp hp_top u‖ ≤
      C * (‖B.besselPotentialOfSection t hp hp_top (D u)‖ +
        ‖A.besselPotentialOfSection r hp hp_top u‖) := by
  obtain ⟨C, hC, hle⟩ := hDe.exists_norm_ofMemBesselPotential_le A B hp hp_top h r
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hDu : B.MemBesselPotential t p
      (BundleDistribution.differentialOperatorCLM hD
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F u)) := by
    rw [BundleDistribution.differentialOperatorCLM_ofSection]
    exact B.memBesselPotential_ofSection t hp hp_top (D u)
  have hB : B.besselPotentialOfSection t hp hp_top (D u) = B.ofMemBesselPotential hDu :=
    B.besselPotentialToDistribution_injective (by simp)
  have hA (σ : ℝ) : A.besselPotentialOfSection σ hp hp_top u =
      A.ofMemBesselPotential (A.memBesselPotential_ofSection σ hp hp_top u) :=
    A.besselPotentialToDistribution_injective (by simp)
  rw [hA, hA, hB]
  exact hle _ _ _

end TauCeti.IsSectionElliptic
