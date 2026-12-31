/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.MetricPairing
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# Solvability of elliptic equations on the spaces `H^{s,p}` of distributional sections

Let `M` be a compact Riemannian manifold with Riemannian volume `dV`, let `V` and `W` be smooth real
vector bundles of finite rank over `M` with smooth Riemannian metrics, and let `D : Γ(V) → Γ(W)` be
an elliptic differential operator of order at most `m` with formal adjoint `D'`. Let `1 < p < ∞`,
let `t` be real and `s = t + m`. The `L²` pairing `∫ ⟪v, u⟫ dV` with a smooth section `v` extends
from smooth sections `u` to the elements `u` of `H^{s,p}(V)`
(`TauCeti.SquareChartPartition.besselPotentialMetricPairing`), and `D` and `D'` are adjoint for it.

* **Solvability.** For `f ∈ H^{t,p}(W)`, the equation `D u = f` has a solution `u ∈ H^{s,p}(V)`
  exactly when `∫ ⟪w, f⟫ dV = 0` for every smooth `w` with `D' w = 0`. These are finitely many
  conditions. They suffice by the Fredholm alternative `H^{t,p}(W) = D H^{s,p}(V) ⊕ ker D'`: they
  make the component of `f` in `ker D'` orthogonal to itself.
* **The estimate orthogonal to the kernel.** The elements of `H^{s,p}(V)` orthogonal to the smooth
  solutions of `D v = 0` form a topological complement of the kernel of `D`. On it the elliptic
  estimate holds without a lower-order term: `‖u‖_{H^{s,p}} ≤ C ‖D u‖_{H^{t,p}}`. This only needs a
  fibre metric on `V`, and no formal adjoint.
* **The solution orthogonal to the kernel.** If the conditions hold, then `D u = f` has exactly one
  solution orthogonal to the kernel.

## Main results

* `besselPotentialMetricPairing_besselPotentialDifferentialOperatorCLM` in the namespace
  `TauCeti.SquareChartPartition`: `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for `u ∈ H^{s,p}(V)` and smooth
  `w`. Ellipticity is not needed.
* `TauCeti.IsSectionElliptic.mem_range_besselPotentialDifferentialOperatorCLM_iff`,
  `TauCeti.IsSectionElliptic.range_besselPotentialDifferentialOperatorCLM_eq_iInf_ker`: solvability
  of `D u = f`.
* `TauCeti.IsSectionElliptic.isTopCompl_ker_besselPotentialDifferentialOperatorCLM`: the orthogonal
  complement of the kernel.
* `exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_of_orthogonal` in the namespace
  `TauCeti.IsSectionElliptic`: the estimate `‖u‖ ≤ C ‖D u‖` orthogonal to the kernel.
* `TauCeti.IsSectionElliptic.existsUnique_besselPotentialDifferentialOperatorCLM_eq`: the solution
  orthogonal to the kernel.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the range of an elliptic operator on a compact manifold and the kernel of its adjoint).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the case `p = 2`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

universe u

namespace TauCeti

-- A smooth Riemannian metric on `M` is continuous.
local instance instIsContinuousRiemannianBundleTangentSpaceSolvability {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-! ### Formal adjoints on the spaces `H^{s,p}` -/

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {m : ℕ}
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Formal adjoints on the spaces `H^{s,p}`.** Let `D'` be a formal adjoint of the differential
operator `D : Γ(V) → Γ(W)` for the Riemannian volume. Then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for
every `u ∈ H^{s,p}(V)` and every smooth section `w` of `W`, for the extensions of the `L²` pairings
to `H^{t,p}(W)` and `H^{s,p}(V)`. -/
theorem besselPotentialMetricPairing_besselPotentialDifferentialOperatorCLM
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V) (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
    (gW : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ G W) (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, E) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m) (h : t + m ≤ s) (w : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯)
    (u : A.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      A.besselPotentialMetricPairing s p gV (D' w) u := by
  refine (A.denseRange_besselPotentialOfContMDiffSection s hp hp_top).induction_on
    (p := fun u ↦ B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h u) =
      A.besselPotentialMetricPairing s p gV (D' w) u) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp only [besselPotentialDifferentialOperatorCLM_besselPotentialOfContMDiffSection,
    besselPotentialMetricPairing_besselPotentialOfContMDiffSection, hgV, hgW]
  exact (hDD'.symm.integral_inner_eq (s := w) (t := v) (.inr v.isClosed_tsupport.isCompact)).symm

end SquareChartPartition

/-! ### The kernel and its orthogonal complement -/

namespace IsSectionElliptic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {m : ℕ} {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Kernel

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

/-- **The orthogonal complement of the kernel.** Let `1 < p < ∞`. For an elliptic operator `D`, the
space `H^{s,p}(V)` is the topological direct sum of the kernel of `D` and of the elements that are
orthogonal, for the `L²` pairing of a smooth fibre metric `g`, to every smooth solution of
`D v = 0`. -/
theorem isTopCompl_ker_besselPotentialDifferentialOperatorCLM (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m ≤ s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).ker.IsTopCompl
      (⨅ v : LinearMap.ker D, (A.besselPotentialMetricPairing s p g v).ker) := by
  have := finiteDimensional_ker hD hDe
  rw [hDe.ker_besselPotentialDifferentialOperatorCLM]
  exact isTopCompl_map_iInf_ker
    fun _ _ hv ↦ (A.besselPotentialMetricPairing_self_eq_zero_iff g hp hp_top).1 hv

/-- **The elliptic estimate orthogonal to the kernel.** Let `1 < p < ∞`, let `D` be an elliptic
operator of order at most `m` and `s = t + m`. There is a constant `C` with
`‖u‖_{H^{s,p}} ≤ C ‖D u‖_{H^{t,p}}` for every `u ∈ H^{s,p}(V)` which is orthogonal, for the `L²`
pairing of a smooth fibre metric `g`, to every smooth solution of `D v = 0`. -/
theorem exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_of_orthogonal
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    ∃ C > 0, ∀ u : A.besselPotentialSpace s p,
      (∀ v, D v = 0 → A.besselPotentialMetricPairing s p g v u = 0) →
        ‖u‖ ≤ C * ‖A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u‖ := by
  obtain ⟨C, hC, hle⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem _
    (hDe.isClosed_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h)
    (hDe.isTopCompl_ker_besselPotentialDifferentialOperatorCLM A B g hp hp_top h.le)
  exact ⟨C, hC, fun u hu ↦ hle u ((Submodule.mem_iInf _).2 fun v ↦ hu v v.property)⟩

end Kernel

/-! ### Solvability -/

section Solvability

variable [MeasurableSpace M] [BorelSpace M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m}
  (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
  (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
  (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)

include hgV hgW in
/-- **Solvability of elliptic equations on `H^{s,p}`.** Let `D : Γ(V) → Γ(W)` be an elliptic
differential operator of order at most `m` between bundles with smooth Riemannian metrics over a
compact Riemannian manifold, and `D'` a formal adjoint of `D`. For `1 < p < ∞` and `s = t + m`, an
element `f` of `H^{t,p}(W)` is `D u` for some `u ∈ H^{s,p}(V)` exactly when `∫ ⟪w, f⟫ dV = 0` for
every smooth section `w` with `D' w = 0`. -/
theorem mem_range_besselPotentialDifferentialOperatorCLM_iff (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) {f : B.besselPotentialSpace t p} :
    f ∈ (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range ↔
      ∀ w, D' w = 0 → B.besselPotentialMetricPairing t p gW w f = 0 := by
  -- The range of `D` is orthogonal to the kernel of `D'`.
  have horth (w) (hw : D' w = 0) (u : A.besselPotentialSpace s p) :
      B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u) = 0 := by
    simp [A.besselPotentialMetricPairing_besselPotentialDifferentialOperatorCLM B gV hgV gW hgW
      hDD', hw]
  refine ⟨fun ⟨u, hu⟩ w hw ↦ hu ▸ horth w hw u, fun hf ↦ ?_⟩
  -- Write `f = D u + w` with `D' w = 0`; then `w` is orthogonal to itself.
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((hDe.isCompl_range_besselPotentialDifferentialOperatorCLM A B
      hasSmoothPositiveDensity_riemannianVolume hDD' hp hp_top h).sup_eq_top ▸
        Submodule.mem_top (x := f))
  have hww := hf w hw
  rw [map_add, ContinuousLinearMap.coe_coe, horth w hw, zero_add,
    B.besselPotentialMetricPairing_self_eq_zero_iff gW hp hp_top] at hww
  simp [hww]

include hgV hgW in
/-- **The range of an elliptic operator on `H^{s,p}`** is the common kernel of the `L²` pairings
with the smooth solutions of `D' w = 0`, for a formal adjoint `D'`. -/
theorem range_besselPotentialDifferentialOperatorCLM_eq_iInf_ker (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range =
      ⨅ w : LinearMap.ker D', (B.besselPotentialMetricPairing t p gW w).ker := by
  ext f
  rw [hDe.mem_range_besselPotentialDifferentialOperatorCLM_iff A B gV hgV gW hgW hDD' hp hp_top h,
    Submodule.mem_iInf]
  exact ⟨fun hf w ↦ hf w w.property, fun hf w hw ↦ hf ⟨w, hw⟩⟩

include hgV hgW in
/-- **The solution orthogonal to the kernel.** In the setting of
`TauCeti.IsSectionElliptic.mem_range_besselPotentialDifferentialOperatorCLM_iff`, if
`f ∈ H^{t,p}(W)` is orthogonal to the smooth solutions of `D' w = 0`, then `D u = f` has exactly one
solution `u ∈ H^{s,p}(V)` orthogonal to the smooth solutions of `D v = 0`. Its norm is bounded by
that of `f`
(`exists_norm_le_mul_norm_besselPotentialDifferentialOperatorCLM_of_orthogonal`). -/
theorem existsUnique_besselPotentialDifferentialOperatorCLM_eq (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : t + m = s) {f : B.besselPotentialSpace t p}
    (hf : ∀ w, D' w = 0 → B.besselPotentialMetricPairing t p gW w f = 0) :
    ∃! u : A.besselPotentialSpace s p,
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le u = f ∧
        ∀ v, D v = 0 → A.besselPotentialMetricPairing s p gV v u = 0 := by
  have hc := (hDe.isTopCompl_ker_besselPotentialDifferentialOperatorCLM A B gV hp hp_top
    h.le).isCompl
  obtain ⟨u, rfl⟩ := (hDe.mem_range_besselPotentialDifferentialOperatorCLM_iff A B gV hgV gW hgW
    hDD' hp hp_top h).2 hf
  -- Remove from a solution its component in the kernel.
  obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := u))
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
  refine ⟨v, ⟨by simp [hk], fun w hw ↦ (Submodule.mem_iInf _).1 hv ⟨w, hw⟩⟩,
    fun v' ⟨hv', hv''⟩ ↦ ?_⟩
  refine sub_eq_zero.1 (Submodule.disjoint_def.1 hc.disjoint _ ?_ (Submodule.sub_mem _
    ((Submodule.mem_iInf _).2 fun w ↦ hv'' w w.property) hv))
  simp [hv', hk]

end Solvability

end IsSectionElliptic

end TauCeti
