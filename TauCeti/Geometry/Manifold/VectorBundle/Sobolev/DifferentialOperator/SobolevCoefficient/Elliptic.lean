/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.SobolevCoefficient
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.PairedAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Composite
import TauCeti.LinearAlgebra.LinearMap.PairedAdjoint
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# The Laplacian and the splitting for coefficients of Sobolev class

Let `D : Γ(V) → Γ(W)` be a differential operator of order at most `m > 0` over a compact Riemannian
manifold of dimension `n`, with formal adjoint `D'` such that `D' ∘ D` is elliptic of order `2 m`,
for instance a metric connection `∇` and `∇*`. Let `Q : U × V → W` be a smooth fibrewise bilinear
map with metric adjoint `Q*`, `a ∈ H^s(U)` with `n < 2 s`, `D_a = D + Q(a, ·)` and
`D_a' = D' + Q*(a, ·)`. This file proves:

* `D_a' ∘ D_a` is a compact perturbation of `D' ∘ D`, so it is Fredholm as an operator
  `H^(s + m)(V) → H^(s - m)(V)`, for any smooth fibrewise bilinear maps in place of `Q` and `Q*`;
* `D_a' ∘ D_a` has index zero;
* its kernel is that of `D_a`, and `D_a' D_a u = f` is solvable exactly when `f` pairs to zero with
  this kernel;
* `H^s(W) = D_a H^(s + m)(V) ⊕ ker D_a'` as a topological direct sum.

**Compact comparison.** The difference of `D_a' ∘ D_a` and `D' ∘ D` factors through the inclusions
`H^(s + m) → H^s` and `H^s → H^(s - m)`, which are compact by Rellich's theorem. The composite
`D' ∘ D` is Fredholm, being elliptic, of index zero, being formally self-adjoint.

**The splitting.** Solutions of `D_a u = 0` need not be smooth, and there is no regularity theory
for `D_a' ∘ D_a` to compare with smooth sections. The splitting follows instead from the vanishing
of the index and the adjointness of `D_a` and `D_a'` for the `L²` pairings, by
`ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero`. The kernel of `D_a' ∘ D_a` is that of
`D_a` for the metric adjoint with respect to any smooth fibre metrics; the index, and so the
solvability criterion and the splitting, use the fibre inner products of `V`.

## Main results

* `TauCeti.SquareChartPartition.isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub`: the
  compact comparison with `D' ∘ D`.
* `TauCeti.IsSectionElliptic.isFredholm_comp_sobolevDifferentialOperatorAddCLM`,
  `TauCeti.IsSectionElliptic.index_comp_sobolevDifferentialOperatorAddCLM_eq_zero`: the Laplacian is
  Fredholm of index zero.
* `TauCeti.SquareChartPartition.ker_comp_sobolevDifferentialOperatorAddCLM`,
  `TauCeti.IsSectionElliptic.mem_range_comp_sobolevDifferentialOperatorAddCLM_iff`: its kernel and
  range.
* `TauCeti.IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorAddCLM`: the splitting
  of `H^s(W)`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the splitting
  `Ω¹(Σ, ad P) = im d_A ⊕ ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The compact comparison, the Fredholm property and the kernel -/

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
  {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition η 𝓘(ℝ, CoordinateSpace n) (K →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K →L[ℝ] F →L[ℝ] G, fun x ↦ U x →L[ℝ] V x →L[ℝ] W x⟯)
  (Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K →L[ℝ] G →L[ℝ] F, fun x ↦ U x →L[ℝ] W x →L[ℝ] V x⟯)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {m : ℕ}
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m)
  (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m)
  {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ (m + m)}
  {r s t : ℝ}

/-- **The compact comparison.** For smooth fibrewise bilinear maps `Q`, `Q'` and `a ∈ H^s(U)` with
`n < 2 s`, the composite `(D' + Q'(a, ·)) ∘ (D + Q(a, ·)) : H^r(V) → H^t(V)` differs from
`D' ∘ D` by a compact operator, for `s + m ≤ r`, `t + m ≤ s`, `s < r` and `t < s`. -/
theorem SquareChartPartition.isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m ≤ r) (ht : t + m ≤ s) (hsr : s < r)
    (hts : t < s) (a : C.sobolevSpace s) :
    IsCompactOperator
      (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht hs le_rfl hts.le a ∘L
          A.sobolevDifferentialOperatorAddCLM B C Q hD hr hs hsr.le le_rfl a -
        B.sobolevDifferentialOperatorCLM A hD' ht ∘L A.sobolevDifferentialOperatorCLM B hD hr) := by
  rw [SquareChartPartition.sobolevDifferentialOperatorAddCLM_def,
    SquareChartPartition.sobolevDifferentialOperatorAddCLM_def]
  exact ContinuousLinearMap.isCompactOperator_comp_sub_comp _ _
    (((A.isCompactOperator_inclusion hsr).clm_comp _).clm_comp _)
    ((A.isCompactOperator_inclusion hts).comp_clm _)

/-- The order `s` of the coefficient lies strictly below the order `s + m` for `0 < m`. -/
private theorem lt_of_add_eq_of_pos {s r : ℝ} (hr : s + m = r) (hm : 0 < m) : s < r :=
  hr ▸ lt_add_of_pos_right s (Nat.cast_pos.2 hm)

/-- The compact comparison of `(D' + Q'(a, ·)) ∘ (D + Q(a, ·)) : H^(s + m)(V) → H^(s - m)(V)` with
`D' ∘ D`, taken as one differential operator of order `m + m`. -/
private theorem exists_isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m = r) (ht : t + m = s) (hm : 0 < m)
    (a : C.sobolevSpace s) :
    ∃ h : t + ((m + m : ℕ) : ℝ) = r, IsCompactOperator
      (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht.le hs le_rfl
          ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a ∘L
        A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
          ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a -
        A.sobolevDifferentialOperatorCLM A hL h.le) := by
  have h : t + ((m + m : ℕ) : ℝ) = r := by push_cast; linarith
  refine ⟨h, ?_⟩
  rw [← A.sobolevDifferentialOperatorCLM_comp B A hD' hD hL ht.le hr.le h.le]
  exact A.isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub B C Q Q' hD hD' hs hr.le
    ht.le (lt_of_add_eq_of_pos hr hm) (lt_of_add_eq_of_pos ht hm) a

include hD hD' in
/-- **The Fredholm property of the Laplacian with coefficients of class `H^s`.** Let `D` be a
differential operator of order at most `m > 0` and `D'` one of order at most `m` such that
`D' ∘ D` is elliptic, `Q`, `Q'` smooth fibrewise bilinear maps and `a ∈ H^s(U)` with `n < 2 s`.
Then `(D' + Q'(a, ·)) ∘ (D + Q(a, ·)) : H^(s + m)(V) → H^(s - m)(V)` is Fredholm. Neither is `D'`
assumed to be a formal adjoint of `D`, nor `Q'` a metric adjoint of `Q`. -/
theorem IsSectionElliptic.isFredholm_comp_sobolevDifferentialOperatorAddCLM
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩) (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hm : 0 < m) (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht.le hs le_rfl
        ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).IsFredholm := by
  obtain ⟨h, hK⟩ := exists_isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub A B C Q Q'
    hD hD' hs hr ht hm a
  exact .of_isCompactOperator_sub (hLe.isFredholm_sobolevDifferentialOperatorCLM A A h) hK

section Kernel

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V}
  {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCoefficientEllipticKernel :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The kernel of the Laplacian with coefficients of class `H^s`.** Let `D'` be a formal adjoint
of `D` for smooth fibre metrics `g₁` of `V` and `g₂` of `W` and the Riemannian volume, and `Q*` the
metric adjoint of `Q`. For `a ∈ H^s(U)` with `n < 2 s`, the solutions of
`(D' + Q*(a, ·)) (D + Q(a, ·)) u = 0` in `H^(s + m)(V)` are the solutions of `D u + Q(a, u) = 0`. -/
theorem SquareChartPartition.ker_comp_sobolevDifferentialOperatorAddCLM
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, g₁.inner x (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C (g₁.adjointSection g₂ Q) hD' ht.le hs le_rfl
        ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).ker =
      (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).ker := by
  have hsr : s ≤ r := (le_add_of_nonneg_right m.cast_nonneg).trans hr.le
  have hts : t ≤ s := (le_add_of_nonneg_right m.cast_nonneg).trans ht.le
  have hs0 : 0 ≤ s + s := by linarith [(Nat.cast_nonneg (α := ℝ) (finrank ℝ (CoordinateSpace n)))]
  exact LinearMap.ker_comp_eq_ker_of_pairing
    (βY := (B.sobolevMetricPairing B g₂ hs0).toLinearMap₁₂)
    (βZ := (A.sobolevMetricPairing A g₁ (by linarith)).toLinearMap₁₂)
    (A.sobolevMetricPairing_sobolevDifferentialOperatorAddCLM B C Q hD hD' hDD' hs hr.le hsr le_rfl
      ht.le le_rfl hts _ hs0 a) fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1

end Kernel

end General

/-! ### The index, the solvability criterion and the splitting -/

section InnerProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition η 𝓘(ℝ, CoordinateSpace n) (K →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K →L[ℝ] F →L[ℝ] G, fun x ↦ U x →L[ℝ] V x →L[ℝ] W x⟯)
  (Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K →L[ℝ] G →L[ℝ] F, fun x ↦ U x →L[ℝ] W x →L[ℝ] V x⟯)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {m : ℕ}
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m)
  (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m)
  {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ (m + m)}
  {r s t : ℝ} {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCoefficientElliptic :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace IsSectionElliptic

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I₀]
  [IsContMDiffRiemannianBundle I₀ ∞ F V] [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I₀]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- If `D'` is a formal adjoint of `D` for the Riemannian volume, `D' ∘ D` is formally
self-adjoint. -/
private theorem isFormalAdjoint_comp_self
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M) :
    (D' ∘ₗ D).IsFormalAdjoint (D' ∘ₗ D) (riemannianVolume I₀ M) := by
  refine LinearMap.isFormalAdjoint_iff.2 fun σ τ _ ↦ ?_
  calc ∫ x, inner ℝ (D' (D σ) x) (τ x) ∂riemannianVolume I₀ M
      = ∫ x, g₂.inner x (D σ x) (D τ x) ∂riemannianVolume I₀ M := (hDD' τ (D σ)).symm
    _ = ∫ x, g₂.inner x (D τ x) (D σ x) ∂riemannianVolume I₀ M :=
        integral_congr_ae (.of_forall fun x ↦ g₂.symm x _ _)
    _ = ∫ x, inner ℝ (D' (D τ) x) (σ x) ∂riemannianVolume I₀ M := hDD' σ (D τ)
    _ = ∫ x, inner ℝ (σ x) (D' (D τ) x) ∂riemannianVolume I₀ M :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

include hD hD' in
/-- **The Laplacian with coefficients of class `H^s` has index zero.** Let `D` be a differential
operator of order at most `m > 0` with formal adjoint `D'` such that `D' ∘ D` is elliptic, `Q`, `Q'`
any smooth fibrewise bilinear maps and `a ∈ H^s(U)` with `n < 2 s`. Then
`(D' + Q'(a, ·)) ∘ (D + Q(a, ·)) : H^(s + m)(V) → H^(s - m)(V)` has index zero. -/
theorem index_comp_sobolevDifferentialOperatorAddCLM_eq_zero (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m = r) (ht : t + m = s) (hm : 0 < m)
    (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht.le hs le_rfl
        ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).index = 0 := by
  -- It is a compact perturbation of the formally self-adjoint elliptic operator `D' ∘ D`.
  obtain ⟨h, hK⟩ := exists_isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub A B C Q Q'
    hD hD' hs hr ht hm a
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator
    (hLe.isFredholm_sobolevDifferentialOperatorCLM A A h) hK
  rw [add_sub_cancel] at hindex
  rw [hindex, hLe.index_sobolevDifferentialOperatorCLM A A hasSmoothPositiveDensity_riemannianVolume
    (isFormalAdjoint_comp_self hDD') h, sub_self]

omit [IsContMDiffRiemannianBundle I₀ ∞ F V] in
/-- The `L²` pairing of an element of a Sobolev space of nonnegative order with itself, computed
after lowering the order in one argument, vanishes only for zero. -/
private theorem eq_zero_of_sobolevMetricPairing_inclusion_self
    (g : ContMDiffRiemannianMetric I₀ ∞ F V) (h : 0 ≤ t + r) (htr : t ≤ r) (u : A.sobolevSpace r)
    (hu : A.sobolevMetricPairing A g h (A.inclusion htr u) u = 0) : u = 0 := by
  rw [SquareChartPartition.sobolevMetricPairing_inclusion_left] at hu
  exact (A.sobolevMetricPairing_self_eq_zero_iff g _).1 hu

/-- **The Fredholm alternative for the Laplacian with coefficients of class `H^s`.** Let `D` be a
differential operator of order at most `m > 0` with formal adjoint `D'` such that `D' ∘ D` is
elliptic, `Q*` the metric adjoint of `Q`, and `a ∈ H^s(U)` with `n < 2 s`. The equation
`(D' + Q*(a, ·)) (D + Q(a, ·)) u = f`, `f ∈ H^(s - m)(V)`, has a solution `u ∈ H^(s + m)(V)` exactly
when `f` pairs to zero with the solutions `v ∈ H^(s + m)(V)` of `D v + Q(a, v) = 0`. -/
theorem mem_range_comp_sobolevDifferentialOperatorAddCLM_iff
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hm : 0 < m) (h₁ : 0 ≤ t + r)
    (a : C.sobolevSpace s) {f : A.sobolevSpace t} :
    f ∈ (B.sobolevDifferentialOperatorAddCLM A C
        ((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V).adjointSection g₂ Q) hD' ht.le hs
        le_rfl ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).range ↔
      ∀ v ∈ (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
          ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).ker,
        A.sobolevMetricPairing A (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V) h₁ f v =
          0 := by
  have hsr := lt_of_add_eq_of_pos hr hm
  have hts := lt_of_add_eq_of_pos ht hm
  have hs0 : 0 ≤ s + s := by linarith
  exact ContinuousLinearMap.mem_range_comp_iff_of_index_eq_zero
    (βY := (B.sobolevMetricPairing B g₂ hs0).toLinearMap₁₂)
    (βZ := (A.sobolevMetricPairing A (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V)
      h₁).toLinearMap₁₂)
    (ι := (A.inclusion (hts.trans hsr).le).toLinearMap)
    (A.sobolevMetricPairing_sobolevDifferentialOperatorAddCLM B C Q hD hD'
      (fun σ τ ↦ by simpa using hDD' σ τ) hs hr.le hsr.le le_rfl ht.le le_rfl hts.le h₁ hs0 a)
    (fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1)
    (eq_zero_of_sobolevMetricPairing_inclusion_self A _ h₁ (hts.trans hsr).le)
    (hLe.isFredholm_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hs hr ht hm a)
    (hLe.index_comp_sobolevDifferentialOperatorAddCLM_eq_zero A B C Q _ hD hD' hDD' hs hr ht hm a)

/-- **The splitting `H^s(W) = D_a H^(s + m)(V) ⊕ ker D_a'` for coefficients of class `H^s`.** Let
`D : Γ(V) → Γ(W)` be a differential operator of order at most `m > 0` over a compact Riemannian
manifold of dimension `n`, with formal adjoint `D'` such that `D' ∘ D` is elliptic, `Q : U × V → W`
a smooth fibrewise bilinear map with metric adjoint `Q*`, and `a ∈ H^s(U)`, `n < 2 s`. Then
`H^s(W)` is the topological direct sum of the range of `D_a = D + Q(a, ·)` on `H^(s + m)(V)` and
the kernel of `D_a' = D' + Q*(a, ·)`. The elements of this kernel need not be smooth. -/
theorem isTopCompl_range_ker_sobolevDifferentialOperatorAddCLM
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hm : 0 < m) (a : C.sobolevSpace s) :
    (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs
        ((le_add_of_nonneg_right m.cast_nonneg).trans hr.le) le_rfl a).range.IsTopCompl
      (B.sobolevDifferentialOperatorAddCLM A C
        ((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V).adjointSection g₂ Q) hD' ht.le hs
        le_rfl ((le_add_of_nonneg_right m.cast_nonneg).trans ht.le) a).ker := by
  have hsr := lt_of_add_eq_of_pos hr hm
  have hts := lt_of_add_eq_of_pos ht hm
  have hs0 : 0 ≤ s + s := by linarith [(Nat.cast_nonneg (α := ℝ) (finrank ℝ (CoordinateSpace n)))]
  have h₁ : 0 ≤ t + r := by linarith
  exact ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero
    (βY := B.sobolevMetricPairing B g₂ hs0)
    (βZ := (A.sobolevMetricPairing A (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V)
      h₁).toLinearMap₁₂)
    (ι := (A.inclusion (hts.trans hsr).le).toLinearMap)
    (A.sobolevMetricPairing_sobolevDifferentialOperatorAddCLM B C Q hD hD'
      (fun σ τ ↦ by simpa using hDD' σ τ) hs hr.le hsr.le le_rfl ht.le le_rfl hts.le h₁ hs0 a)
    (fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1)
    (eq_zero_of_sobolevMetricPairing_inclusion_self A _ h₁ (hts.trans hsr).le)
    (hLe.isFredholm_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hs hr ht hm a)
    (hLe.index_comp_sobolevDifferentialOperatorAddCLM_eq_zero A B C Q _ hD hD' hDD' hs hr ht hm a)

end IsSectionElliptic

end InnerProduct

end TauCeti
