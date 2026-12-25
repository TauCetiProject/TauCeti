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
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# The Laplacian and the splitting for coefficients of Sobolev class

Let `D : Γ(V) → Γ(W)` be a differential operator of order at most `m > 0` over a compact Riemannian
manifold of dimension `n`, with formal adjoint `D'` such that `D' ∘ D` is elliptic of order `2 m`,
for instance a metric connection `∇` and `∇*`. Let `Q : U × V → W` be a smooth fibrewise bilinear
map with metric transpose `Qᵗ`, `a ∈ H^s(U)` with `n < 2 s`, `D_a = D + Q(a, ·)` and
`D_a' = D' + Qᵗ(a, ·)`. This file proves:

* `D_a' ∘ D_a : H^(s + m)(V) → H^(s - m)(V)` is Fredholm of index zero;
* its kernel is that of `D_a`, and `D_a' D_a u = f` is solvable exactly when `f` pairs to zero with
  this kernel;
* `H^s(W) = D_a H^(s + m)(V) ⊕ ker D_a'` as a topological direct sum.

**Compact comparison.** The difference of `D_a' ∘ D_a` and `D' ∘ D` factors through the inclusions
`H^(s + m) → H^s` and `H^s → H^(s - m)`, which are compact by Rellich's theorem. The composite
`D' ∘ D` is Fredholm, being elliptic, of index zero, being formally self-adjoint.

**The splitting.** Solutions of `D_a u = 0` need not be smooth, and there is no regularity theory
for `D_a' ∘ D_a` to compare with smooth sections. The splitting follows instead from the vanishing
of the index and the adjointness of `D_a` and `D_a'` for the `L²` pairings, by
`ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero`.

## Main results

* `TauCeti.IsSectionElliptic.isFredholm_comp_sobolevDifferentialOperatorAddCLM`,
  `TauCeti.IsSectionElliptic.index_comp_sobolevDifferentialOperatorAddCLM`: the Laplacian is
  Fredholm of index zero.
* `TauCeti.IsSectionElliptic.ker_comp_sobolevDifferentialOperatorAddCLM`,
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

/-- If `T' = T + P R J` and `S' = S + J' R' P'` with `J` and `J'` compact, then `S' T'` differs from
`S T` by a compact operator. -/
private theorem isCompactOperator_comp_sub_comp {X X' Y Y' Y'' Z Z' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Y'']
    [NormedSpace ℝ Y''] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
    [NormedSpace ℝ Z'] (T : X →L[ℝ] Y) (P : Y' →L[ℝ] Y) (R : X' →L[ℝ] Y') {J : X →L[ℝ] X'}
    (S : Y →L[ℝ] Z) {J' : Z' →L[ℝ] Z} (R' : Y'' →L[ℝ] Z') (P' : Y →L[ℝ] Y'')
    (hJ : IsCompactOperator J) (hJ' : IsCompactOperator J') :
    IsCompactOperator ((S + J' ∘L R' ∘L P') ∘L (T + P ∘L R ∘L J) - S ∘L T) := by
  have heq : (S + J' ∘L R' ∘L P') ∘L (T + P ∘L R ∘L J) - S ∘L T =
      (S ∘L P ∘L R) ∘L J + J' ∘L (R' ∘L P' ∘L (T + P ∘L R ∘L J)) := by
    ext x
    simp [add_comm, add_left_comm]
  rw [heq]
  exact (hJ.clm_comp (S ∘L P ∘L R)).add (hJ'.comp_clm (R' ∘L P' ∘L (T + P ∘L R ∘L J)))

/-! ### The Laplacian `D'D` with coefficients of class `H^s`, and the splitting -/

namespace IsSectionElliptic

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
  {r s t : ℝ}

omit [IsContMDiffRiemannianBundle I₀ ∞ F V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian with coefficients of class `H^s` is a compact perturbation of `D' ∘ D`. -/
private theorem isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m ≤ r) (ht : t + m ≤ s) (hsr : s < r)
    (hts : t < s) (a : C.sobolevSpace s) :
    IsCompactOperator
      (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht hs le_rfl hts.le a ∘L
          A.sobolevDifferentialOperatorAddCLM B C Q hD hr hs hsr.le le_rfl a -
        B.sobolevDifferentialOperatorCLM A hD' ht ∘L A.sobolevDifferentialOperatorCLM B hD hr) := by
  rw [SquareChartPartition.sobolevDifferentialOperatorAddCLM_def,
    SquareChartPartition.sobolevDifferentialOperatorAddCLM_def]
  exact isCompactOperator_comp_sub_comp _ _ _ _ _ _ (A.isCompactOperator_inclusion hsr)
    (A.isCompactOperator_inclusion hts)

omit [IsContMDiffRiemannianBundle I₀ ∞ F V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x)]
  [MeasurableSpace M] [BorelSpace M] in
include hD hD' in
/-- **The Fredholm property of the Laplacian with coefficients of class `H^s`.** -/
theorem isFredholm_comp_sobolevDifferentialOperatorAddCLM (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m = r) (ht : t + m = s) (hsr : s < r)
    (hts : t < s) (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht.le hs le_rfl hts.le a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr.le le_rfl a).IsFredholm := by
  have h : t + ((m + m : ℕ) : ℝ) = r := by push_cast; linarith
  refine .of_isCompactOperator_sub (T := B.sobolevDifferentialOperatorCLM A hD' ht.le ∘L
    A.sobolevDifferentialOperatorCLM B hD hr.le) ?_
    (isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub A B C Q Q' hD hD' hs hr.le ht.le
      hsr hts a)
  rw [A.sobolevDifferentialOperatorCLM_comp B A hD' hD hL ht.le hr.le h.le]
  exact hLe.isFredholm_sobolevDifferentialOperatorCLM A A h

section Adjoint

variable {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCoefficientElliptic :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local notation "g₁" => ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, CoordinateSpace n) ∞ F V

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
/-- **The Laplacian with coefficients of class `H^s` has index zero**, whatever the zeroth-order
terms: it is a compact perturbation of the formally self-adjoint elliptic operator `D' ∘ D`. -/
theorem index_comp_sobolevDifferentialOperatorAddCLM (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m = r) (ht : t + m = s) (hsr : s < r)
    (hts : t < s) (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C Q' hD' ht.le hs le_rfl hts.le a ∘L
      A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr.le le_rfl a).index = 0 := by
  have h : t + ((m + m : ℕ) : ℝ) = r := by push_cast; linarith
  have hcomp := A.sobolevDifferentialOperatorCLM_comp B A hD' hD hL ht.le hr.le h.le
  have hF := hLe.isFredholm_sobolevDifferentialOperatorCLM A A h
  have hK := isCompactOperator_comp_sobolevDifferentialOperatorAddCLM_sub A B C Q Q' hD hD' hs hr.le
    ht.le hsr hts a
  rw [hcomp] at hK
  have hindex := ContinuousLinearMap.index_add_of_isCompactOperator hF hK
  rw [add_sub_cancel] at hindex
  rw [hindex, hLe.index_sobolevDifferentialOperatorCLM A A hasSmoothPositiveDensity_riemannianVolume
    (isFormalAdjoint_comp_self hDD') h, sub_self]

/-- The adjointness of `D + Q(a, ·)` and `D' + Qᵗ(a, ·)`, for the inner products of the fibres
of `V`. -/
private theorem sobolevMetricPairing_sobolevDifferentialOperatorAddCLM_inner
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hr : s + m ≤ r) (ht : t + m ≤ s) (hsr : s ≤ r)
    (hts : t ≤ s) (h₁ : 0 ≤ t + r) (h₂ : 0 ≤ s + s) (a : C.sobolevSpace s) (β : B.sobolevSpace s)
    (u : A.sobolevSpace r) :
    A.sobolevMetricPairing A g₁ h₁ (B.sobolevDifferentialOperatorAddCLM A C
        ((g₁).transposeSection g₂ Q) hD' ht hs le_rfl hts a β) u =
      B.sobolevMetricPairing B g₂ h₂ β
        (A.sobolevDifferentialOperatorAddCLM B C Q hD hr hs hsr le_rfl a u) :=
  A.sobolevMetricPairing_sobolevDifferentialOperatorAddCLM B C Q hD hD'
    (fun σ τ ↦ by simpa using hDD' σ τ) hs hr hsr le_rfl ht le_rfl hts h₁ h₂ a β u

omit [IsContMDiffRiemannianBundle I₀ ∞ F V] in
/-- The `L²` pairing of an element of a Sobolev space of nonnegative order with itself, computed
after lowering the order in one argument, vanishes only for zero. -/
private theorem eq_zero_of_sobolevMetricPairing_inclusion_self
    (g : ContMDiffRiemannianMetric I₀ ∞ F V) (h : 0 ≤ t + r) (htr : t ≤ r) (u : A.sobolevSpace r)
    (hu : A.sobolevMetricPairing A g h (A.inclusion htr u) u = 0) : u = 0 := by
  rw [SquareChartPartition.sobolevMetricPairing_inclusion_left] at hu
  exact (A.sobolevMetricPairing_self_eq_zero_iff g _).1 hu

/-- **The kernel of the Laplacian with coefficients of class `H^s`.** With `Qᵗ` the metric transpose
of `Q`, the solutions of `(D' + Qᵗ(a, ·)) (D + Q(a, ·)) u = 0` are the solutions of
`D u + Q(a, u) = 0`. -/
theorem ker_comp_sobolevDifferentialOperatorAddCLM
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s) :
    (B.sobolevDifferentialOperatorAddCLM A C ((g₁).transposeSection g₂ Q) hD' ht.le hs le_rfl hts a
        ∘L A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr le_rfl a).ker =
      (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr le_rfl a).ker := by
  have hs0 : 0 ≤ s + s := by linarith [(Nat.cast_nonneg (α := ℝ) (finrank ℝ (CoordinateSpace n)))]
  exact ContinuousLinearMap.ker_comp_eq_ker_of_pairing
    (βY := (B.sobolevMetricPairing B g₂ hs0).toLinearMap₁₂)
    (βZ := (A.sobolevMetricPairing A g₁ (by linarith)).toLinearMap₁₂)
    (sobolevMetricPairing_sobolevDifferentialOperatorAddCLM_inner A B C Q hD hD' hDD' hs hr.le ht.le
      hsr hts _ hs0 a) fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1

/-- **The Fredholm alternative for the Laplacian with coefficients of class `H^s`.** The equation
`(D' + Qᵗ(a, ·)) (D + Q(a, ·)) u = f`, `f ∈ H^(s - m)(V)`, has a solution `u ∈ H^(s + m)(V)` exactly
when `f` pairs to zero with the solutions `v ∈ H^(s + m)(V)` of `D v + Q(a, v) = 0`. -/
theorem mem_range_comp_sobolevDifferentialOperatorAddCLM_iff
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hsr : s < r) (hts : t < s) (h₁ : 0 ≤ t + r)
    (a : C.sobolevSpace s) {f : A.sobolevSpace t} :
    f ∈ (B.sobolevDifferentialOperatorAddCLM A C ((g₁).transposeSection g₂ Q) hD' ht.le hs le_rfl
        hts.le a ∘L A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr.le le_rfl a).range ↔
      ∀ v ∈ (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr.le le_rfl a).ker,
        A.sobolevMetricPairing A g₁ h₁ f v = 0 := by
  have hs0 : 0 ≤ s + s := by linarith
  exact ContinuousLinearMap.mem_range_comp_iff_of_index_eq_zero
    (βY := (B.sobolevMetricPairing B g₂ hs0).toLinearMap₁₂)
    (βZ := (A.sobolevMetricPairing A g₁ h₁).toLinearMap₁₂)
    (ι := (A.inclusion (hts.trans hsr).le).toLinearMap)
    (sobolevMetricPairing_sobolevDifferentialOperatorAddCLM_inner A B C Q hD hD' hDD' hs hr.le ht.le
      hsr.le hts.le h₁ hs0 a) (fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1)
    (eq_zero_of_sobolevMetricPairing_inclusion_self A _ h₁ (hts.trans hsr).le)
    (hLe.isFredholm_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hs hr ht hsr hts a)
    (hLe.index_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hDD' hs hr ht hsr hts a)

/-- **The splitting `H^s(W) = D_a H^(s + m)(V) ⊕ ker D_a'` for coefficients of class `H^s`.** Let
`D : Γ(V) → Γ(W)` be a differential operator of order at most `m` over a compact Riemannian manifold
of dimension `n`, with formal adjoint `D'` such that `D' ∘ D` is elliptic, `Q : U × V → W` a smooth
fibrewise bilinear map with metric transpose `Qᵗ`, and `a ∈ H^s(U)`, `n < 2 s`. Then `H^s(W)` is the
topological direct sum of the range of `D_a = D + Q(a, ·)` on `H^(s + m)(V)` and the kernel of
`D_a' = D' + Qᵗ(a, ·)`. The elements of this kernel need not be smooth. -/
theorem isTopCompl_range_ker_sobolevDifferentialOperatorAddCLM
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (D' τ x) (σ x) ∂riemannianVolume I₀ M)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hr : s + m = r) (ht : t + m = s) (hsr : s < r) (hts : t < s) (a : C.sobolevSpace s) :
    (A.sobolevDifferentialOperatorAddCLM B C Q hD hr.le hs hsr.le le_rfl a).range.IsTopCompl
      (B.sobolevDifferentialOperatorAddCLM A C ((g₁).transposeSection g₂ Q) hD' ht.le hs le_rfl
        hts.le a).ker := by
  have hs0 : 0 ≤ s + s := by linarith [(Nat.cast_nonneg (α := ℝ) (finrank ℝ (CoordinateSpace n)))]
  have h₁ : 0 ≤ t + r := by linarith
  exact ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero
    (βY := B.sobolevMetricPairing B g₂ hs0)
    (βZ := (A.sobolevMetricPairing A g₁ h₁).toLinearMap₁₂)
    (ι := (A.inclusion (hts.trans hsr).le).toLinearMap)
    (sobolevMetricPairing_sobolevDifferentialOperatorAddCLM_inner A B C Q hD hD' hDD' hs hr.le ht.le
      hsr.le hts.le h₁ hs0 a) (B.sobolevMetricPairing_comm B g₂ hs0)
    (fun _ ↦ (B.sobolevMetricPairing_self_eq_zero_iff g₂ hs0).1)
    (eq_zero_of_sobolevMetricPairing_inclusion_self A _ h₁ (hts.trans hsr).le)
    (hLe.isFredholm_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hs hr ht hsr hts a)
    (hLe.index_comp_sobolevDifferentialOperatorAddCLM A B C Q _ hD hD' hDD' hs hr ht hsr hts a)

end Adjoint

end IsSectionElliptic

end TauCeti
