/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# Differential operators with a zeroth-order coefficient of Sobolev class

Let `M` be a compact manifold of dimension `n`, `D : Γ(V) → Γ(W)` a smooth differential operator of
order at most `m`, `Q : U × V → W` a smooth fibrewise bilinear map and `a ∈ H^s(U)` with `n < 2 s`.
Since `H^s` sections multiply, the operator

`D_a u = D u + Q(a, u)`

is bounded from `H^r(V)` to `H^t(W)` for `t + m ≤ r` and `t ≤ s ≤ r`
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorAddCLM`), and depends continuously on `a`
for the operator norm. The main example is a connection `∇ + a` whose difference `a` from a smooth
connection `∇` is a one-form of class `H^s`.

Let `D'` be a formal adjoint of `D` for smooth fibre metrics on `V` and `W` and the Riemannian
volume. Then `D' + Qᵗ(a, ·)`, for the metric transpose `Qᵗ` of `Q`
(`Bundle.ContMDiffRiemannianMetric.transposeSection`), is adjoint to `D + Q(a, ·)` for the `L²`
pairings of Sobolev spaces. For a smooth coefficient this is integration by parts and the definition
of the transpose; the general case follows by density, both sides being continuous in `a`.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorAddCLM`: the operator `D + Q(a, ·)` on
  Sobolev spaces.

## Main results

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorAddCLM_ofContMDiffSection`: its value on
  smooth sections, for a smooth coefficient.
* `TauCeti.SquareChartPartition.continuous_sobolevDifferentialOperatorAddCLM`: continuity in `a`.
* `TauCeti.SquareChartPartition.sobolevMetricPairing_sobolevDifferentialOperatorAddCLM`: the
  adjointness of `D + Q(a, ·)` and `D' + Qᵗ(a, ·)`.

## References

* M. E. Taylor, *Partial Differential Equations III. Nonlinear Equations*, 2nd ed., Springer, 2011,
  Chapter 13, §3 (products of Sobolev functions).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (connections of Sobolev class).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

universe u

namespace TauCeti

/-- Composing a continuous linear family of operators with fixed operators and adding a fixed
operator gives a continuous family, for the operator norm. -/
private theorem continuous_const_add_comp {X Y Y' Z Z' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
    [NormedSpace ℝ Z'] (T : Y →L[ℝ] Z) (P : Z' →L[ℝ] Z) (R : X →L[ℝ] Y' →L[ℝ] Z')
    (J : Y →L[ℝ] Y') : Continuous fun a ↦ T + P ∘L R a ∘L J :=
  continuous_const.add (continuous_const.clm_comp (R.continuous.clm_comp continuous_const))

/-- Two families of operators depending continuously on a parameter are adjoint for a pair of
continuous bilinear forms if they are so for a dense set of parameters and on dense sets of
vectors. -/
private theorem adjoint_of_denseRange {P X Y Y' Z α σ τ : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : P → X →L[ℝ] Y} {T' : P → Y' →L[ℝ] Z} (hT : Continuous T) (hT' : Continuous T')
    {βZ : Z →L[ℝ] X →L[ℝ] ℝ} {βY : Y' →L[ℝ] Y →L[ℝ] ℝ} {i : α → P} {j : τ → Y'} {k : σ → X}
    (hi : DenseRange i) (hj : DenseRange j) (hk : DenseRange k)
    (h : ∀ a y x, βZ (T' (i a) (j y)) (k x) = βY (j y) (T (i a) (k x))) (a : P) (y : Y') (x : X) :
    βZ (T' a y) x = βY y (T a x) :=
  congrFun ((hi.prodMap (hj.prodMap hk)).equalizer
    (g := fun p : P × Y' × X ↦ βZ (T' p.1 p.2.1) p.2.2)
    (h := fun p : P × Y' × X ↦ βY p.2.1 (T p.1 p.2.2)) (by fun_prop) (by fun_prop)
    (funext fun p ↦ h p.1 p.2.1 p.2.2)) (a, y, x)

/-- The operator seminorm on the bounded operators between two Sobolev spaces of sections. This is
the instance that is found by unification; stating it keeps instance search from looking for
algebra structures on the fibres of the bundles. -/
local instance instSeminormedAddCommGroupSobolevSpaceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (s t : ℝ) :
    SeminormedAddCommGroup (A.sobolevSpace s →L[ℝ] B.sobolevSpace t) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

namespace SquareChartPartition

open BundleDistribution

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, E)]
  {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition η 𝓘(ℝ, E) (K →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, E); K →L[ℝ] F →L[ℝ] G, fun x ↦ U x →L[ℝ] V x →L[ℝ] W x⟯)
  {r s t : ℝ}

/-- The bilinear map of `H^s` sections induced by a smooth fibrewise bilinear map `Q`, `n < 2 s`,
extends the pointwise application of `Q` to smooth sections. -/
@[simp]
theorem sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (a : Cₛ^∞⟮𝓘(ℝ, E); K, U⟯) (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    C.sobolevBilinOfFinrankLtTwoMulL A B Q hs (C.ofContMDiffSection s a)
      (A.ofContMDiffSection s σ) = B.ofContMDiffSection s ((Q.clmApply a).clmApply σ) := by
  refine B.toDistribution_injective s ?_
  rw [toDistribution_sobolevBilinOfFinrankLtTwoMulL C A B Q hs
    (a.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (σ.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (C.toDistribution_ofContMDiffSection s a) (A.toDistribution_ofContMDiffSection s σ),
    toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

variable {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {m : ℕ}
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
    Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)

/-- **A differential operator with a zeroth-order term of class `H^s`.** Let `D : Γ(V) → Γ(W)` be a
smooth differential operator of order at most `m` on a compact manifold of dimension `n`,
`Q : U × V → W` a smooth fibrewise bilinear map, and `a ∈ H^s(U)` with `n < 2 s`. This is the
operator `u ↦ D u + Q(a, u)` as a bounded operator `H^r(V) → H^t(W)`, for real orders with
`t + m ≤ r` and `t ≤ s ≤ r`. -/
def sobolevDifferentialOperatorAddCLM (h : t + m ≤ r) (hs : finrank ℝ E < 2 * s) (hsr : s ≤ r)
    (hts : t ≤ s) (a : C.sobolevSpace s) : A.sobolevSpace r →L[ℝ] B.sobolevSpace t :=
  A.sobolevDifferentialOperatorCLM B hD h +
    B.inclusion hts ∘L C.sobolevBilinOfFinrankLtTwoMulL A B Q hs a ∘L A.inclusion hsr

/-- Unfolding `TauCeti.SquareChartPartition.sobolevDifferentialOperatorAddCLM` to the operators on
Sobolev spaces given by `D` and by the multiplication `Q`. -/
theorem sobolevDifferentialOperatorAddCLM_def (h : t + m ≤ r) (hs : finrank ℝ E < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s) :
    A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts a =
      A.sobolevDifferentialOperatorCLM B hD h +
        B.inclusion hts ∘L C.sobolevBilinOfFinrankLtTwoMulL A B Q hs a ∘L A.inclusion hsr :=
  (rfl)

/-- The value of `D + Q(a, ·)` on a section of class `H^r`. -/
theorem sobolevDifferentialOperatorAddCLM_apply (h : t + m ≤ r) (hs : finrank ℝ E < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s) (u : A.sobolevSpace r) :
    A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts a u =
      A.sobolevDifferentialOperatorCLM B hD h u +
        B.inclusion hts (C.sobolevBilinOfFinrankLtTwoMulL A B Q hs a (A.inclusion hsr u)) :=
  (rfl)

/-- With the zero coefficient the operator is `D`. -/
@[simp]
theorem sobolevDifferentialOperatorAddCLM_zero (h : t + m ≤ r) (hs : finrank ℝ E < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) :
    A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts 0 =
      A.sobolevDifferentialOperatorCLM B hD h := by
  simp [sobolevDifferentialOperatorAddCLM]

/-- **Continuous dependence on the coefficient**: `a ↦ D + Q(a, ·)` is continuous from `H^s(U)` to
the bounded operators `H^r(V) → H^t(W)`, for the operator norm. -/
@[fun_prop]
theorem continuous_sobolevDifferentialOperatorAddCLM (h : t + m ≤ r) (hs : finrank ℝ E < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) :
    Continuous (A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts) :=
  continuous_const_add_comp _ _ _ _

/-- On smooth sections, for a smooth coefficient, the operator is `σ ↦ D σ + Q(a, σ)`. -/
@[simp]
theorem sobolevDifferentialOperatorAddCLM_ofContMDiffSection (h : t + m ≤ r)
    (hs : finrank ℝ E < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) (a : Cₛ^∞⟮𝓘(ℝ, E); K, U⟯)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts (C.ofContMDiffSection s a)
      (A.ofContMDiffSection r σ) =
        B.ofContMDiffSection t (D σ + (Q.clmApply a).clmApply σ) := by
  simp [sobolevDifferentialOperatorAddCLM_apply]

section Adjoint

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M]
  {g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V} {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ G W}
  {D' : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {m' : ℕ}
  (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
    Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ m') {r' t' : ℝ}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCoefficient :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **Adjointness of `D + Q(a, ·)` and `D' + Qᵗ(a, ·)`.** Let `D'` be a formal adjoint of `D` for
the fibre metrics `g₁` of `V` and `g₂` of `W` and the Riemannian volume, and `Qᵗ` the metric
transpose of `Q`. For a coefficient `a` of class `H^s`, the operators `D + Q(a, ·)` and
`D' + Qᵗ(a, ·)` are adjoint for the `L²` pairings of Sobolev spaces, whenever these are defined. -/
theorem sobolevMetricPairing_sobolevDifferentialOperatorAddCLM
    (hDD' : ∀ σ τ, ∫ x, g₂.inner x (τ x) (D σ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x, g₁.inner x (D' τ x) (σ x) ∂riemannianVolume 𝓘(ℝ, E) M)
    (hs : finrank ℝ E < 2 * s) (h : t + m ≤ r) (hsr : s ≤ r) (hts : t ≤ s) (h' : t' + m' ≤ r')
    (hsr' : s ≤ r') (hts' : t' ≤ s) (h₁ : 0 ≤ t' + r) (h₂ : 0 ≤ r' + t) (a : C.sobolevSpace s)
    (β : B.sobolevSpace r') (u : A.sobolevSpace r) :
    A.sobolevMetricPairing A g₁ h₁ (B.sobolevDifferentialOperatorAddCLM A C
        (g₁.transposeSection g₂ Q) hD' h' hs hsr' hts' a β) u =
      B.sobolevMetricPairing B g₂ h₂ β
        (A.sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts a u) := by
  refine adjoint_of_denseRange
    (A.continuous_sobolevDifferentialOperatorAddCLM B C Q hD h hs hsr hts)
    (B.continuous_sobolevDifferentialOperatorAddCLM A C (g₁.transposeSection g₂ Q) hD' h' hs hsr'
      hts') (C.denseRange_ofContMDiffSection s) (B.denseRange_ofContMDiffSection r')
    (A.denseRange_ofContMDiffSection r) (fun a τ σ ↦ ?_) a β u
  simp [hDD', ContMDiffRiemannianMetric.inner_transposeSection_apply]

end Adjoint

end SquareChartPartition

end TauCeti
