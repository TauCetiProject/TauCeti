/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct

/-!
# Multiplication by `i` on Sobolev sections of a complex vector bundle

Let `W → M` be a complex vector bundle over a manifold without boundary, smooth as a real bundle.
Multiplication by `i` on the fibres is a smooth real bundle map, so it acts on the Sobolev spaces
`H^s(W)` for every real order `s`, as a continuous real-linear map whose square is `-1`. This is
the case `p = 2` of `TauCeti.SquareChartPartition.besselPotentialComplexStructureL`, stated on the
spaces `H^s` of distributional sections, where the pointwise products of
`TauCeti.SquareChartPartition.sobolevInnerL` live.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevSMulI`: multiplication by `i` on `H^s(W)`.

## Main results

* `TauCeti.SquareChartPartition.toDistribution_sobolevSMulI`: on the Sobolev sections given by
  locally integrable sections it is multiplication by `i` at each point.
* `TauCeti.SquareChartPartition.sobolevSMulI_sobolevSMulI`: its square is `-1`.
* `TauCeti.SquareChartPartition.sobolevInnerL_sobolevSMulI_sobolevSMulI`: it preserves the pointwise
  inner product of `H^s` sections, for a fibre metric invariant under multiplication by `i`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {κ : Type*} [Fintype κ] {s : ℝ}

section Boundaryless

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [∀ x, ContinuousConstSMul ℂ (W x)]
  [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W] [ContMDiffVectorBundle ∞ F W I]
  (A : SquareChartPartition κ I (F →L[ℝ] ℝ) fun x : M ↦ W x →L[ℝ] DensityBundle I M x)

variable (s) in
/-- **Multiplication by `i` on Sobolev sections** of a complex vector bundle `W`, as a continuous
real-linear map of `H^s(W)`. -/
def sobolevSMulI : A.sobolevSpace s →L[ℝ] A.sobolevSpace s :=
  A.sobolevMapCLM A (contMDiff_smulIEquiv_bundle (IB := I) (G := F) (n := ∞) (W := W)) s

variable {A} [SigmaCompactSpace M]

/-- If `ψ ∈ H^s(W)` is given by a locally integrable section `u`, then `i ψ` is given by
`x ↦ i u(x)`. -/
theorem toDistribution_sobolevSMulI {ψ : A.sobolevSpace s} {u : ∀ x, W x}
    (hu : LocallyIntegrableSection I F u) (hψ : A.toDistribution s ψ = ofSection I F u) :
    A.toDistribution s (A.sobolevSMulI s ψ) = ofSection I F fun x ↦ Complex.I • u x := by
  rw [sobolevSMulI, A.toDistribution_sobolevMapCLM, hψ, mapCLM_ofSection _ hu]
  simp

/-- On smooth sections, `TauCeti.SquareChartPartition.sobolevSMulI` is multiplication by `i`. -/
@[simp]
theorem sobolevSMulI_ofContMDiffSection (σ : Cₛ^∞⟮I; F, W⟯) :
    A.sobolevSMulI s (A.ofContMDiffSection s σ) = A.ofContMDiffSection s
      (ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ σ) := by
  refine A.toDistribution_injective s ?_
  rw [toDistribution_sobolevSMulI (σ.contMDiff.continuous.locallyIntegrableSection _)
    (A.toDistribution_ofContMDiffSection s σ), toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

/-- Multiplying by `i` twice is `-1`. -/
@[simp]
theorem sobolevSMulI_sobolevSMulI (ψ : A.sobolevSpace s) :
    A.sobolevSMulI s (A.sobolevSMulI s ψ) = -ψ := by
  refine (A.denseRange_ofContMDiffSection s).induction_on
    (p := fun ψ ↦ A.sobolevSMulI s (A.sobolevSMulI s ψ) = -ψ) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun σ ↦ ?_
  rw [sobolevSMulI_ofContMDiffSection, sobolevSMulI_ofContMDiffSection, ← map_neg]
  congr 1
  ext x
  simp [smul_smul]

/-- Multiplication by `i` is injective on `H^s(W)`. -/
@[simp]
theorem sobolevSMulI_eq_zero_iff {ψ : A.sobolevSpace s} : A.sobolevSMulI s ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact map_zero _⟩
  rw [← neg_eq_zero, ← sobolevSMulI_sobolevSMulI, h, map_zero]

end Boundaryless

/-- If the fibre metric of `W` is invariant under multiplication by `i`, then
`⟪i χ, i φ⟫ = ⟪χ, φ⟫` for all `χ, φ ∈ H^s(W)`, where `n < 2 s`. -/
theorem sobolevInnerL_sobolevSMulI_sobolevSMulI {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    {W : M → Type*} [TopologicalSpace (TotalSpace F W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W]
    [VectorBundle ℝ F W] [VectorBundle ℂ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W] {ι : Type*} [Fintype ι]
    {A₀ : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
      fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
    {A : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
    (hI : ∀ x (v w : W x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)
    (hs : Module.finrank ℝ E < 2 * s) (χ φ : A.sobolevSpace s) :
    A₀.sobolevInnerL A hs (A.sobolevSMulI s χ) (A.sobolevSMulI s φ) =
      A₀.sobolevInnerL A hs χ φ := by
  refine (A.denseRange_ofContMDiffSection s).induction_on₂
    (p := fun χ φ ↦ A₀.sobolevInnerL A hs (A.sobolevSMulI s χ) (A.sobolevSMulI s φ) =
      A₀.sobolevInnerL A hs χ φ)
    (isClosed_eq ((A₀.sobolevInnerL A hs).continuous₂.comp
      (((A.sobolevSMulI s).continuous.comp continuous_fst).prodMk
        ((A.sobolevSMulI s).continuous.comp continuous_snd)))
      (A₀.sobolevInnerL A hs).continuous₂) (fun σ τ ↦ ?_) χ φ
  simp only [sobolevSMulI_ofContMDiffSection, sobolevInnerL_ofContMDiffSection]
  congr 1
  ext x
  simp [hI]

end TauCeti.SquareChartPartition
