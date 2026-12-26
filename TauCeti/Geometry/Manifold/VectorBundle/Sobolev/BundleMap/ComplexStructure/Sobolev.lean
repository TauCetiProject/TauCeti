/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure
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

* `TauCeti.SquareChartPartition.sobolevComplexStructureL`: multiplication by `i` on `H^s(W)`.

## Main results

* `TauCeti.SquareChartPartition.toDistribution_sobolevComplexStructureL_of_eq_ofSection`: on the
  Sobolev sections given by locally integrable sections it is multiplication by `i` at each point.
* `TauCeti.SquareChartPartition.sobolevComplexStructureL_sobolevComplexStructureL`: its square is
  `-1`.
* `TauCeti.SquareChartPartition.sobolevInnerL_sobolevComplexStructureL_sobolevComplexStructureL`:
  it preserves the pointwise inner product of `H^s` sections, for a fibre metric invariant under
  multiplication by `i`.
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
def sobolevComplexStructureL : A.sobolevSpace s →L[ℝ] A.sobolevSpace s :=
  A.sobolevMapCLM A (contMDiff_smulIEquiv_bundle (IB := I) (G := F) (n := ∞) (W := W)) s

variable {A}

/-- Multiplication by `i` on `H^s` represents the action of multiplication by `i` on distributional
sections. -/
@[simp]
theorem toDistribution_sobolevComplexStructureL (ψ : A.sobolevSpace s) :
    A.toDistribution s (A.sobolevComplexStructureL s ψ) =
      mapCLM (contMDiff_smulIEquiv_bundle (IB := I) (n := ∞)) (A.toDistribution s ψ) :=
  A.toDistribution_sobolevMapCLM A _ ψ

/-- **`J ∘ J = -1`.** Multiplying an element of `H^s` twice by `i` negates it. -/
@[simp]
theorem sobolevComplexStructureL_sobolevComplexStructureL (ψ : A.sobolevSpace s) :
    A.sobolevComplexStructureL s (A.sobolevComplexStructureL s ψ) = -ψ := by
  -- It is the case `p = 2` of the complex structure of `H^{s,p}`, read through `H^{s,2} ≃ H^s`.
  set ψ' := (A.besselPotentialSpaceTwoEquivSobolevSpace s).symm ψ
  have h := congrArg (A.besselPotentialToDistribution s 2)
    (A.besselPotentialComplexStructureL_besselPotentialComplexStructureL (s := s)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top ψ')
  have hψ : A.toDistribution s ψ = A.besselPotentialToDistribution s 2 ψ' := by
    simp [ψ']
  simp only [besselPotentialToDistribution_besselPotentialComplexStructureL, map_neg] at h
  refine A.toDistribution_injective s ?_
  rw [toDistribution_sobolevComplexStructureL, toDistribution_sobolevComplexStructureL, map_neg,
    hψ, h]

/-- Multiplication by `i` is injective on `H^s(W)`. -/
@[simp]
theorem sobolevComplexStructureL_eq_zero_iff {ψ : A.sobolevSpace s} :
    A.sobolevComplexStructureL s ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact map_zero _⟩
  rw [← neg_eq_zero, ← sobolevComplexStructureL_sobolevComplexStructureL, h, map_zero]

variable [SigmaCompactSpace M]

/-- If `ψ ∈ H^s(W)` is given by a locally integrable section `u`, then `i ψ` is given by
`x ↦ i u(x)`. -/
theorem toDistribution_sobolevComplexStructureL_of_eq_ofSection {ψ : A.sobolevSpace s}
    {u : ∀ x, W x} (hu : LocallyIntegrableSection I F u)
    (hψ : A.toDistribution s ψ = ofSection I F u) :
    A.toDistribution s (A.sobolevComplexStructureL s ψ) =
      ofSection I F fun x ↦ Complex.I • u x := by
  rw [toDistribution_sobolevComplexStructureL, hψ, mapCLM_ofSection _ hu]
  simp

/-- On smooth sections, `TauCeti.SquareChartPartition.sobolevComplexStructureL` is multiplication
by `i`. -/
@[simp]
theorem sobolevComplexStructureL_ofContMDiffSection (σ : Cₛ^∞⟮I; F, W⟯) :
    A.sobolevComplexStructureL s (A.ofContMDiffSection s σ) = A.ofContMDiffSection s
      (ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ σ) :=
  A.sobolevMapCLM_ofContMDiffSection A _ σ

end Boundaryless

/-- If the fibre metric of `W` is invariant under multiplication by `i`, then
`⟪i χ, i φ⟫ = ⟪χ, φ⟫` for all `χ, φ ∈ H^s(W)`, where `n < 2 s`. -/
theorem sobolevInnerL_sobolevComplexStructureL_sobolevComplexStructureL {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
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
    A₀.sobolevInnerL A hs (A.sobolevComplexStructureL s χ) (A.sobolevComplexStructureL s φ) =
      A₀.sobolevInnerL A hs χ φ := by
  refine (A.denseRange_ofContMDiffSection s).induction_on₂
    (p := fun χ φ ↦ A₀.sobolevInnerL A hs (A.sobolevComplexStructureL s χ)
      (A.sobolevComplexStructureL s φ) = A₀.sobolevInnerL A hs χ φ)
    (isClosed_eq ((A₀.sobolevInnerL A hs).continuous₂.comp
      (((A.sobolevComplexStructureL s).continuous.comp continuous_fst).prodMk
        ((A.sobolevComplexStructureL s).continuous.comp continuous_snd)))
      (A₀.sobolevInnerL A hs).continuous₂) (fun σ τ ↦ ?_) χ φ
  simp only [sobolevComplexStructureL_ofContMDiffSection, sobolevInnerL_ofContMDiffSection]
  congr 1
  ext x
  simp [hI]

end TauCeti.SquareChartPartition
