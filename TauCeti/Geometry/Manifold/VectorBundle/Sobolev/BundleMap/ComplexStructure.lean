/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# The complex structure of the Bessel-potential spaces of a complex vector bundle

Let `V → M` be a smooth complex vector bundle over a boundaryless manifold and `1 < p < ∞`. The
Bessel-potential space `H^{s,p}(V)` of a square chart partition of the dual-density bundle
`V →L |Λ|` (`TauCeti.SquareChartPartition.besselPotentialSpace`) is a real Banach space of
distributional sections of `V`. Multiplication by `i` in the fibres of `V` is a smooth bundle map,
so it acts on `H^{s,p}(V)` (`TauCeti.SquareChartPartition.besselPotentialMapCLM`). This file
makes this action an almost complex structure `J` on `H^{s,p}(V)`
(`TauCeti.SquareChartPartition.besselPotentialAlmostComplexStructure`, with underlying continuous
linear map `TauCeti.SquareChartPartition.besselPotentialComplexStructureL`):

* on the distributional section of a continuous section `u`, it gives the distributional section
  of `i u` (`besselPotentialToDistribution_besselPotentialComplexStructureL_of_eq_ofSection` in
  the namespace `TauCeti.SquareChartPartition`);
* `J (J u) = -u` (`besselPotentialComplexStructureL_besselPotentialComplexStructureL` in the same
  namespace);
* it does not depend on the partition: the identification of the spaces of two partitions
  (`TauCeti.SquareChartPartition.besselPotentialSpaceCongr`) is complex linear
  (`TauCeti.SquareChartPartition.besselPotentialSpaceCongr_besselPotentialComplexStructureL`).

As for the Sobolev sections of `TauCeti.SobolevSection.almostComplexStructure`, the structure is
continuous but not an isometry for the norm of `H^{s,p}(V)`, which is built from the real
components of the localizations, so `H^{s,p}(V)` is not a complex normed space.

## Main definitions

* `TauCeti.SquareChartPartition.besselPotentialComplexStructureL`: multiplication by `i` on
  `H^{s,p}(V)`.
* `TauCeti.SquareChartPartition.besselPotentialAlmostComplexStructure`: the same as an almost
  complex structure.
* `TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`: multiplication by `i` on `H^s(V)` as
  an almost complex structure.
* `TauCeti.SquareChartPartition.sobolevComplexStructureL`: the case `p = 2`, multiplication by `i`
  on the spaces `H^s(V)` of distributional sections, with square `-1`
  (`TauCeti.SquareChartPartition.sobolevComplexStructureL_sobolevComplexStructureL`).

## Main results

* `TauCeti.SquareChartPartition.sobolevComplexStructureL_sobolevSMulL`: on a compact manifold of
  dimension `n` and for `n < 2 s`, multiplication by `i` commutes with the multiplication of
  `H^s(V)` by `H^s` functions, `i (f χ) = f (i χ)`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal

namespace TauCeti.SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x))

/-- **Multiplication by `i` on `H^{s,p}`.** Let `1 < p < ∞`. Multiplication by `i` in the fibres
of the complex vector bundle `V` acts on the Bessel-potential space `H^{s,p}` of a square chart
partition `A` of the dual-density bundle of `V`, as a continuous real-linear map. An element goes
to the element representing `i` times the distributional section it represents
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialComplexStructureL`). -/
def besselPotentialComplexStructureL (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace s p :=
  A.besselPotentialMapCLM A (contMDiff_smulIEquiv_bundle (IB := I) (n := ∞)) s hp hp_top

/-- Multiplication by `i` on `H^{s,p}` represents the action of multiplication by `i` on
distributional sections. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialComplexStructureL (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A.besselPotentialToDistribution s p (A.besselPotentialComplexStructureL s hp hp_top u) =
      BundleDistribution.mapCLM (contMDiff_smulIEquiv_bundle (IB := I) (n := ∞))
        (A.besselPotentialToDistribution s p u) :=
  A.besselPotentialToDistribution_besselPotentialMapCLM A _ hp hp_top u

/-- Multiplication by `i` sends the tuple of localizations of an `H^{s,p}` distributional section
`T` of `V` to the tuple of localizations of `i T`. -/
@[simp]
theorem besselPotentialComplexStructureL_ofMemBesselPotential (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : BundleDistribution I M F V} (hT : A.MemBesselPotential s p T) :
    A.besselPotentialComplexStructureL s hp hp_top (A.ofMemBesselPotential hT) =
      A.ofMemBesselPotential
        (hT.mapCLM A (contMDiff_smulIEquiv_bundle (IB := I) (n := ∞)) hp hp_top) :=
  A.besselPotentialToDistribution_injective (by simp)

/-- If `u` represents the distributional section of a continuous section `φ` of `V`, then `i u`
represents that of `x ↦ i φ x`. -/
theorem besselPotentialToDistribution_besselPotentialComplexStructureL_of_eq_ofSection
    [SigmaCompactSpace M] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : A.besselPotentialSpace s p}
    {φ : ∀ x, V x} (hφ : Continuous fun x ↦ TotalSpace.mk' F x (φ x))
    (hu : A.besselPotentialToDistribution s p u = BundleDistribution.ofSection I F φ) :
    A.besselPotentialToDistribution s p (A.besselPotentialComplexStructureL s hp hp_top u) =
      BundleDistribution.ofSection I F fun x ↦ Complex.I • φ x := by
  rw [besselPotentialToDistribution_besselPotentialComplexStructureL, hu,
    BundleDistribution.mapCLM_ofSection _ (hφ.locallyIntegrableSection I)]
  simp

/-- **`J ∘ J = -1`.** Multiplying an element of `H^{s,p}` twice by `i` negates it. -/
@[simp]
theorem besselPotentialComplexStructureL_besselPotentialComplexStructureL (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A.besselPotentialComplexStructureL s hp hp_top
      (A.besselPotentialComplexStructureL s hp hp_top u) = -u := by
  refine A.besselPotentialToDistribution_injective (DFunLike.ext _ _ fun τ ↦ ?_)
  simp only [besselPotentialToDistribution_besselPotentialComplexStructureL,
    BundleDistribution.mapCLM_apply, map_neg, neg_apply]
  rw [← map_neg]
  congr 1
  ext x v
  simp [BundleTest.precompCLM_apply, smul_smul]

/-- **The complex structure of `H^{s,p}`.** Let `1 < p < ∞`. Multiplication by `i` in the fibres
of the complex vector bundle `V` is an almost complex structure on the Bessel-potential space
`H^{s,p}` of a square chart partition of the dual-density bundle of `V`. -/
def besselPotentialAlmostComplexStructure (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    AlmostComplexStructure (A.besselPotentialSpace s p) where
  toLinearMap := A.besselPotentialComplexStructureL s hp hp_top
  square_neg := LinearMap.ext fun u ↦
    A.besselPotentialComplexStructureL_besselPotentialComplexStructureL hp hp_top u

@[simp]
theorem besselPotentialAlmostComplexStructure_apply (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialAlmostComplexStructure s hp hp_top u =
      A.besselPotentialComplexStructureL s hp hp_top u :=
  (rfl)

/-- **The identification of the spaces of two partitions is complex linear.** Multiplication by
`i` commutes with the identification `TauCeti.SquareChartPartition.besselPotentialSpaceCongr` of
the Bessel-potential spaces of two square chart partitions, so the complex structure does not
depend on the partition. -/
@[simp]
theorem besselPotentialSpaceCongr_besselPotentialComplexStructureL
    (B : SquareChartPartition κ I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A.besselPotentialSpaceCongr B s hp hp_top (A.besselPotentialComplexStructureL s hp hp_top u) =
      B.besselPotentialComplexStructureL s hp hp_top
        (A.besselPotentialSpaceCongr B s hp hp_top u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-! ### The case `p = 2` on the Sobolev spaces `H^s` -/

section Sobolev

open BundleDistribution

variable (s) in
/-- **Multiplication by `i` on Sobolev sections** of a complex vector bundle `V`, as a continuous
real-linear map of `H^s(V)`: the case `p = 2` of
`TauCeti.SquareChartPartition.besselPotentialComplexStructureL`, stated on the spaces `H^s` of
distributional sections. -/
def sobolevComplexStructureL : A.sobolevSpace s →L[ℝ] A.sobolevSpace s :=
  A.sobolevMapCLM A (contMDiff_smulIEquiv_bundle (IB := I) (G := F) (n := ∞) (W := V)) s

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

variable (A s) in
/-- **The complex structure of `H^s`.** Multiplication by `i` in the fibres of the complex vector
bundle `V` is an almost complex structure on the space `H^s(V)` of distributional sections. -/
def sobolevAlmostComplexStructure : AlmostComplexStructure (A.sobolevSpace s) where
  toLinearMap := A.sobolevComplexStructureL s
  square_neg := LinearMap.ext sobolevComplexStructureL_sobolevComplexStructureL

/-- The almost complex structure of `H^s(V)` is multiplication by `i`. -/
@[simp]
theorem sobolevAlmostComplexStructure_apply (ψ : A.sobolevSpace s) :
    A.sobolevAlmostComplexStructure s ψ = A.sobolevComplexStructureL s ψ :=
  (rfl)

/-- Multiplication by `i` is injective on `H^s(V)`. -/
@[simp]
theorem sobolevComplexStructureL_eq_zero_iff {ψ : A.sobolevSpace s} :
    A.sobolevComplexStructureL s ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact map_zero _⟩
  rw [← neg_eq_zero, ← sobolevComplexStructureL_sobolevComplexStructureL, h, map_zero]

variable [SigmaCompactSpace M]

/-- If `ψ ∈ H^s(V)` is given by a locally integrable section `u`, then `i ψ` is given by
`x ↦ i u(x)`. -/
theorem toDistribution_sobolevComplexStructureL_of_eq_ofSection {ψ : A.sobolevSpace s}
    {u : ∀ x, V x} (hu : LocallyIntegrableSection I F u)
    (hψ : A.toDistribution s ψ = ofSection I F u) :
    A.toDistribution s (A.sobolevComplexStructureL s ψ) =
      ofSection I F fun x ↦ Complex.I • u x := by
  rw [toDistribution_sobolevComplexStructureL, hψ, mapCLM_ofSection _ hu]
  simp

/-- On smooth sections, `TauCeti.SquareChartPartition.sobolevComplexStructureL` is multiplication
by `i`. -/
@[simp]
theorem sobolevComplexStructureL_ofContMDiffSection (σ : Cₛ^∞⟮I; F, V⟯) :
    A.sobolevComplexStructureL s (A.ofContMDiffSection s σ) = A.ofContMDiffSection s
      (ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ σ) :=
  A.sobolevMapCLM_ofContMDiffSection A _ σ

end Sobolev

end TauCeti.SquareChartPartition

/-! ### Multiplication by `i` and by functions -/

namespace TauCeti.SquareChartPartition

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}

/-- Multiplication by `i` is linear over functions: `i (f χ) = f (i χ)` for `f ∈ H^s` and
`χ ∈ H^s(V)`, where `n < 2 s`. -/
theorem sobolevComplexStructureL_sobolevSMulL (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s)
    (χ : B.sobolevSpace s) :
    B.sobolevComplexStructureL s (A.sobolevSMulL B hs f χ) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s χ) := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun χ ↦ B.sobolevComplexStructureL s (A.sobolevSMulL B hs f χ) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s χ)) χ
    (isClosed_eq (B.sobolevComplexStructureL s ∘L A.sobolevSMulL B hs f).continuous
      (A.sobolevSMulL B hs f ∘L B.sobolevComplexStructureL s).continuous) fun σ ↦ ?_
  refine (A.denseRange_ofContMDiffSection s).induction_on
    (p := fun f ↦ B.sobolevComplexStructureL s (A.sobolevSMulL B hs f (B.ofContMDiffSection s σ)) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s (B.ofContMDiffSection s σ))) f
    (isClosed_eq (B.sobolevComplexStructureL s ∘L (A.sobolevSMulL B hs).flip _).continuous
      ((A.sobolevSMulL B hs).flip _).continuous) fun u ↦ ?_
  simp only [sobolevSMulL_ofContMDiffSection, sobolevComplexStructureL_ofContMDiffSection]
  congr 1
  ext x
  simp

end TauCeti.SquareChartPartition
