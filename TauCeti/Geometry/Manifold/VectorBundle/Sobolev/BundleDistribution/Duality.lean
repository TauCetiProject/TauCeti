/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep

/-!
# Density duality of the bundle Bessel-potential spaces

Let `V → M` be a smooth real vector bundle with model fibre `F` over a compact manifold without
boundary modelled on `E`, and let `1 < p < ∞` and `1 / p + 1 / q = 1`. The distributional sections
of `V` are the functionals on the tests of the dual-density bundle `V →L |Λ|`, and the functionals
on the tests of `V` are the distributional sections of `V* ⊗ |Λ|`. A test `φ` of `V` is itself a
distributional section of `V`, `BundleDistribution.ofSection φ`, pairing a test `ψ` of `V →L |Λ|`
as `∫ ψ(φ)`. This file proves the **bilinear density duality**
`H^{-s,q}(V* ⊗ |Λ|) ≃ (H^{s,p}(V))*`: the element `S` of `H^{-s,q}` goes to the continuous
functional on `H^{s,p}` sending the distributional section of a test `φ` of `V` to `S φ`. No metric
and no density on `M` are involved; the density factor in `V* ⊗ |Λ|` is what makes the pairing
intrinsic.

The Bessel-potential spaces are those of square chart partitions
(`TauCeti.SquareChartPartition.besselPotentialSpace`), which do not depend on the partition up to
isomorphism. A finite bundle atlas `A` of `V` and a smooth partition of unity `ρ` subordinate to its
chart domains give partitions in the same charts and cutoffs: one of `V →L |Λ|`,
`A.dualDensitySquareChartPartition ρ hρ`, and one of `V`, `A.squareChartPartition ρ hρ`, with the
preferred frames at the centres of the charts. In these charts the localization of the
distributional section of a test `φ` of `V` along the first partition is a Schwartz function, a
fixed linear combination of the localizations of `φ` along the second partition
(`TauCeti.FiniteBundleAtlas.localization_ofSection`), with coefficients the values `b'ⱼ(eₗ)` of the
fixed basis of `F →L[ℝ] ℝ` on that of `F` and the factor `c` between the Haar measure of the fixed
basis of `E` and `volume`. The pointwise formula holds on the entire model space because both sides
vanish off the chart target (`TauCeti.FiniteBundleAtlas.ofSectionLocalization_apply`). Thus the
distributional sections of tests are `H^{s,p}` for every `s`, and their elements of `H^{s,p}` depend
continuously on the test
(`TauCeti.FiniteBundleAtlas.bundleTestToBesselPotentialSpace`).

* **Density.** The reconstruction of a tuple of Schwartz functions in one chart is the
  distributional section of a test supported in that chart
  (`TauCeti.FiniteBundleAtlas.ofSection_apply_eq_sum_re_testLocalization`), so the tests are dense
  in `H^{s,p}` (`TauCeti.FiniteBundleAtlas.denseRange_bundleTestToBesselPotentialSpace`).
* **The pairing.** Inverting the matrix `(b'ⱼ(eₗ))` turns the localizations along the first
  partition back into those along the second (with the dual basis of `(eₗ)`), and the Euclidean
  density pairing of `H^{s,p}(E, ℂ)` with `H^{-s,q}(E, ℂ)` of the components gives a bounded
  bilinear pairing `TauCeti.FiniteBundleAtlas.besselPotentialDualPairing` of `H^{s,p}` of the first
  partition with `H^{-s,q}` of the second. Paired with the distributional section of a test `φ`,
  an element `S` of `H^{-s,q}` gives the value `S φ` of the functional it represents
  (`TauCeti.FiniteBundleAtlas.besselPotentialDualPairing_bundleTestToBesselPotentialSpace`), so
  the pairing is nondegenerate in `S`.
* **Every functional is a pairing.** A continuous functional `ℓ` on `H^{s,p}`, read through the
  reconstruction on the entries of the product `∏ᵢⱼ H^{s,p}(E, ℂ)`, is a sum of real parts of
  complex functionals on `H^{s,p}(E, ℂ)` (`StrongDual.extendRCLike`), which are bounded functionals
  on Schwartz functions in the `H^{s,p}` norm and so lie in `H^{-s,q}(E, ℂ)`
  (`TemperedDistribution.memSobolev_neg_of_norm_le`). Their reconstruction along the second
  partition is `H^{-s,q}` and takes the value `ℓ φ` at every test `φ`; by density its pairing is
  `ℓ`.

The open mapping theorem then makes the pairing a continuous linear equivalence
(`TauCeti.FiniteBundleAtlas.besselPotentialDualEquiv`), and composing with the identifications of
the spaces of two partitions gives the same duality for arbitrary square chart partitions
(`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv`).

## Main declarations

* `TauCeti.FiniteBundleAtlas.localization_ofSection`: the localizations of the distributional
  section of a test.
* `TauCeti.FiniteBundleAtlas.bundleTestToBesselPotentialSpace` and
  `TauCeti.FiniteBundleAtlas.denseRange_bundleTestToBesselPotentialSpace`: the tests of `V` as a
  dense subspace of `H^{s,p}`.
* `TauCeti.SquareChartPartition.exists_denseRange_bundleTestToBesselPotentialSpace`: the same
  density for arbitrary square chart partitions.
* `TauCeti.SquareChartPartition.memBesselPotential_ofSection`: smooth sections are `H^{s,p}` with
  respect to arbitrary square chart partitions.
* `TauCeti.FiniteBundleAtlas.besselPotentialDualPairing`: the density pairing, with
  `TauCeti.FiniteBundleAtlas.besselPotentialDualPairing_bundleTestToBesselPotentialSpace`.
* `TauCeti.FiniteBundleAtlas.besselPotentialDualEquiv`: the density duality
  `H^{-s,q}(V* ⊗ |Λ|) ≃ (H^{s,p}(V))*`, with
  `TauCeti.FiniteBundleAtlas.besselPotentialDualEquiv_apply_bundleTestToBesselPotentialSpace`.
* `TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv`: the density duality for arbitrary
  square chart partitions.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the duality of `H^s` and `H^{-s}`).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Module
open scoped ENNReal Manifold ContDiff SchwartzMap Distributions BesselPotentialSpace

universe u

namespace TauCeti.FiniteBundleAtlas

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)
  (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

section Localization

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ
local notation "𝒬" => A.squareChartPartition ρ hρ

variable (E) in
/-- The factor between the Haar measure of the fixed basis of `E` and `volume`. -/
private abbrev haarFactor : ℝ :=
  (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)

/-- The localization along `A.dualDensitySquareChartPartition ρ hρ`, in the slot `(i, j)`, of the
distributional section of a test `φ` of `V`: the Schwartz function `y ↦ c χᵢ(y) b'ⱼ(φ read at y)`,
written through the localizations of `φ` along `A.squareChartPartition ρ hρ`. Here `b'ⱼ` is the
`j`-th vector of the fixed basis of `F →L[ℝ] ℝ` and `c` the factor between the Haar measure of the
fixed basis of `E` and `volume`. -/
def ofSectionLocalization (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
    BundleTest 𝓘(ℝ, E) F V →L[ℝ] 𝓢(E, ℂ) :=
  ∑ l, (haarFactor E * finBasis ℝ (F →L[ℝ] ℝ) j (finBasis ℝ F l)) • (𝒬).testLocalization i l

/-- `A.ofSectionLocalization ρ hρ i j` is the combination
`∑ₗ c b'ⱼ(eₗ) • (A.squareChartPartition ρ hρ).testLocalization i l` of the test localizations, where
`(eₗ)` and `(b'ⱼ)` are the fixed bases of `F` and `F →L[ℝ] ℝ` and `c` is the factor between the
Haar measure of the fixed basis of `E` and `volume`. -/
theorem ofSectionLocalization_def (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
    A.ofSectionLocalization ρ hρ i j =
      ∑ l, ((Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ) *
        finBasis ℝ (F →L[ℝ] ℝ) j (finBasis ℝ F l)) • (𝒬).testLocalization i l :=
  (rfl)

/-- Off the target of the `i`-th chart, `A.ofSectionLocalization ρ hρ i j φ` vanishes. -/
theorem ofSectionLocalization_apply_of_notMem (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ)))
    (φ : BundleTest 𝓘(ℝ, E) F V) {y : E} (hy : y ∉ (A.dualDensityCenterChart i).target) :
    A.ofSectionLocalization ρ hρ i j φ y = 0 := by
  have hy' : y ∉ ((𝒬).chartData i).chart.target := by simpa using hy
  simp [ofSectionLocalization, (𝒬).testLocalization_apply_of_notMem _ _ _ hy']

/-- The localization `A.ofSectionLocalization ρ hρ i j φ` is `y ↦ c χᵢ(y) b'ⱼ(φ read at y)` in the
preferred chart and frame at the centre of chart `i` (`FirstJetBundle.localRep`). Both sides vanish
off the target of the center chart. -/
theorem ofSectionLocalization_apply (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ)))
    (φ : BundleTest 𝓘(ℝ, E) F V) (y : E) :
    A.ofSectionLocalization ρ hρ i j φ y =
      (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ) *
        (𝒫).chartCutoff i y *
      (finBasis ℝ (F →L[ℝ] ℝ) j (FirstJetBundle.localRep 𝓘(ℝ, E) F φ (A.center i) y) : ℂ) := by
  by_cases hy : y ∈ (A.dualDensityCenterChart i).target
  case neg =>
    rw [A.ofSectionLocalization_apply_of_notMem ρ hρ i j φ hy,
      (𝒫).chartCutoff_apply_of_notMem (by simpa using hy), mul_zero, zero_mul]
  have hy' : y ∈ ((𝒬).chartData i).chart.target := by simpa using hy
  have hyP : y ∈ ((𝒫).chartData i).chart.target := by simpa using hy
  have hL (L : F →L[ℝ] ℝ) (v : F) :
      (L v : ℂ) = ∑ l, (L (finBasis ℝ F l) : ℂ) * ((finBasis ℝ F).repr v l : ℂ) := by
    have h := congrArg L ((finBasis ℝ F).sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  simp only [ofSectionLocalization, sum_apply, smul_apply,
    (𝒬).testLocalization_apply_of_mem _ _ _ hy', (𝒫).chartCutoff_apply_of_mem hyP,
    A.localRep_center, A.coord_def, squareChartPartition_chartData_chart,
    squareChartPartition_chartData_trivialization, squareChartPartition_cutoff,
    dualDensitySquareChartPartition_chartData_chart, dualDensitySquareChartPartition_cutoff]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [squareChartPartition_chartData_chart, A.dualDensityCenterChart_symm_apply, Complex.real_smul]
  push_cast
  ring

variable [T2Space M] [SigmaCompactSpace M]

/-- **Localizations of the distributional section of a test.** The localization along
`A.dualDensitySquareChartPartition ρ hρ`, in the slot `(i, j)`, of the distributional section of a
test `φ` of `V` is the Schwartz function `A.ofSectionLocalization ρ hρ i j φ`. -/
@[simp]
theorem localization_ofSection (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ)))
    (φ : BundleTest 𝓘(ℝ, E) F V) :
    (𝒫).localization i j (BundleDistribution.ofSection 𝓘(ℝ, E) F φ) =
      (A.ofSectionLocalization ρ hρ i j φ : 𝓢'(E, ℂ)) := by
  have hφ : LocallyIntegrableSection 𝓘(ℝ, E) F φ :=
    φ.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)
  set α := A.center i
  set v := finBasis ℝ (F →L[ℝ] ℝ) j
  -- The component of `ofSection φ` in the chart data of `𝒫` is the function `v (φ read at y)`.
  have key : ∀ p : ContMDiffSection.ChartTestData 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) ⊤,
      p.trivialization = trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) α →
      (∀ x ∈ p.chart.source, p.chart x = extChartAt 𝓘(ℝ, E) α x) →
      p.trivialization.chartComponent p.chart p.contMDiffOn_chart p.source_subset
        (BundleDistribution.ofSection 𝓘(ℝ, E) F φ) v =
      Distribution.ofFun ⟨p.chart.target, p.chart.open_target⟩
        (fun y ↦ (v (FirstJetBundle.localRep 𝓘(ℝ, E) F φ α y) : ℂ)) (finBasis ℝ E).addHaar ⊤ := by
    rintro ⟨t, c, hc, hct⟩ ht hcα
    subst ht
    exact chartComponent_ofSection c hc hct hcα hφ v
  have hcα : ∀ x ∈ ((𝒫).chartData i).chart.source,
      ((𝒫).chartData i).chart x = extChartAt 𝓘(ℝ, E) α x := fun x _ ↦ by
    simp [α, A.dualDensityCenterChart_apply]
  have hct : ((𝒫).chartData i).chart.source ⊆ (trivializationAt (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) α).baseSet := by
    simpa using ((𝒫).chartData i).source_subset
  have hloc : LocallyIntegrableOn (fun y ↦ (v (FirstJetBundle.localRep 𝓘(ℝ, E) F φ α y) : ℂ))
      ((𝒫).chartData i).chart.target (finBasis ℝ E).addHaar :=
    (Complex.ofRealCLM.comp v).locallyIntegrableOn_comp
      (hφ.locallyIntegrableOn_target ((𝒫).chartData i).chart.toPartialEquiv
        (hct.trans (baseSet_trivializationAt_dualDensity _).le) hcα)
  have hμ : (finBasis ℝ E).addHaar =
      Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) •
        (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  ext ψ
  rw [SquareChartPartition.localization_apply, key _ (by simp [α]) hcα,
    Distribution.cutoffTempered_def, Distribution.complexPairing_ofFun hloc,
    SchwartzMap.coe_apply, hμ, integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    Complex.real_smul]
  rw [A.ofSectionLocalization_apply]
  ring

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **Tests are `H^{s,p}`.** The distributional section of a test of `V` is `H^{s,p}` with respect
to `A.dualDensitySquareChartPartition ρ hρ`, for every `s` and `p`: its localizations are
Schwartz functions. -/
theorem memBesselPotential_ofSection (φ : BundleTest 𝓘(ℝ, E) F V) :
    (𝒫).MemBesselPotential s p (BundleDistribution.ofSection 𝓘(ℝ, E) F φ) := by
  refine SquareChartPartition.memBesselPotential_iff.2 fun i j ↦ ?_
  rw [A.localization_ofSection ρ hρ i j φ]
  simpa using (SchwartzMap.toBesselPotentialSpaceCLM s p
    (A.ofSectionLocalization ρ hρ i j φ)).memSobolev_toDistr

/-- **Tests in `H^{s,p}`.** The continuous linear map sending a test `φ` of `V` to the element of
the Bessel-potential space `H^{s,p}` of `A.dualDensitySquareChartPartition ρ hρ` representing its
distributional section
(`TauCeti.FiniteBundleAtlas.besselPotentialToDistribution_bundleTestToBesselPotentialSpace`). -/
def bundleTestToBesselPotentialSpace :
    BundleTest 𝓘(ℝ, E) F V →L[ℝ] (𝒫).besselPotentialSpace s p :=
  (ContinuousLinearMap.pi fun k ↦ ((SchwartzMap.toBesselPotentialSpaceCLM s p).restrictScalars ℝ :
      𝓢(E, ℂ) →L[ℝ] H^{s, p}(E, ℂ)) ∘L A.ofSectionLocalization ρ hρ k.1 k.2).codRestrict _
    fun φ ↦ ((𝒫).mem_besselPotentialSpace_iff_exists_localization).2
      ⟨BundleDistribution.ofSection 𝓘(ℝ, E) F φ, fun k ↦ by
        simp [A.localization_ofSection ρ hρ k.1 k.2 φ]⟩

/-- The components of a test of `V` sent to `H^{s,p}` are the Schwartz functions
`A.ofSectionLocalization ρ hρ i j φ`. -/
@[simp]
theorem bundleTestToBesselPotentialSpace_apply (φ : BundleTest 𝓘(ℝ, E) F V)
    (k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) :
    (A.bundleTestToBesselPotentialSpace ρ hρ s p φ).val k =
      SchwartzMap.toBesselPotentialSpaceCLM s p (A.ofSectionLocalization ρ hρ k.1 k.2 φ) :=
  (rfl)

/-- A test of `V` sent to `H^{s,p}` represents its distributional section. -/
@[simp]
theorem besselPotentialToDistribution_bundleTestToBesselPotentialSpace
    (φ : BundleTest 𝓘(ℝ, E) F V) :
    (𝒫).besselPotentialToDistribution s p (A.bundleTestToBesselPotentialSpace ρ hρ s p φ) =
      BundleDistribution.ofSection 𝓘(ℝ, E) F φ := by
  refine (𝒫).ext_localization fun i j ↦ ?_
  rw [(𝒫).localization_besselPotentialToDistribution _ (i, j),
    bundleTestToBesselPotentialSpace_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    A.localization_ofSection ρ hρ i j φ]

/-! ### Density of the tests -/

/-- The real bilinear map `(z, w) ↦ (Re z Re w) • v`. -/
private def reMulSmul (v : F) : ℂ →L[ℝ] ℂ →L[ℝ] F :=
  ContinuousLinearMap.compL ℝ ℂ ℝ F (ContinuousLinearMap.toSpanSingleton ℝ v) ∘L
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.reCLM Complex.reCLM

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem reMulSmul_apply (v : F) (z w : ℂ) : reMulSmul v z w = (z.re * w.re) • v :=
  (rfl)

/-- The test of `V` supported in chart `i` reading as `y ↦ χᵢ(y) c⁻¹ ∑ⱼ Re gⱼ(y) eⱼ` in the chart
and frame of `A.squareChartPartition ρ hρ`, where `eⱼ` are the predual vectors of the fixed basis
of `F →L[ℝ] ℝ` and `c` is the factor between the Haar measure of the fixed basis of `E` and
`volume`. -/
private def chartTest (i : Fin A.n) (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → 𝓢(E, ℂ)) :
    BundleTest 𝓘(ℝ, E) F V :=
  ((𝒬).chartData i).trivialization.chartTestCLM ((𝒬).chartData i).chart
    ((𝒬).chartData i).contMDiffOn_chart ((𝒬).chartData i).source_subset
    (∑ j, TestFunction.bilinLeftCLM
      (reMulSmul ((haarFactor E)⁻¹ • (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j))
      ((g j).smooth ⊤) ((𝒬).chartCutoff i))

private theorem ofSection_chartTest (i : Fin A.n) (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → 𝓢(E, ℂ)) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (A.chartTest ρ hρ i g) =
      ∑ j, (𝒫).reconstruction (Pi.single (i, j) (g j : 𝓢'(E, ℂ))) := by
  have hs : LocallyIntegrableSection 𝓘(ℝ, E) F (A.chartTest ρ hρ i g) :=
    (A.chartTest ρ hρ i g).contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)
  -- The value of the test at a point of the chart source.
  have hval (x : M) (hx : x ∈ (A.dualDensityCenterChart i).source) :
      A.chartTest ρ hρ i g x = (trivializationAt F V (A.center i)).symmL ℝ x
        (((A.squareChartPartition ρ hρ).chartCutoff i (A.chart i x)).re •
          (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (haarFactor E)⁻¹ (fun j ↦ g j)
            (A.chart i x)) := by
    rw [chartTest, Bundle.Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ (by simpa using hx)]
    simp only [squareChartPartition_chartData_trivialization, squareChartPartition_chartData_chart,
      A.dualDensityCenterChart_apply_eq_chart, FunLike.coe_sum, Finset.sum_apply,
      TestFunction.bilinLeftCLM_apply, reMulSmul_apply, Basis.sumReSmulPredualVector_apply,
      Finset.smul_sum, smul_smul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  have hcut (x : M) (hx : x ∈ (A.dualDensityCenterChart i).source) :
      (A.squareChartPartition ρ hρ).chartCutoff i (A.chart i x) = ρ.sqrtNormalized i x := by
    rw [← A.dualDensityCenterChart_apply_eq_chart,
      SquareChartPartition.chartCutoff_apply_of_mem _
        (by simpa using (A.dualDensityCenterChart i).map_source hx)]
    simp only [squareChartPartition_chartData_chart, squareChartPartition_cutoff,
      (A.dualDensityCenterChart i).left_inv hx]
  have h0 (x : M) (hx : x ∉ A.dom i) : A.chartTest ρ hρ i g x = 0 := by
    by_cases hxs : x ∈ (A.dualDensityCenterChart i).source
    · have hρx : ρ.sqrtNormalized i x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ.tsupport_sqrtNormalized_subset i h)
      rw [hval x hxs, hcut x hxs, hρx]
      simp
    · rw [chartTest, Bundle.Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _
        (by simpa using hxs)]
  have hcoord : A.coord i (A.chartTest ρ hρ i g) =ᵐ[volume.restrict (A.image i)] fun y ↦
      ((A.dualDensitySquareChartPartition ρ hρ).chartCutoff i y).re •
        (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (haarFactor E)⁻¹
          (fun j ↦ ⇑((g j).toLp 2 (volume : Measure E))) y := by
    have hae : ∀ᵐ y ∂(volume : Measure E), ∀ j, (g j).toLp 2 volume y = g j y :=
      ae_all_iff.2 fun j ↦ (g j).coeFn_toLp two_ne_zero volume
    filter_upwards [ae_restrict_mem (A.image i).isOpen.measurableSet, ae_restrict_of_ae hae]
      with y hyi hy
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hyi
    have hxs := A.dom_subset_dualDensityCenterChart_source i hx
    have hb := A.dom_subset_baseSet i hx
    rw [A.coord_def, (A.chart i).left_inv (A.dom_subset_chart_source i hx), hval x hxs,
      chartCutoff_squareChartPartition_apply, Bundle.Trivialization.symmL_apply _ hb,
      Bundle.Trivialization.apply_mk_symm _ hb]
    simp only [Basis.sumReSmulPredualVector_apply, hy]
  ext φ'
  rw [A.ofSection_apply_eq_sum_re_testLocalization ρ hρ hs h0 hcoord φ']
  simp [(𝒫).reconstruction_single_apply]

/-- **Tests are dense in `H^{s,p}`.** Let `1 < p < ∞`. The distributional sections of the tests of
`V` are dense in the Bessel-potential space `H^{s,p}` of
`A.dualDensitySquareChartPartition ρ hρ`: the reconstruction of a tuple of Schwartz functions is the
distributional section of a test. -/
theorem denseRange_bundleTestToBesselPotentialSpace (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    DenseRange (A.bundleTestToBesselPotentialSpace ρ hρ s p) := by
  refine ((𝒫).denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s hp
    hp_top).mono ?_
  rintro _ ⟨G, rfl⟩
  refine ⟨∑ i, A.chartTest ρ hρ i fun j ↦ G (i, j), (𝒫).besselPotentialToDistribution_injective ?_⟩
  rw [map_sum, map_sum,
    SquareChartPartition.besselPotentialToDistribution_besselPotentialReconstruction]
  simp only [besselPotentialToDistribution_bundleTestToBesselPotentialSpace, ofSection_chartTest,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ (𝒫).reconstruction (Pi.single (i, j) _)),
    ← map_sum]
  simp only [Prod.mk.eta, Finset.univ_sum_single]

/-! ### The density pairing -/

variable {s p} {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The localizations of a test `φ` along `A.squareChartPartition ρ hρ` are recovered from the
localizations of its distributional section along `A.dualDensitySquareChartPartition ρ hρ`. -/
private theorem sum_smul_ofSectionLocalization (i : Fin A.n) (l : Fin (finrank ℝ F))
    (φ : BundleTest 𝓘(ℝ, E) F V) :
    ∑ j, ((haarFactor E)⁻¹ * (finBasis ℝ (F →L[ℝ] ℝ)).repr
        (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord l)) j) •
      A.ofSectionLocalization ρ hρ i j φ = (𝒬).testLocalization i l φ := by
  have hc : haarFactor E ≠ 0 :=
    (NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)).ne'
  have hcoef (l' : Fin (finrank ℝ F)) :
      ∑ j, (haarFactor E)⁻¹ * (finBasis ℝ (F →L[ℝ] ℝ)).repr
          (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord l)) j *
        (haarFactor E * finBasis ℝ (F →L[ℝ] ℝ) j (finBasis ℝ F l')) =
        if l = l' then 1 else 0 := by
    rw [← (finBasis ℝ (F →L[ℝ] ℝ)).sum_repr_coord_mul_apply (finBasis ℝ F) l l']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  simp only [ofSectionLocalization, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hcoef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The real part of the density pairing of `H^{s,p}(E, ℂ)` with `H^{-s,q}(E, ℂ)`, as a real
bilinear map. -/
private def rePairing (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    H^{s, p}(E, ℂ) →L[ℝ] H^{-s, q}(E, ℂ) →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ _ ℂ ℝ Complex.reCLM ∘L
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).besselPotentialPairing s p q
      ).bilinearRestrictScalars ℝ ℝ

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem rePairing_apply (u : H^{s, p}(E, ℂ)) (w : H^{-s, q}(E, ℂ)) :
    rePairing s p q u w =
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).besselPotentialPairing s p q u w).re :=
  (rfl)

variable (s p q) in
/-- The density pairing on the products of Euclidean Bessel-potential spaces: the pairing
`∑ᵢⱼₗ c⁻¹ eₗ*(b'ⱼ) Re ⟨uᵢⱼ, wᵢₗ⟩`, where `eₗ*` is the `l`-th vector of the dual basis of the fixed
basis of `F` and `(b'ⱼ)` the fixed basis of `F →L[ℝ] ℝ`. -/
private def productPairing :
    (Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ)) → H^{s, p}(E, ℂ)) →L[ℝ]
      (Fin A.n × Fin (finrank ℝ F) → H^{-s, q}(E, ℂ)) →L[ℝ] ℝ :=
  ∑ k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ)), ∑ l : Fin (finrank ℝ F),
    ((haarFactor E)⁻¹ * (finBasis ℝ (F →L[ℝ] ℝ)).repr
        (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord l)) k.2) •
      (rePairing s p q).bilinearComp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ H^{s, p}(E, ℂ)) k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ H^{-s, q}(E, ℂ)) (k.1, l))

variable (s p q) in
/-- **The density pairing** of the Bessel-potential space `H^{s,p}` of
`A.dualDensitySquareChartPartition ρ hρ`, made of distributional sections of `V`, with the
Bessel-potential space `H^{-s,q}` of `A.squareChartPartition ρ hρ`, made of functionals on the tests
of `V`, that is of distributional sections of `V* ⊗ |Λ|`. On the distributional section of a test
`φ` of `V` it is the value at `φ` of the functional
(`TauCeti.FiniteBundleAtlas.besselPotentialDualPairing_bundleTestToBesselPotentialSpace`). For
`1 < p < ∞` the tests are dense
(`TauCeti.FiniteBundleAtlas.denseRange_bundleTestToBesselPotentialSpace`), so this characterizes
it. -/
def besselPotentialDualPairing :
    (𝒫).besselPotentialSpace s p →L[ℝ] (𝒬).besselPotentialSpace (-s) q →L[ℝ] ℝ :=
  (A.productPairing s p q).bilinearComp ((𝒫).besselPotentialSpace s p).subtypeL
    ((𝒬).besselPotentialSpace (-s) q).subtypeL

/-- **The density pairing on tests.** Paired with the distributional section of a test `φ` of `V`,
an element `S` of the Bessel-potential space `H^{-s,q}` of `A.squareChartPartition ρ hρ` gives the
value at `φ` of the functional it represents. -/
@[simp]
theorem besselPotentialDualPairing_bundleTestToBesselPotentialSpace
    (φ : BundleTest 𝓘(ℝ, E) F V) (S : (𝒬).besselPotentialSpace (-s) q) :
    A.besselPotentialDualPairing ρ hρ s p q (A.bundleTestToBesselPotentialSpace ρ hρ s p φ) S =
      (𝒬).besselPotentialToDistribution (-s) q S φ := by
  simp only [besselPotentialDualPairing, productPairing, ContinuousLinearMap.bilinearComp_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply,
    bundleTestToBesselPotentialSpace_apply, rePairing_apply,
    ← BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing_left, smul_eq_mul]
  rw [SquareChartPartition.besselPotentialToDistribution_apply,
    SquareChartPartition.reconstruction_apply]
  simp only [← A.sum_smul_ofSectionLocalization ρ hρ _ _ φ, map_sum, ← Complex.coe_smul, map_smul,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

variable (s p q) in
/-- **The density pairing is nondegenerate on `H^{-s,q}`.** An element of the Bessel-potential space
`H^{-s,q}` of `A.squareChartPartition ρ hρ` pairing to zero with every element of `H^{s,p}` is zero:
it vanishes on every test. -/
theorem besselPotentialDualPairing_flip_injective :
    Function.Injective (A.besselPotentialDualPairing ρ hρ s p q).flip := fun S S' h ↦
  (𝒬).besselPotentialToDistribution_injective <| DFunLike.ext _ _ fun φ ↦ by
    simpa [besselPotentialDualPairing_bundleTestToBesselPotentialSpace] using
      congrArg (fun L ↦ L (A.bundleTestToBesselPotentialSpace ρ hρ s p φ)) h

variable (s p q) in
/-- **Every functional on `H^{s,p}` is a density pairing.** Let `1 < p < ∞`. Every continuous
linear functional `ℓ` on the Bessel-potential space `H^{s,p}` of
`A.dualDensitySquareChartPartition ρ hρ` is the density pairing with an element of the
Bessel-potential space `H^{-s,q}` of `A.squareChartPartition ρ hρ`: the functional `φ ↦ ℓ φ` on
tests is the reconstruction of `H^{-s,q}` tempered distributions given by Euclidean duality, and
the tests are dense. -/
theorem besselPotentialDualPairing_flip_surjective (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Function.Surjective (A.besselPotentialDualPairing ρ hρ s p q).flip := by
  intro ℓ
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  -- `ℓ` read on a single entry of the product of Euclidean spaces, through the reconstruction.
  let lam (k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) : StrongDual ℝ H^{s, p}(E, ℂ) :=
    ℓ ∘L (𝒫).besselPotentialReconstruction s hp hp_top ∘L
      ContinuousLinearMap.single ℝ (fun _ ↦ H^{s, p}(E, ℂ)) k
  let μ (k : Fin A.n × Fin (finrank ℝ F)) : StrongDual ℝ H^{s, p}(E, ℂ) :=
    ∑ j, (haarFactor E * finBasis ℝ (F →L[ℝ] ℝ) j (finBasis ℝ F k.2)) • lam (k.1, j)
  let w (k : Fin A.n × Fin (finrank ℝ F)) : 𝓢'(E, ℂ) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
      ((StrongDual.extendRCLike (𝕜 := ℂ) (μ k)) ∘L SchwartzMap.toBesselPotentialSpaceCLM s p)
  have hw (k : Fin A.n × Fin (finrank ℝ F)) : (w k).MemSobolev (-s) q :=
    TemperedDistribution.memSobolev_neg_of_norm_le hp_top
      (C := ‖StrongDual.extendRCLike (𝕜 := ℂ) (μ k)‖) fun ψ ↦
        (StrongDual.extendRCLike (𝕜 := ℂ) (μ k)).le_opNorm _
  have hS := (𝒬).memBesselPotential_reconstruction hq hq_top hw
  refine ⟨(𝒬).ofMemBesselPotential hS, DFunLike.coe_injective
    ((A.denseRange_bundleTestToBesselPotentialSpace ρ hρ s p hp hp_top).equalizer
      (ContinuousLinearMap.continuous _) ℓ.continuous (funext fun φ ↦ ?_))⟩
  simp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
    besselPotentialDualPairing_bundleTestToBesselPotentialSpace,
    SquareChartPartition.besselPotentialToDistribution_ofMemBesselPotential,
    SquareChartPartition.reconstruction_apply]
  rw [← (𝒫).besselPotentialReconstruction_coe s hp hp_top
    (A.bundleTestToBesselPotentialSpace ρ hρ s p φ)]
  have hlam (k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) (x : H^{s, p}(E, ℂ)) :
      ℓ ((𝒫).besselPotentialReconstruction s hp hp_top (Pi.single k x)) = lam k x := by
    simp only [lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  have hof (k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      lam k (SchwartzMap.toBesselPotentialSpaceCLM s p (A.ofSectionLocalization ρ hρ k.1 k.2 φ)) =
        ∑ l, (haarFactor E * finBasis ℝ (F →L[ℝ] ℝ) k.2 (finBasis ℝ F l)) *
          lam k (SchwartzMap.toBesselPotentialSpaceCLM s p ((𝒬).testLocalization k.1 l φ)) := by
    have h (ψ : 𝓢(E, ℂ)) : lam k (SchwartzMap.toBesselPotentialSpaceCLM s p ψ) =
        (lam k ∘L (SchwartzMap.toBesselPotentialSpaceCLM s p).restrictScalars ℝ) ψ := by
      rw [ContinuousLinearMap.comp_apply (lam k), ContinuousLinearMap.coe_restrictScalars']
    simp only [h, ofSectionLocalization, sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
  have hw' (k : Fin A.n × Fin (finrank ℝ F)) (ψ : 𝓢(E, ℂ)) :
      (w k ψ).re = ∑ j, (haarFactor E * finBasis ℝ (F →L[ℝ] ℝ) j (finBasis ℝ F k.2)) *
        lam (k.1, j) (SchwartzMap.toBesselPotentialSpaceCLM s p ψ) := by
    have hwk : w k ψ =
        StrongDual.extendRCLike (𝕜 := ℂ) (μ k) (SchwartzMap.toBesselPotentialSpaceCLM s p ψ) := by
      simp only [w, ContinuousLinearMap.toPointwiseConvergenceCLM_apply]
      exact ContinuousLinearMap.comp_apply _ _ _
    rw [hwk, ← RCLike.re_to_complex, StrongDual.re_extendRCLike_apply]
    simp only [μ, sum_apply, smul_apply, smul_eq_mul]
  rw [← Finset.univ_sum_single (A.bundleTestToBesselPotentialSpace ρ hρ s p φ :
    Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ)) → H^{s, p}(E, ℂ)), map_sum, map_sum]
  simp only [hw', hlam, bundleTestToBesselPotentialSpace_apply, hof, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

variable (s p q) in
/-- **Density duality of the bundle Bessel-potential spaces.** Let `1 < p < ∞` and
`1 / p + 1 / q = 1`. The density pairing identifies the Bessel-potential space `H^{-s,q}` of
`A.squareChartPartition ρ hρ`, made of distributional sections of `V* ⊗ |Λ|`, with the continuous
dual of the Bessel-potential space `H^{s,p}` of `A.dualDensitySquareChartPartition ρ hρ`, made of
distributional sections of `V`: an element `S` goes to the continuous extension of the functional
sending the distributional section of a test `φ` of `V` to the value at `φ` of the functional
represented by `S`
(`TauCeti.FiniteBundleAtlas.besselPotentialDualEquiv_apply_bundleTestToBesselPotentialSpace`). -/
def besselPotentialDualEquiv (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    (𝒬).besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ ((𝒫).besselPotentialSpace s p) :=
  ContinuousLinearEquiv.ofBijective (σ := RingHom.id ℝ) (E := (𝒬).besselPotentialSpace (-s) q)
    (F := StrongDual ℝ ((𝒫).besselPotentialSpace s p))
    (A.besselPotentialDualPairing ρ hρ s p q).flip
    (LinearMap.ker_eq_bot.2 (A.besselPotentialDualPairing_flip_injective ρ hρ s p q))
    (LinearMap.range_eq_top.2 (A.besselPotentialDualPairing_flip_surjective ρ hρ s p q hp hp_top))

variable (s p q) in
/-- `A.besselPotentialDualEquiv ρ hρ s p q hp hp_top S` is the density pairing with `S`. -/
@[simp]
theorem besselPotentialDualEquiv_apply (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (S : (𝒬).besselPotentialSpace (-s) q) (T : (𝒫).besselPotentialSpace s p) :
    A.besselPotentialDualEquiv ρ hρ s p q hp hp_top S T =
      A.besselPotentialDualPairing ρ hρ s p q T S := by
  simp only [besselPotentialDualEquiv, ContinuousLinearEquiv.coeFn_ofBijective,
    ContinuousLinearMap.flip_apply]

variable (s p q) in
/-- The functional on `H^{s,p}` given by `S` takes, on the distributional section of a test `φ` of
`V`, the value at `φ` of the functional represented by `S`. -/
theorem besselPotentialDualEquiv_apply_bundleTestToBesselPotentialSpace (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (S : (𝒬).besselPotentialSpace (-s) q) (φ : BundleTest 𝓘(ℝ, E) F V) :
    A.besselPotentialDualEquiv ρ hρ s p q hp hp_top S
        (A.bundleTestToBesselPotentialSpace ρ hρ s p φ) =
      (𝒬).besselPotentialToDistribution (-s) q S φ := by
  rw [besselPotentialDualEquiv_apply, besselPotentialDualPairing_bundleTestToBesselPotentialSpace]

end Localization

end TauCeti.FiniteBundleAtlas

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Density duality for arbitrary square chart partitions.** Let `M` be compact, `1 < p < ∞` and
`1 / p + 1 / q = 1`. For square chart partitions `B` of the dual-density bundle `V →L |Λ|` and `C`
of `V`, the Bessel-potential space `H^{-s,q}` of `C`, made of distributional sections of
`V* ⊗ |Λ|`, is isomorphic to the continuous dual of the Bessel-potential space `H^{s,p}` of `B`,
made of distributional sections of `V`, through an isomorphism under which `S` pairs with the
element of `H^{s,p}` representing the distributional section of a test `φ` of `V` as the value at
`φ` of the functional represented by `S`. Since tests are dense, this determines the isomorphism. -/
theorem exists_besselPotentialDualEquiv
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) F V) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ e : C.besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ (B.besselPotentialSpace s p),
      ∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V),
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
          e S T = C.besselPotentialToDistribution (-s) q S φ := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  obtain ⟨A, -⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := E) (F := F) (V := V)
    (fun _ ↦ univ) (fun _ ↦ isOpen_univ) fun _ ↦ mem_univ _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun y _ ↦ A.iUnion_dom.symm ▸ mem_univ y
  refine ⟨(C.besselPotentialSpaceCongr (A.squareChartPartition ρ hρ) (-s) hq hq_top).trans
      ((A.besselPotentialDualEquiv ρ hρ s p q hp hp_top).trans
        (((A.dualDensitySquareChartPartition ρ hρ).besselPotentialSpaceCongr B s hp
          hp_top).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))), fun S T φ hT ↦ ?_⟩
  have hι : ((A.dualDensitySquareChartPartition ρ hρ).besselPotentialSpaceCongr B s hp
      hp_top).symm T = A.bundleTestToBesselPotentialSpace ρ hρ s p φ :=
    (A.dualDensitySquareChartPartition ρ hρ).besselPotentialToDistribution_injective (by
      rw [besselPotentialSpaceCongr_symm,
        besselPotentialToDistribution_besselPotentialSpaceCongr_apply, hT,
        FiniteBundleAtlas.besselPotentialToDistribution_bundleTestToBesselPotentialSpace])
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, hι,
    FiniteBundleAtlas.besselPotentialDualEquiv_apply_bundleTestToBesselPotentialSpace,
    besselPotentialToDistribution_besselPotentialSpaceCongr_apply]

/-- **Tests are dense in `H^{s,p}` for arbitrary square chart partitions.** Let `M` be compact and
`1 < p < ∞`. For a square chart partition `B` of the dual-density bundle `V →L |Λ|`, there is a
continuous linear map with dense range from the tests of `V` to the Bessel-potential space `H^{s,p}`
of `B`, sending each test to the element representing its distributional section. -/
theorem exists_denseRange_bundleTestToBesselPotentialSpace
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ ι : BundleTest 𝓘(ℝ, E) F V →L[ℝ] B.besselPotentialSpace s p, DenseRange ι ∧
      ∀ φ, B.besselPotentialToDistribution s p (ι φ) =
        BundleDistribution.ofSection 𝓘(ℝ, E) F φ := by
  obtain ⟨A, -⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := E) (F := F) (V := V)
    (fun _ ↦ univ) (fun _ ↦ isOpen_univ) fun _ ↦ mem_univ _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun y _ ↦ A.iUnion_dom.symm ▸ mem_univ y
  let e := (A.dualDensitySquareChartPartition ρ hρ).besselPotentialSpaceCongr B s hp hp_top
  refine ⟨e.toContinuousLinearMap ∘L A.bundleTestToBesselPotentialSpace ρ hρ s p, ?_, fun φ ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact e.surjective.denseRange.comp
      (A.denseRange_bundleTestToBesselPotentialSpace ρ hρ s p hp hp_top) e.continuous
  · simp [e]

/-- **Smooth sections are `H^{s,p}`.** Let `M` be compact and `1 < p < ∞`. The distributional
section of a smooth section of `V` is `H^{s,p}` of every real order `s`, with respect to every
square chart partition of the dual-density bundle `V →L |Λ|`. -/
theorem memBesselPotential_ofSection
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.MemBesselPotential s p (BundleDistribution.ofSection 𝓘(ℝ, E) F u) := by
  obtain ⟨ι, -, hι⟩ := B.exists_denseRange_bundleTestToBesselPotentialSpace s hp hp_top
  have h := hι (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V u)
  rw [show (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V u : ∀ x, V x) = u from
    funext (BundleTest.ofCompactSpace_apply u)] at h
  exact h ▸ B.memBesselPotential_besselPotentialToDistribution _

end TauCeti.SquareChartPartition
