/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.BesselPotential
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas

/-!
# Distributional `H^{k,p}` sections are `W^{k,p}` sections

Let `M` be a compact smooth Hausdorff manifold without boundary modelled on a finite-dimensional
real inner product space `E`, let `V → M` be a smooth real vector bundle with finite-dimensional
model fibre `F`, let `1 < p < ∞` and let `k` be a natural number. The distributional section of
every element of the space `W^{k,p}(V)` of `TauCeti.SobolevSection A volume p k`, whose chart
readings have weak derivatives of order at most `k` in `Lᵖ`, is `H^{k,p}` with respect to every
square chart partition of the dual-density bundle
(`TauCeti.SobolevSection.memBesselPotential_toBundleDistribution`). This file proves the converse:
every distributional section of `V` that is `H^{k,p}` is the distributional section of an element
of `W^{k,p}(V)` (`TauCeti.SobolevSection.exists_toBundleDistribution_eq_of_memBesselPotential`).
So the two Sobolev scales of integer order agree, and the continuous injection
`W^{k,p}(V) → H^{k,p}(V)` (`TauCeti.SobolevSection.toBesselPotentialSpace`) is an isomorphism of
Banach spaces (`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`), with equivalent norms.

The construction needs extension by zero from one chart at order `k`
(`TauCeti.SobolevSection.HasExtensionByZero`): a tuple of `W^{k,p}` functions on a chart image
vanishing off a closed subset of the chart domain is the chart reading of an element of
`W^{k,p}(V)`. Over surfaces this holds for every order
(`TauCeti.SobolevSection.hasExtensionByZero`), and the comparison is unconditional
(`TauCeti.SobolevSection.memBesselPotential_iff_exists_toBundleDistribution_eq`).

## The argument

Fix a smooth partition of unity `ρ` subordinate to the chart domains of `A`, and the square chart
partition of the dual-density bundle built from the square roots of `ρ`. A distributional section
`T` is the sum of its reconstructed localizations
(`TauCeti.SquareChartPartition.reconstruction_localization`). Each localization is a Euclidean
tempered distribution in `H^{k,p} ⊆ Lᵖ`, hence the distribution of an `Lᵖ` function `g`, and by
Calderón's theorem the real part of `g` is the value of an element of `W^{k,p}(E)`
(`TemperedDistribution.MemSobolev.exists_wkp_value_ae_eq_comp`). Multiplying by the chart cutoff,
which is smooth and compactly supported, keeps it in `W^{k,p}`, and the finite-dimensional
double-dual identification turns the coordinates along the dual-density frame into a primal chart
reading. This reading vanishes off the support of the `i`-th cutoff, so extension by zero gives
an element of `W^{k,p}(V)` whose distributional section is the `i`-th summand of `T`
(`TauCeti.FiniteBundleAtlas.ofSection_apply_eq_sum_re_testLocalization`). The Haar scalar factor
accounts for the measure of the chart basis.

## Main results

* `TauCeti.SobolevSection.toBundleDistribution_apply_of_mem_aeZeroOff`: chart evaluation
  of a Sobolev section whose support lies inside one chart.
* `TauCeti.SobolevSection.exists_toBundleDistribution_eq_of_memBesselPotential`: under extension
  by zero, every `H^{k,p}` distributional section comes from `W^{k,p}(V)`.
* `memBesselPotential_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero` and, for `p = 2`,
  `memSobolev_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero`, in the namespace
  `TauCeti.SobolevSection`: the comparison of the two scales.
* `TauCeti.SobolevSection.toBesselPotentialSpace_surjective`,
  `TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`: the isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)`.
* `TauCeti.SobolevSection.exists_norm_le_norm_ofMemBesselPotential_toBundleDistribution`: the
  `W^{k,p}` norm is bounded by the `H^{k,p}` norm.
* `TauCeti.SobolevSection.memBesselPotential_iff_exists_toBundleDistribution_eq` and
  `TauCeti.SobolevSection.memSobolev_iff_exists_toBundleDistribution_eq`: the comparison over
  surfaces.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on
  manifolds, defined through localization in charts).
* A. P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. IV, Amer. Math. Soc., 1961, pp. 33–49 (`H^{k,p}(ℝⁿ) = W^{k,p}(ℝⁿ)` for `1 < p < ∞`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Manifold Distributions SchwartzMap

namespace TauCeti.SobolevSection

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)

/-- For a Sobolev section vanishing almost everywhere off a subset of the domain of chart `i`,
its distributional evaluation at `φ` is the integral over the chart image, for the Haar measure of
the fixed basis of `E`, of the reading of `φ` in the preferred trivialization at the centre applied
to the chart data of `w`. -/
theorem toBundleDistribution_apply_of_mem_aeZeroOff
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L : Set M} {i : Fin A.n}
    (hL : L ⊆ A.dom i) {w : SobolevSection A μ p k} (hw : w ∈ aeZeroOff A μ p k L)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A μ p k w φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2
        (A.sectionChartData.chartValueL μ p k i w y) ∂(finBasis ℝ E).addHaar := by
  have := A.compactSpace
  obtain ⟨s, hs, hs0⟩ := exists_ae_eq_coord_eq_zero_off hw
  rw [toBundleDistribution_eq_ofSection hs, A.ofSection_apply_of_forall_notMem_eq_zero
    (locallyIntegrableSection hs) fun x hx ↦ hs0 x fun h ↦ hx (hL h)]
  refine integral_congr_ae ?_
  filter_upwards [((Measure.absolutelyContinuous_isAddHaarMeasure (finBasis ℝ E).addHaar
    μ).restrict _).ae_le (hs i)] with y hy
  rw [hy]

section Reconstruction

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

/-- The primal chart reading from the real parts of the localized functions. -/
private def chartRepresentative (i : Fin A.n) (c : ℝ)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)) (y : E) : F :=
  ((𝒫).chartCutoff i y).re • (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector c (fun j ↦ g j) y

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- If the localized functions are `H^{k,p}`, each coordinate of the primal chart reading agrees on
the chart image with the value of a `W^{k,p}` function there: it is the chart cutoff times a linear
combination of the real parts of the localized functions, which are `W^{k,p}` by Calderón's
theorem. -/
private theorem exists_wkp_value_ae_eq_chartCoordinate (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (i : Fin A.n) (c : ℝ) {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)}
    (hg : ∀ j, TemperedDistribution.MemSobolev k p (g j : 𝓢'(E, ℂ))) (l : Fin (finrank ℝ F)) :
    ∃ v : Wkp (volume : Measure E) (A.image i) p k,
      (Wkp.value k v : E → ℝ) =ᵐ[volume.restrict (A.image i)]
        fun y ↦ (finBasis ℝ F).repr (chartRepresentative A ρ hρ i c g y) l := by
  choose h hh using fun j ↦ (hg j).exists_wkp_value_ae_eq_comp hp hp_top Complex.reCLM
  set a : Fin (finrank ℝ (F →L[ℝ] ℝ)) → ℝ := fun j ↦
    c * (finBasis ℝ F).repr ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector j) l
  have hχ : ContDiff ℝ ∞ fun y ↦ ((𝒫).chartCutoff i y).re :=
    Complex.reCLM.contDiff.comp ((𝒫).chartCutoff i).contDiff
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k hχ
    (((𝒫).chartCutoff i).hasCompactSupport.comp_left Complex.zero_re) (∑ j, a j • h j)
  refine Wkp.exists_value_ae_eq_of_le le_top ⟨w, ?_⟩
  -- Everything is read almost everywhere on the whole space, `volume.restrict ⊤`.
  have hsmul : ∀ᵐ y ∂(volume : Measure E).restrict (⊤ : Opens E), ∀ j,
      Wkp.value k (a j • h j) y = a j * (g j y).re := by
    refine ae_all_iff.2 fun j ↦ ?_
    filter_upwards [Wkp.value_smul_ae k (a j) (h j), ae_restrict_of_ae (hh j)] with y hy hy'
    rw [hy, Pi.smul_apply, hy', smul_eq_mul, Complex.reCLM_apply]
  filter_upwards [hw, Wkp.value_finsetSum_ae k Finset.univ fun j ↦ a j • h j, hsmul]
    with y hy hys hya
  rw [hy, hys, chartRepresentative, map_smul, Basis.sumReSmulPredualVector_apply, map_smul]
  simp only [hya, map_sum, map_smul, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul,
    Finset.mul_sum, a]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The order-`k` chart components to extend by zero in chart `i`: the `W^{k,p}` functions of
`exists_wkp_value_ae_eq_chartCoordinate`, which vanish off the support of the `i`-th cutoff. -/
private def chartComponents (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (i : Fin A.n) (c : ℝ)
    {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)}
    (hg : ∀ j, TemperedDistribution.MemSobolev k p (g j : 𝓢'(E, ℂ))) :
    chartAeZeroOff A volume p k i (tsupport (ρ.sqrtNormalized i)) :=
  ⟨fun l ↦ (exists_wkp_value_ae_eq_chartCoordinate A ρ hρ hp hp_top i c hg l).choose, by
    refine mem_chartAeZeroOff.2 fun l ↦ ?_
    filter_upwards [(exists_wkp_value_ae_eq_chartCoordinate A ρ hρ hp hp_top i c hg l).choose_spec,
      ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi hyK
    have hyc := A.image_subset_dualDensityCenterChart_target i hyi
    have hz : ρ.sqrtNormalized i ((A.dualDensityCenterChart i).symm y) = 0 :=
      image_eq_zero_of_notMem_tsupport (by rwa [A.dualDensityCenterChart_symm_apply i hyc])
    rw [hy]
    simp [chartRepresentative, (𝒫).chartCutoff_apply_of_mem (y := y) (by simpa using hyc), hz]⟩

private theorem toBundleDistribution_extendByZero_chartComponents (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hext : HasExtensionByZero A volume p k) (i : Fin A.n)
    {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)}
    (hg : ∀ j, TemperedDistribution.MemSobolev k p (g j : 𝓢'(E, ℂ)))
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A volume p k
        (extendByZeroL hext (isClosed_tsupport _) (hρ.tsupport_sqrtNormalized_subset i)
          (chartComponents A ρ hρ hp hp_top i
            (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹ hg))
        φ =
      ∑ j, ((g j : 𝓢'(E, ℂ)) ((𝒫).testLocalization i j φ)).re := by
  have := A.compactSpace
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let L := tsupport (ρ.sqrtNormalized i)
  have hL : L ⊆ A.dom i := hρ.tsupport_sqrtNormalized_subset i
  let w := extendByZeroL hext (isClosed_tsupport _) hL
    (chartComponents A ρ hρ hp hp_top i (↑c : ℝ)⁻¹ hg)
  have hw : w ∈ aeZeroOff A volume p k L := extendByZeroL_mem_aeZeroOff _ _ _ _
  -- Name the extension by zero so that its supportedness and chart reading share the same term.
  change toBundleDistribution A volume p k w φ = _
  obtain ⟨s, hs, hs0⟩ := exists_ae_eq_coord_eq_zero_off hw
  rw [toBundleDistribution_eq_ofSection hs]
  refine A.ofSection_apply_eq_sum_re_testLocalization ρ hρ (locallyIntegrableSection hs)
    (fun x hx ↦ hs0 x fun h ↦ hx (hL h)) ?_ φ
  have hcoeff (l : Fin (finrank ℝ F)) :
      Wkp.value k (w.val i l) =ᵐ[volume.restrict (A.image i)]
        fun y ↦ (finBasis ℝ F).repr (chartRepresentative A ρ hρ i (↑c : ℝ)⁻¹ g y) l := by
    have heq := congrFun (extendByZeroL_apply_self hext (isClosed_tsupport _) hL
      (chartComponents A ρ hρ hp hp_top i (↑c : ℝ)⁻¹ hg)) l
    rw [congrArg (Wkp.value k) heq]
    exact (exists_wkp_value_ae_eq_chartCoordinate A ρ hρ hp hp_top i (↑c : ℝ)⁻¹ hg l).choose_spec
  filter_upwards [hs i, A.sectionChartData.chartValueL_apply_ae volume p k i w,
    ae_all_iff.2 hcoeff] with y hys hy hcoef
  rw [← hys, hy]
  simp_rw [hcoef]
  exact (finBasis ℝ F).sum_repr _

end Reconstruction

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {κ : Type*} [Fintype κ]

/-- **Distributional `H^{k,p}` sections are `W^{k,p}` sections.** Let `1 < p < ∞`, and suppose the
atlas `A` admits extension by zero at order `k`. Every distributional section of `V` that is
`H^{k,p}` with respect to a square chart partition of the dual-density bundle is the distributional
section of an element of `W^{k,p}(V)`. -/
theorem exists_toBundleDistribution_eq_of_memBesselPotential (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hext : HasExtensionByZero A volume p k)
    (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : P.MemBesselPotential k p T) :
    ∃ w : SobolevSection A volume p k, toBundleDistribution A volume p k w = T := by
  have := A.compactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  let B := A.dualDensitySquareChartPartition ρ hρ
  have hB : B.MemBesselPotential k p T := (P.memBesselPotential_iff_memBesselPotential B hp
    hp_top).1 hT
  -- Each localization lies in `H^{k,p} ⊆ Lᵖ`, so it is the tempered distribution of an `Lᵖ`
  -- function.
  choose g hg using fun (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) ↦
    TemperedDistribution.memSobolev_zero_iff.1
      ((B.memBesselPotential_iff.1 hB i j).mono_of_one_lt hp hp_top (Nat.cast_nonneg k))
  have hgS (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      TemperedDistribution.MemSobolev k p (g i j : 𝓢'(E, ℂ)) :=
    hg i j ▸ B.memBesselPotential_iff.1 hB i j
  let c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let w (i : Fin A.n) := extendByZeroL hext (isClosed_tsupport _)
    (hρ.tsupport_sqrtNormalized_subset i)
      (chartComponents A ρ hρ hp hp_top i (↑c : ℝ)⁻¹ (hgS i))
  refine ⟨∑ i, w i, ?_⟩
  ext φ
  rw [map_sum]
  have hsum : (∑ i, toBundleDistribution A volume p k (w i)) φ =
      ∑ i, toBundleDistribution A volume p k (w i) φ := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hsum, ← B.reconstruction_localization T, B.reconstruction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toBundleDistribution_extendByZero_chartComponents A ρ hρ hp hp_top hext i (hgS i)]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re
    (congrArg (fun S : 𝓢'(E, ℂ) ↦ S (B.testLocalization i j φ)) (hg i j).symm)

/-- **The integer-order Sobolev scales agree.** Let `1 < p < ∞`, and suppose the atlas `A` admits
extension by zero at order `k`. A distributional section of `V` is `H^{k,p}` with respect to a
square chart partition of the dual-density bundle exactly when it is the distributional section of
an element of `W^{k,p}(V)`. -/
theorem memBesselPotential_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hext : HasExtensionByZero A volume p k)
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (T : BundleDistribution 𝓘(ℝ, E) M F V) :
    B.MemBesselPotential k p T ↔
      ∃ w : SobolevSection A volume p k, toBundleDistribution A volume p k w = T := by
  refine ⟨exists_toBundleDistribution_eq_of_memBesselPotential A hp hp_top hext B, ?_⟩
  rintro ⟨w, rfl⟩
  exact memBesselPotential_toBundleDistribution hp hp_top B w

/-- **The integer-order `L²` Sobolev scales agree.** If the atlas `A` admits extension by zero at
order `k`, a distributional section of `V` is `H^k` with respect to a square chart partition of
the dual-density bundle exactly when it is the distributional section of an element of
`W^{k,2}(V)`. -/
theorem memSobolev_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero
    (hext : HasExtensionByZero A volume 2 k)
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (T : BundleDistribution 𝓘(ℝ, E) M F V) :
    B.MemSobolev k T ↔
      ∃ w : SobolevSection A volume 2 k, toBundleDistribution A volume 2 k w = T := by
  rw [← B.memBesselPotential_two_iff_memSobolev]
  exact memBesselPotential_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero A
    ENNReal.one_lt_two ENNReal.ofNat_ne_top hext B T

section Equiv

variable {A}
variable (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- Under extension by zero at order `k`, the embedding `W^{k,p}(V) → H^{k,p}(V)` is
surjective. -/
theorem toBesselPotentialSpace_surjective (hext : HasExtensionByZero A volume p k) :
    Function.Surjective (toBesselPotentialSpace B hp hp_top : SobolevSection A volume p k → _) :=
  fun u ↦
    let ⟨w, hw⟩ := exists_toBundleDistribution_eq_of_memBesselPotential A hp hp_top hext B
      (B.memBesselPotential_besselPotentialToDistribution u)
    ⟨w, B.besselPotentialToDistribution_injective <| by
      rw [besselPotentialToDistribution_toBesselPotentialSpace, hw]⟩

/-- **`W^{k,p}(V) ≃ H^{k,p}(V)`.** Let `1 < p < ∞`, and suppose the atlas `A` admits extension by
zero at order `k`. The embedding of `W^{k,p}(V)` in the Bessel-potential space `H^{k,p}(V)` of a
square chart partition of the dual-density bundle (`TauCeti.SobolevSection.toBesselPotentialSpace`)
is an isomorphism of Banach spaces. -/
def toBesselPotentialSpaceEquiv (hext : HasExtensionByZero A volume p k) :
    SobolevSection A volume p k ≃L[ℝ] B.besselPotentialSpace k p :=
  .ofBijective (toBesselPotentialSpace B hp hp_top)
    (LinearMap.ker_eq_bot.2 (toBesselPotentialSpace_injective B hp hp_top))
    (LinearMap.range_eq_top.2 (toBesselPotentialSpace_surjective B hp hp_top hext))

@[simp]
theorem coe_toBesselPotentialSpaceEquiv (hext : HasExtensionByZero A volume p k) :
    ⇑(toBesselPotentialSpaceEquiv B hp hp_top hext) = toBesselPotentialSpace B hp hp_top :=
  (rfl)

/-- The inverse of `W^{k,p}(V) ≃ H^{k,p}(V)` sends an element of `H^{k,p}(V)` to the element of
`W^{k,p}(V)` with the same distributional section. -/
@[simp]
theorem toBundleDistribution_toBesselPotentialSpaceEquiv_symm
    (hext : HasExtensionByZero A volume p k) (u : B.besselPotentialSpace k p) :
    toBundleDistribution A volume p k ((toBesselPotentialSpaceEquiv B hp hp_top hext).symm u) =
      B.besselPotentialToDistribution k p u := by
  conv_rhs => rw [← (toBesselPotentialSpaceEquiv B hp hp_top hext).apply_symm_apply u]
  rw [coe_toBesselPotentialSpaceEquiv, besselPotentialToDistribution_toBesselPotentialSpace]

include hp hp_top in
/-- **The `W^{k,p}` norm is bounded by the `H^{k,p}` norm.** Let `1 < p < ∞`, and suppose the
atlas `A` admits extension by zero at order `k`. There is a constant `C` such that every
`w ∈ W^{k,p}(V)` has norm at most `C` times the `H^{k,p}` norm, with respect to the square chart
partition `B`, of its distributional section. With
`TauCeti.SobolevSection.exists_norm_ofMemBesselPotential_toBundleDistribution_le` the two norms
are equivalent. -/
theorem exists_norm_le_norm_ofMemBesselPotential_toBundleDistribution
    (hext : HasExtensionByZero A volume p k) :
    ∃ C, ∀ (w : SobolevSection A volume p k)
      (hw : B.MemBesselPotential k p (toBundleDistribution A volume p k w)),
      ‖w‖ ≤ C * ‖B.ofMemBesselPotential hw‖ :=
  ⟨‖(toBesselPotentialSpaceEquiv B hp hp_top hext).symm.toContinuousLinearMap‖, fun w _ ↦ by
    have h := (toBesselPotentialSpaceEquiv B hp hp_top hext).symm.toContinuousLinearMap.le_opNorm
      (toBesselPotentialSpaceEquiv B hp hp_top hext w)
    rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      coe_toBesselPotentialSpaceEquiv, toBesselPotentialSpace_apply] at h⟩

end Equiv

end TauCeti.SobolevSection

namespace TauCeti.SobolevSection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  (A : FiniteBundleAtlas ℂ M F V) {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {κ : Type*} [Fintype κ]

/-- **The integer-order Sobolev scales agree on surfaces.** Let `1 < p < ∞`. A distributional
section of a smooth bundle over a compact surface is `H^{k,p}` exactly when it is the distribution
of an element of `W^{k,p}(V)`. -/
theorem memBesselPotential_iff_exists_toBundleDistribution_eq (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (B : SquareChartPartition κ 𝓘(ℝ, ℂ) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, ℂ) M x))
    (T : BundleDistribution 𝓘(ℝ, ℂ) M F V) :
    B.MemBesselPotential k p T ↔
      ∃ w : SobolevSection A volume p k, toBundleDistribution A volume p k w = T :=
  memBesselPotential_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero A hp hp_top
    (hasExtensionByZero (n := ∞) (by simp) (by simp)) B T

/-- **The integer-order `L²` Sobolev scales agree on surfaces.** A distributional section of a
smooth bundle over a compact surface is `H^k` exactly when it is the distribution of an element of
`W^{k,2}(V)`. -/
theorem memSobolev_iff_exists_toBundleDistribution_eq
    (B : SquareChartPartition κ 𝓘(ℝ, ℂ) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, ℂ) M x))
    (T : BundleDistribution 𝓘(ℝ, ℂ) M F V) :
    B.MemSobolev k T ↔
      ∃ w : SobolevSection A volume 2 k, toBundleDistribution A volume 2 k w = T :=
  memSobolev_iff_exists_toBundleDistribution_eq_of_hasExtensionByZero A
    (hasExtensionByZero (n := ∞) (by simp) (by simp)) B T

end TauCeti.SobolevSection
