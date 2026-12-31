/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.TypicalFace
public import TauCeti.Probability.StochasticOrder.UpperSets

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Algebra.Order.Rearrangement
import TauCeti.Probability.RandomTessellation.Boundary

/-!
# The zero cell of a stationary random tessellation

The *zero cell* of a tessellation is the cell whose interior contains the origin. Rather than
choosing such a cell, its law is recorded as the mean over the cells whose interior contains the
origin, `A ↦ 𝔼 #{K ∈ X : 0 ∈ int K, K ∈ A}` (`TauCeti.zeroCellLaw`): the intensity measure of the
cell counting measure restricted to these cells. For a stationary random tessellation under an
s-finite measure the boundary misses the origin almost surely, and off the boundary the origin lies
in the interior of exactly one cell
(`TauCeti.IsStationaryTessellation.ae_existsUnique_mem_interior`). So under a probability measure
the law of the zero cell is a probability measure
(`TauCeti.IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw`).

The zero cell is not the typical cell: on translation-invariant observables, its law is the law of
the typical cell weighted by volume. For a stationary random tessellation with finite cell
intensity `γ^(d)` and a measurable translation-invariant `f ≥ 0`,
`𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]`, with `Z₀` the zero cell and `Z` the typical cell
(`TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw`). It is derived from Campbell's formula
for the centred cells: the cells whose interior contains the origin are the cells `F` with
`-c F ∈ int (F - c F)`, and integrating over the location `c F` turns this indicator into the
volume of the centred cell. Applied to `f / V_d`, the volume bias expresses the typical cell
through the zero cell (`TauCeti.IsStationaryTessellation.lintegral_div_volume_zeroCellLaw`); in
particular the cell intensity is the mean inverse volume of the zero cell
(`TauCeti.IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw`). Under a probability
measure, comparing the volume bias with the mean volume `1 / γ^(d)` of the typical cell by a
rearrangement inequality shows that the volume of the zero cell is stochastically larger than the
volume of the typical cell
(`TauCeti.IsStationaryTessellation.stochasticLE_map_volume_typicalFace_zeroCellLaw`); this
compares their distribution functions and moments.

## Main definitions

* `TauCeti.zeroCellLaw P X`: the law of the zero cell of a random tessellation.

## Main results

* `AEMeasurable.zeroCellLaw_apply` and
  `TauCeti.IsRandomTessellation.zeroCellLaw_apply_eq_lintegral_encard`: the law of the zero cell
  of a measurable set `A` is the mean number of cells in `A` whose interior contains the origin.
* `AEMeasurable.lintegral_zeroCellLaw`: the mean of a function over the zero cell is the mean of its
  sum over the top-dimensional faces whose interior contains the origin.
* `TauCeti.ae_zeroCellLaw_zero_mem_interior`: the zero cell almost surely has the origin in its
  interior.
* `TauCeti.IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw`: for a stationary random
  tessellation under a probability measure the law of the zero cell is a probability measure.
* `TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw_eq_inv_mul`: the volume bias of
  translation-invariant observables with the centred cell measure over a window.
* `TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw`: for finite cell intensity, the volume
  bias `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]` of translation-invariant observables on `ℝ^d`.
* `TauCeti.IsStationaryTessellation.lintegral_div_volume_zeroCellLaw` and
  `TauCeti.IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw`: for finite cell intensity,
  the inverse-volume forms `𝔼 [f(Z₀) / V_d(Z₀)] = γ^(d) 𝔼 f(Z)` and `𝔼 [V_d(Z₀)⁻¹] = γ^(d)`.
* `TauCeti.IsStationaryTessellation.stochasticLE_map_volume_typicalFace_zeroCellLaw`: under a
  probability measure, the volume of the zero cell is stochastically larger than the volume of the
  typical cell.
* `TauCeti.IsStationaryTessellation.zeroCellLaw_setOf_volume_le_le_typicalFace` and
  `TauCeti.IsStationaryTessellation.lintegral_volume_pow_typicalFace_le_zeroCellLaw`: the
  resulting comparisons of distribution functions, for finite cell intensity, and of moments.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, the zero cell and
  Theorem 10.4.1, p. 493, Theorem 10.4.2, p. 494, and Theorem 10.4.3, p. 495.
* P. Calka, Tessellations, in W. S. Kendall, I. Molchanov (eds.), *New Perspectives in Stochastic
  Geometry*, Oxford University Press, 2010, §5.1.2.1, p. 147, and (5.4), p. 148.
* G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 9.7, (9.20)–(9.21), p. 89.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.3.3, p. 359, and (9.31)–(9.32), p. 364.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Pointwise

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

section Definition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- The **law of the zero cell** of a random tessellation `X`: the measure
`A ↦ 𝔼 #{K ∈ X : 0 ∈ int K, K ∈ A}` on nonempty compact sets, the mean over the cells whose
interior contains the origin. It is the intensity measure of the top-dimensional face counting
measure, which counts the cells of a tessellation of a finite-dimensional space, restricted to the
sets whose interior contains the origin; no cell is chosen. -/
def zeroCellLaw (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) :
    Measure (NonemptyCompacts E) :=
  (Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)).restrict
    {K | (0 : E) ∈ interior (K : Set E)}

/-- The defining formula of `TauCeti.zeroCellLaw`. -/
theorem zeroCellLaw_def (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) :
    zeroCellLaw P X = (Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)).restrict
      {K | (0 : E) ∈ interior (K : Set E)} :=
  (rfl)

/-- On a measurable set `A`, the law of the zero cell is the mean number of top-dimensional faces
in `A` whose interior contains the origin. -/
theorem _root_.AEMeasurable.zeroCellLaw_apply [T1Space E] [FirstCountableTopology E]
    {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
    (hX : AEMeasurable (fun ω ↦ faceMeasure (finrank ℝ E) (X ω)) P)
    {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    zeroCellLaw P X A =
      ∫⁻ ω, faceMeasure (finrank ℝ E) (X ω) ({K | (0 : E) ∈ interior (K : Set E)} ∩ A) ∂P := by
  rw [zeroCellLaw_def, Measure.restrict_apply hA, inter_comm,
    Measure.intensity_apply hX ((measurableSet_setOfPred_const_mem_interior 0).inter hA)]

/-- **Campbell's formula for the zero cell**: the mean of `f ≥ 0` over the zero cell is the mean of
the sum of `f` over the top-dimensional faces whose interior contains the origin. -/
theorem _root_.AEMeasurable.lintegral_zeroCellLaw [T1Space E] [FirstCountableTopology E]
    {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
    (hX : AEMeasurable (fun ω ↦ faceMeasure (finrank ℝ E) (X ω)) P)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : AEMeasurable f (zeroCellLaw P X)) :
    ∫⁻ K, f K ∂zeroCellLaw P X =
      ∫⁻ ω, ∫⁻ K, {K : NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)}.indicator f K
        ∂faceMeasure (finrank ℝ E) (X ω) ∂P := by
  have h0 := measurableSet_setOfPred_const_mem_interior (0 : E)
  rw [zeroCellLaw_def] at hf ⊢
  rw [← lintegral_indicator h0, Measure.lintegral_intensity hX
    ((aemeasurable_indicator_iff h0).2 hf)]

/-- The origin lies in the interior of almost every set under the law of the zero cell. -/
theorem ae_zeroCellLaw_zero_mem_interior [T1Space E] [FirstCountableTopology E]
    (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) :
    ∀ᵐ (K : NonemptyCompacts E) ∂zeroCellLaw P X, (0 : E) ∈ interior (K : Set E) := by
  rw [zeroCellLaw_def]
  exact ae_restrict_mem (measurableSet_setOfPred_const_mem_interior 0)

/-- For a random tessellation, the law of the zero cell of a measurable set `A` is the mean number
of cells in `A` whose interior contains the origin. -/
theorem IsRandomTessellation.zeroCellLaw_apply_eq_lintegral_encard
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FirstCountableTopology E]
    {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
    (hX : IsRandomTessellation P X) {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    zeroCellLaw P X A =
      ∫⁻ ω, ({K ∈ X ω | (0 : E) ∈ interior (K : Set E) ∧ K ∈ A}.encard : ℝ≥0∞) ∂P := by
  rw [(hX.measurable_faceMeasure _).aemeasurable.zeroCellLaw_apply hA]
  refine lintegral_congr_ae (hX.ae_isTessellation.mono fun ω hT ↦ ?_)
  dsimp only
  rw [faceMeasure_apply _ _ ((measurableSet_setOfPred_const_mem_interior 0).inter hA),
    hT.tessFaces_finrank]
  congr 2
  ext K
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

end Definition

section Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- **The zero cell is a cell** (Schneider–Weil, p. 493). For a stationary random tessellation
under a probability measure, the origin lies almost surely in the interior of exactly one cell
(`TauCeti.IsStationaryTessellation.ae_existsUnique_mem_interior`), so the law of the zero cell is a
probability measure. -/
theorem IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    IsProbabilityMeasure (zeroCellLaw P X) := by
  refine ⟨?_⟩
  rw [hX.zeroCellLaw_apply_eq_lintegral_encard MeasurableSet.univ]
  calc _ = ∫⁻ _, 1 ∂P := lintegral_congr_ae <| by
        filter_upwards [hs.ae_existsUnique_mem_interior hX 0] with ω ⟨K, hK, huniq⟩
        have h : {L ∈ X ω | (0 : E) ∈ interior (L : Set E)} = {K} := by
          ext L
          simp only [mem_ofPred_eq, mem_singleton_iff]
          exact ⟨huniq L, fun h ↦ h ▸ hK⟩
        simp only [mem_univ, and_true, h, encard_singleton, ENat.toENNReal_one]
    _ = 1 := by simp

end Probability

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E}

/-- **Volume bias of the zero cell**, with the centred cell measure over a window. For a stationary
random tessellation of a finite-dimensional space whose cells have finite mean number with centre
in a measurable window `U` with nonempty interior and finite Haar measure, and a measurable
translation-invariant `f ≥ 0`, the mean of `f` over the zero cell is
`(μ U)⁻¹ ∫ f(K) μ(K) dQ(K)`, with `Q` the centred cell measure over `U`. -/
theorem IsStationaryTessellation.lintegral_zeroCellLaw_eq_inv_mul
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUm : MeasurableSet U)
    (hU : (interior U).Nonempty) (hμU : μ U ≠ ∞)
    (hfin : centredFaceMeasure P X c (finrank ℝ E) U univ ≠ ∞) {f : NonemptyCompacts E → ℝ≥0∞}
    (hf : Measurable f) (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K ∂zeroCellLaw P X =
      (μ U)⁻¹ * ∫⁻ K, f K * μ (K : Set E) ∂centredFaceMeasure P X c (finrank ℝ E) U := by
  set Q := centredFaceMeasure P X c (finrank ℝ E) U
  have : IsFiniteMeasure Q := ⟨hfin.lt_top⟩
  -- `g (x, K)` is `f K` when `-x` lies in the interior of `K`, and `0` otherwise.
  set S := {p : E × NonemptyCompacts E | -p.1 ∈ interior (p.2 : Set E)}
  have hS : MeasurableSet S :=
    measurableSet_setOfPred_mem_interior.preimage (measurable_fst.neg.prodMk measurable_snd)
  set g : E × NonemptyCompacts E → ℝ≥0∞ := fun p ↦ f p.2 * S.indicator 1 p
  have hg : Measurable g := (hf.comp measurable_snd).mul (measurable_one.indicator hS)
  -- At the centre and the centring of `F`, `g` is `f F` when the origin is interior to `F`.
  have hgF (F : NonemptyCompacts E) : g (c F, NonemptyCompacts.center c F) =
      {K : NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)}.indicator f F := by
    have hf' : f (NonemptyCompacts.center c F) = f F := by
      conv_rhs => rw [← NonemptyCompacts.shift_center c F, hfi]
    have hmem : (c F, NonemptyCompacts.center c F) ∈ S ↔ (0 : E) ∈ interior (F : Set E) := by
      simp only [S, mem_ofPred_eq, NonemptyCompacts.interior_center, mem_image, sub_eq_neg_self,
        exists_eq_right]
    classical
    by_cases h : (0 : E) ∈ interior (F : Set E) <;> simp [g, indicator_apply, hmem, h, hf']
  -- Integrating `g (·, K)` over the locations gives `f K` times the measure of the interior.
  have hint (K : NonemptyCompacts E) : ∫⁻ x, g (x, K) ∂μ = f K * μ (interior (K : Set E)) := by
    have h (x : E) : S.indicator (1 : E × NonemptyCompacts E → ℝ≥0∞) (x, K) =
        (-interior (K : Set E)).indicator 1 x := by
      classical
      rw [indicator_apply, indicator_apply]
      simp [S]
    have hmeas : MeasurableSet (-interior (K : Set E)) := isOpen_interior.measurableSet.neg
    simp only [g, h]
    rw [lintegral_const_mul _ (measurable_one.indicator hmeas), lintegral_indicator_one hmeas,
      Measure.measure_neg]
  calc ∫⁻ K, f K ∂zeroCellLaw P X
      = ∫⁻ ω, ∫⁻ F, g (c F, NonemptyCompacts.center c F) ∂faceMeasure (finrank ℝ E) (X ω) ∂P := by
        simp_rw [hgF]
        exact (hX.measurable_faceMeasure _).aemeasurable.lintegral_zeroCellLaw hf.aemeasurable
    _ = (μ U)⁻¹ * ∫⁻ x, ∫⁻ K, g (x, K) ∂Q ∂μ :=
        hs.lintegral_lintegral_faceMeasure_eq_inv_mul hX hc μ hUm hU hμU hfin hg
    _ = (μ U)⁻¹ * ∫⁻ K, f K * μ (K : Set E) ∂Q := by
        rw [lintegral_lintegral_swap hg.aemeasurable]
        simp_rw [hint]
        congr 1
        exact lintegral_congr_ae ((hX.ae_centredFaceMeasure_addHaar_interior_eq hc.measurable U
          μ).mono
          fun K hK ↦ by simp only [hK])

end Window

section Euclidean

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
  {c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
  {f : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}

/-- **Volume bias of the zero cell** (Schneider–Weil, Theorem 10.4.1). For a stationary random
tessellation of `ℝ^d` with finite cell intensity `γ^(d)` and a measurable translation-invariant
`f ≥ 0`, `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]`, with `Z₀` the zero cell and `Z` the typical cell. -/
theorem IsStationaryTessellation.lintegral_zeroCellLaw (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) (hc : IsCentreFunction c) (hfin : faceIntensity P X c d ≠ ∞)
    (hf : Measurable f) (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K ∂zeroCellLaw P X = faceIntensity P X c d *
      ∫⁻ K, f K * volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂typicalFace P X c d := by
  have h := hs.lintegral_zeroCellLaw_eq_inv_mul hX hc volume (measurableSet_unitCube d)
    (interior_unitCube_nonempty d) (by simp)
    (by rwa [finrank_euclideanSpace_fin, ← faceIntensity_def]) hf hfi
  rw [h, finrank_euclideanSpace_fin, volume_unitCube, inv_one, one_mul, ← smul_eq_mul,
    ← lintegral_smul_measure, faceIntensity_smul_typicalFace hfin]

/-- **The typical cell through the zero cell** (Last–Penrose, (9.21)). For a stationary random
tessellation of `ℝ^d` with finite cell intensity `γ^(d)` and a measurable translation-invariant
`f ≥ 0`, `𝔼 [f(Z₀) / V_d(Z₀)] = γ^(d) 𝔼 f(Z)`, with `Z₀` the zero cell and `Z` the typical cell. -/
theorem IsStationaryTessellation.lintegral_div_volume_zeroCellLaw
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c d ≠ ∞) (hf : Measurable f)
    (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K / volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂zeroCellLaw P X =
      faceIntensity P X c d * ∫⁻ K, f K ∂typicalFace P X c d := by
  have hvol := NonemptyCompacts.measurable_measure_coe (μ := (volume : Measure (EuclideanSpace ℝ
    (Fin d))))
  rw [hs.lintegral_zeroCellLaw (f := fun K ↦ f K / volume (K : Set (EuclideanSpace ℝ (Fin d)))) hX
    hc hfin (hf.div hvol) fun x K ↦ by rw [hfi, NonemptyCompacts.measure_coe_shift]]
  congr 1
  -- The typical cell has almost surely positive volume, since cells have nonempty interiors.
  have hpos : centredFaceMeasure P X c d (unitCube d)
      {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0} = 0 := by
    have h := hX.centredFaceMeasure_apply_eq_zero (k := finrank ℝ (EuclideanSpace ℝ (Fin d)))
      hc.measurable (unitCube d)
      (S := {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0})
      (hvol (measurableSet_singleton 0)) fun T hT K hK ↦ by
        rw [hT.tessFaces_finrank] at hK
        intro h0
        have hne : volume (interior (NonemptyCompacts.center c K :
            Set (EuclideanSpace ℝ (Fin d)))) ≠ 0 := by
          refine isOpen_interior.measure_ne_zero volume ?_
          rw [NonemptyCompacts.interior_center]
          exact (hT.interior_nonempty K hK).image _
        exact hne (measure_mono_null interior_subset h0)
    rwa [finrank_euclideanSpace_fin] at h
  rw [typicalFace_def]
  refine lintegral_congr_ae (Measure.ae_smul_measure ?_ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpos] with K hK
  exact ENNReal.div_mul_cancel hK K.isCompact.measure_lt_top.ne

/-- **The cell intensity is the mean inverse volume of the zero cell** (Calka, (5.4)). For a
stationary random tessellation of `ℝ^d` with finite cell intensity `γ^(d)`,
`𝔼 [V_d(Z₀)⁻¹] = γ^(d)`, with `Z₀` the zero cell. -/
theorem IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c d ≠ ∞) :
    ∫⁻ K, (volume (K : Set (EuclideanSpace ℝ (Fin d))))⁻¹ ∂zeroCellLaw P X =
      faceIntensity P X c d := by
  have h := hs.lintegral_div_volume_zeroCellLaw hX hc hfin (f := fun _ ↦ 1) measurable_const
    fun _ _ ↦ rfl
  simp only [one_div, lintegral_const, one_mul] at h
  rw [h]
  by_cases h0 : faceIntensity P X c d = 0
  · rw [h0, zero_mul]
  · have := isProbabilityMeasure_typicalFace h0 hfin
    rw [measure_univ, mul_one]

/-- **The volume of the zero cell is stochastically larger than that of the typical cell**
(Schneider–Weil, Theorem 10.4.2). For a stationary random tessellation of `ℝ^d` under a probability
measure, the law of the volume `V_d(Z)` of the typical cell is below the law of the volume
`V_d(Z₀)` of the zero cell in the usual stochastic order. For infinite cell intensity the typical
cell law is the zero measure, so the comparison is trivial. -/
theorem IsStationaryTessellation.stochasticLE_map_volume_typicalFace_zeroCellLaw
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) :
    StochasticLE ((typicalFace P X c d).map fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
        volume (K : Set (EuclideanSpace ℝ (Fin d))))
      ((zeroCellLaw P X).map fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
        volume (K : Set (EuclideanSpace ℝ (Fin d)))) := by
  set V := fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
    volume (K : Set (EuclideanSpace ℝ (Fin d)))
  have hV : Measurable V := NonemptyCompacts.measurable_measure_coe
  by_cases hfin : faceIntensity P X c d = ∞
  · rw [typicalFace_def, hfin, ENNReal.inv_top, zero_smul, Measure.map_zero]
    exact (stochasticLE_def _ _).2 fun _ _ _ ↦ by simp
  set γ := faceIntensity P X c d
  refine (stochasticLE_def _ _).2 fun s hsm hsu ↦ ?_
  rw [Measure.map_apply hV hsm, Measure.map_apply hV hsm]
  set A := V ⁻¹' s
  have hA : MeasurableSet A := hV hsm
  set ν := typicalFace P X c d
  have hγ0 := hs.faceIntensity_dim_ne_zero hX hc
  have := isProbabilityMeasure_typicalFace hγ0 hfin
  -- With `m = 𝔼 V(Z) = γ⁻¹` and `q = 1_s(m)`: `1_A m + q V ≤ 1_A V + q m`, as `1_A = 1_s ∘ V` and
  -- `V` are both monotone in `V`. The volume bias turns the integral of this rearrangement
  -- inequality into the comparison.
  set m := γ⁻¹
  set q := s.indicator (1 : ℝ≥0∞ → ℝ≥0∞) m
  have hmono : Monotone (s.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) :=
    hsu.monotone_indicator monotoneOn_const fun _ _ ↦ zero_le_one
  have hind (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      A.indicator 1 K = s.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V K) :=
    indicator_comp_right V (g := 1)
  have hpt (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      A.indicator 1 K * m + q * V K ≤ A.indicator 1 K * V K + q * m := by
    rw [hind]
    rcases le_total (V K) m with h | h
    · exact mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (hmono h) h
    · simpa only [add_comm] using mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (hmono h) h
  have hint := lintegral_mono (μ := ν) hpt
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_const,
    lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA,
    lintegral_const_mul _ hV, hs.lintegral_volume_typicalFace hX hc hfin, measure_univ,
    mul_one] at hint
  have hq : q ≠ ∞ := by by_cases h : m ∈ s <;> simp [q, h]
  have hle := ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hq (ENNReal.inv_ne_top.2 hγ0)) hint
  -- The volume bias with `f = 1_A` gives `P(V(Z₀) ∈ s) = γ 𝔼 [1_A(Z) V(Z)]`.
  have hbias := hs.lintegral_zeroCellLaw hX hc hfin (measurable_one.indicator hA) fun y K ↦ by
    rw [hind, hind]
    exact congrArg _ (NonemptyCompacts.measure_coe_shift y K)
  rw [lintegral_indicator_one hA] at hbias
  rw [hbias]
  calc ν A = γ * (ν A * m) := by rw [mul_left_comm, ENNReal.mul_inv_cancel hγ0 hfin, mul_one]
    _ ≤ γ * ∫⁻ K, A.indicator 1 K * V K ∂ν := by gcongr

/-- **The distribution function of the volume of the zero cell lies below that of the typical
cell** (Schneider–Weil, Theorem 10.4.2). For a stationary random tessellation of `ℝ^d` under a
probability measure with finite cell intensity, `P(V_d(Z₀) ≤ x) ≤ P(V_d(Z) ≤ x)` for every `x`,
with `Z₀` the zero cell and `Z` the typical cell. -/
theorem IsStationaryTessellation.zeroCellLaw_setOf_volume_le_le_typicalFace
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) (hfin : faceIntensity P X c d ≠ ∞) (x : ℝ≥0∞) :
    zeroCellLaw P X {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} ≤
      typicalFace P X c d {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} := by
  have hV : Measurable fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      volume (K : Set (EuclideanSpace ℝ (Fin d))) := NonemptyCompacts.measurable_measure_coe
  have := isProbabilityMeasure_typicalFace (hs.faceIntensity_dim_ne_zero hX hc) hfin
  have := hs.isProbabilityMeasure_zeroCellLaw hX
  have h := (hs.stochasticLE_map_volume_typicalFace_zeroCellLaw hX hc).measure_le_of_isLowerSet
    (by rw [Measure.map_apply hV .univ, Measure.map_apply hV .univ, preimage_univ, measure_univ,
      measure_univ]) measurableSet_Iic (IsLowerSet.Iic x)
  rwa [Measure.map_apply hV measurableSet_Iic, Measure.map_apply hV measurableSet_Iic] at h

/-- **The moments of the volume of the zero cell dominate those of the typical cell**
(Schneider–Weil, Theorem 10.4.3). For a stationary random tessellation of `ℝ^d` under a probability
measure, `𝔼 V_d(Z)^k ≤ 𝔼 V_d(Z₀)^k` for every `k`, with `Z₀` the zero cell and `Z` the typical
cell. -/
theorem IsStationaryTessellation.lintegral_volume_pow_typicalFace_le_zeroCellLaw
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) (k : ℕ) :
    ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂typicalFace P X c d ≤
      ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂zeroCellLaw P X := by
  have hV : Measurable fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      volume (K : Set (EuclideanSpace ℝ (Fin d))) := NonemptyCompacts.measurable_measure_coe
  have h := (hs.stochasticLE_map_volume_typicalFace_zeroCellLaw hX hc).lintegral_le
    (f := fun v : ℝ≥0∞ ↦ v ^ k) (by fun_prop) fun _ _ hab ↦ pow_le_pow_left₀ (by positivity) hab k
  rwa [lintegral_map (by fun_prop) hV, lintegral_map (by fun_prop) hV] at h

end Euclidean

end TauCeti
