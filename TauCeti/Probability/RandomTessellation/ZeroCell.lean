/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.TypicalFace

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Order.Rearrangement
import TauCeti.Probability.RandomTessellation.Boundary

/-!
# The zero cell of a stationary random tessellation

The *zero cell* of a tessellation is the cell whose interior contains the origin. Rather than
choosing such a cell, its law is recorded as the mean over the cells whose interior contains the
origin, `A ↦ 𝔼 #{K ∈ X : 0 ∈ int K, K ∈ A}` (`TauCeti.zeroCellLaw`): the intensity measure of the
cell counting measure restricted to these cells. For a stationary random tessellation the boundary
misses the origin almost surely, and off the boundary the origin lies in the interior of exactly
one cell, so the law of the zero cell is a probability measure
(`TauCeti.IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw`).

The zero cell is not the typical cell: it is the typical cell weighted by volume. For a measurable
translation-invariant `f ≥ 0`, `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]`, with `Z₀` the zero cell, `Z` the
typical cell and `γ^(d)` the cell intensity
(`TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw`). It is derived from Campbell's formula
for the centred cells: the cells whose interior contains the origin are the cells `F` with
`-c F ∈ int (F - c F)`, and integrating over the location `c F` turns this indicator into the
volume of the centred cell. Applied to `f / V_d`, the volume bias expresses the typical cell
through the zero cell (`TauCeti.IsStationaryTessellation.lintegral_div_volume_zeroCellLaw`); in
particular the cell intensity is the mean inverse volume of the zero cell
(`TauCeti.IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw`). Comparing the volume bias
with the mean volume `1 / γ^(d)` of the typical cell by a rearrangement inequality shows that the
zero cell is stochastically larger than the typical cell.

## Main definitions

* `TauCeti.zeroCellLaw P X`: the law of the zero cell of a random tessellation.

## Main results

* `TauCeti.IsRandomTessellation.zeroCellLaw_apply_eq_lintegral_encard`: the law of the zero cell
  of a measurable set `A` is the mean number of cells in `A` whose interior contains the origin.
* `TauCeti.IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw`: for a stationary random
  tessellation the law of the zero cell is a probability measure.
* `TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw_eq_inv_mul`: the volume bias with the
  centred cell measure over a window.
* `TauCeti.IsStationaryTessellation.lintegral_zeroCellLaw`: the volume bias
  `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]` on `ℝ^d`.
* `TauCeti.IsStationaryTessellation.lintegral_div_volume_zeroCellLaw` and
  `TauCeti.IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw`: the inverse-volume forms
  `𝔼 [f(Z₀) / V_d(Z₀)] = γ^(d) 𝔼 f(Z)` and `𝔼 [V_d(Z₀)⁻¹] = γ^(d)`.
* `TauCeti.IsStationaryTessellation.zeroCellLaw_setOf_volume_le_le_typicalFace` and
  `TauCeti.IsStationaryTessellation.lintegral_volume_pow_typicalFace_le_zeroCellLaw`: the volume
  of the zero cell is stochastically larger than that of the typical cell, and so are its moments.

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

end Definition

section Apply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- On a measurable set `A`, the law of the zero cell is the mean number of top-dimensional faces
in `A` whose interior contains the origin. -/
theorem zeroCellLaw_apply (hX : Measurable fun ω ↦ faceMeasure (finrank ℝ E) (X ω))
    {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    zeroCellLaw P X A =
      ∫⁻ ω, faceMeasure (finrank ℝ E) (X ω) ({K | (0 : E) ∈ interior (K : Set E)} ∩ A) ∂P := by
  rw [zeroCellLaw_def, Measure.restrict_apply hA, inter_comm,
    Measure.intensity_apply hX.aemeasurable ((measurableSet_setOf_mem_interior 0).inter hA)]

/-- For a random tessellation, the law of the zero cell of a measurable set `A` is the mean number
of cells in `A` whose interior contains the origin. -/
theorem IsRandomTessellation.zeroCellLaw_apply_eq_lintegral_encard
    (hX : IsRandomTessellation P X) {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    zeroCellLaw P X A =
      ∫⁻ ω, ({K ∈ X ω | (0 : E) ∈ interior (K : Set E) ∧ K ∈ A}.encard : ℝ≥0∞) ∂P := by
  rw [zeroCellLaw_apply (hX.measurable_faceMeasure _) hA]
  refine lintegral_congr_ae (hX.ae_isTessellation.mono fun ω hT ↦ ?_)
  dsimp only
  rw [faceMeasure_apply _ _ ((measurableSet_setOf_mem_interior 0).inter hA), hT.tessFaces_finrank]
  congr 2
  ext K
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- **The zero cell is a cell** (Schneider–Weil, p. 493). For a stationary random tessellation
under a probability measure, the origin lies almost surely in the interior of exactly one cell, so
the law of the zero cell is a probability measure. -/
theorem IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    IsProbabilityMeasure (zeroCellLaw P X) := by
  refine ⟨?_⟩
  rw [hX.zeroCellLaw_apply_eq_lintegral_encard MeasurableSet.univ]
  calc _ = ∫⁻ _, 1 ∂P := lintegral_congr_ae <| by
        filter_upwards [hX.ae_isTessellation, hs.ae_notMem_tessellationBoundary hX 0]
          with ω hT h0
        obtain ⟨K, hK, huniq⟩ := hT.existsUnique_mem_interior h0
        have h : {L ∈ X ω | (0 : E) ∈ interior (L : Set E)} = {K} := by
          ext L
          simp only [mem_ofPred_eq, mem_singleton_iff]
          exact ⟨huniq L, fun h ↦ h ▸ hK⟩
        simp only [mem_univ, and_true, h, encard_singleton, ENat.toENNReal_one]
    _ = 1 := by simp

end Apply

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E}

/-- A measurable set of nonempty compact sets that contains no centring of a cell of a tessellation
is null for the centred cell measure. -/
private theorem centredFaceMeasure_finrank_eq_zero (hX : IsRandomTessellation P X)
    (hc : Measurable c) (U : Set E) {S : Set (NonemptyCompacts E)} (hS : MeasurableSet S)
    (hcell : ∀ T : Set (NonemptyCompacts E), IsTessellation T → ∀ K ∈ T,
      NonemptyCompacts.center c K ∉ S) :
    centredFaceMeasure P X c (finrank ℝ E) U S = 0 := by
  have hcS := NonemptyCompacts.measurable_center hc hS
  rw [centredFaceMeasure_apply hc U hS]
  refine measure_mono_null inter_subset_right ?_
  rw [(hX.measurable_faceMeasure _).aemeasurable.intensity_apply_eq_zero_iff
    hcS.nullMeasurableSet]
  filter_upwards [hX.ae_isTessellation] with ω hT
  rw [faceMeasure_apply _ _ hcS, hT.tessFaces_finrank]
  simp only [ENat.toENNReal_eq_zero, encard_eq_zero]
  exact eq_empty_of_forall_notMem fun K hK ↦ hcell _ hT K hK.2 hK.1

/-- The centred cells of a random tessellation are convex, so for a Haar measure their interiors
almost surely have the measure of the cells. -/
private theorem ae_addHaar_interior_eq (hX : IsRandomTessellation P X) (hc : Measurable c)
    (U : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ (K : NonemptyCompacts E) ∂centredFaceMeasure P X c (finrank ℝ E) U,
      μ (interior (K : Set E)) = μ (K : Set E) := by
  have := borelSpace_nonemptyCompacts E
  have hmint : Measurable fun K : NonemptyCompacts E ↦ μ (interior (K : Set E)) :=
    measurable_measure_prodMk_right (μ := μ) measurableSet_setOfPred_mem_interior
  rw [ae_iff]
  refine centredFaceMeasure_finrank_eq_zero hX hc U
    (measurableSet_eq_fun hmint (NonemptyCompacts.measurable_measure_coe μ)).compl
    fun T hT K hK ↦ ?_
  simp only [mem_ofPred_eq, not_not]
  refine measure_interior_of_null_frontier (Convex.addHaar_frontier μ ?_)
  rw [NonemptyCompacts.coe_center]
  simpa only [sub_eq_neg_add] using (hT.convex K hK).translate (-c K)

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
    by_cases h : (0 : E) ∈ interior (F : Set E)
    · simp [g, indicator_of_mem (hmem.2 h), indicator_of_mem (show F ∈ {K : NonemptyCompacts E |
        (0 : E) ∈ interior (K : Set E)} from h), hf']
    · simp [g, indicator_of_notMem (mt hmem.1 h), indicator_of_notMem (show F ∉ {K :
        NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)} from h)]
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
        rw [zeroCellLaw_def, ← lintegral_indicator (measurableSet_setOf_mem_interior 0),
          Measure.lintegral_intensity (hX.measurable_faceMeasure _).aemeasurable
            (hf.indicator (measurableSet_setOf_mem_interior 0)).aemeasurable]
    _ = (μ U)⁻¹ * ∫⁻ x, ∫⁻ K, g (x, K) ∂Q ∂μ :=
        hs.lintegral_lintegral_faceMeasure_eq_inv_mul hX hc μ hUm hU hμU hfin hg
    _ = (μ U)⁻¹ * ∫⁻ K, f K * μ (K : Set E) ∂Q := by
        rw [lintegral_lintegral_swap hg.aemeasurable]
        simp_rw [hint]
        congr 1
        exact lintegral_congr_ae ((ae_addHaar_interior_eq hX hc.measurable U μ).mono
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
  have hvol := NonemptyCompacts.measurable_measure_coe (volume : Measure (EuclideanSpace ℝ (Fin d)))
  rw [hs.lintegral_zeroCellLaw (f := fun K ↦ f K / volume (K : Set (EuclideanSpace ℝ (Fin d)))) hX
    hc hfin (hf.div hvol) fun x K ↦ by rw [hfi, NonemptyCompacts.measure_coe_shift]]
  congr 1
  -- The typical cell has almost surely positive volume, since cells have nonempty interiors.
  have hpos : centredFaceMeasure P X c d (unitCube d)
      {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0} = 0 := by
    have h := centredFaceMeasure_finrank_eq_zero hX hc.measurable (unitCube d)
      (S := {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0})
      (hvol (measurableSet_singleton 0)) fun T hT K hK ↦ by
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
measure with finite cell intensity, `P(V_d(Z₀) ≤ x) ≤ P(V_d(Z) ≤ x)` for every `x`, with `Z₀` the
zero cell and `Z` the typical cell. -/
theorem IsStationaryTessellation.zeroCellLaw_setOf_volume_le_le_typicalFace
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) (hfin : faceIntensity P X c d ≠ ∞) (x : ℝ≥0∞) :
    zeroCellLaw P X {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} ≤
      typicalFace P X c d {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} := by
  set V := fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
    volume (K : Set (EuclideanSpace ℝ (Fin d)))
  have hV : Measurable V := NonemptyCompacts.measurable_measure_coe volume
  set A := {K | V K ≤ x}
  have hA : MeasurableSet A := measurableSet_le hV measurable_const
  set ν := typicalFace P X c d
  have hγ0 := hs.faceIntensity_dim_ne_zero hX hc
  have := isProbabilityMeasure_typicalFace hγ0 hfin
  have := hs.isProbabilityMeasure_zeroCellLaw hX
  by_cases hx : x = ∞
  · simp [A, hx]
  -- With `p = P(V(Z) ≤ x)`: `1_A V + p x ≤ 1_A x + p V`, as `1_A - p` and `V - x` have opposite
  -- signs.
  set p := ν A
  have hp1 : p ≤ 1 := prob_le_one
  have hpt (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      A.indicator 1 K * V K + p * x ≤ A.indicator 1 K * x + p * V K := by
    by_cases hK : V K ≤ x
    · simpa only [indicator_of_mem (show K ∈ A from hK), Pi.one_apply, one_mul, add_comm] using
        mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd hp1 hK
    · simp only [indicator_of_notMem (show K ∉ A from hK), zero_mul, zero_add]
      gcongr
      exact (not_le.1 hK).le
  have hint := lintegral_mono (μ := ν) hpt
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_const,
    lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA,
    lintegral_const_mul _ hV, hs.lintegral_volume_typicalFace hX hc hfin, measure_univ,
    mul_one] at hint
  have hle := ENNReal.le_of_add_le_add_right (a := p * x) (ENNReal.mul_ne_top (hp1.trans_lt
    ENNReal.one_lt_top).ne hx) (hint.trans_eq (by rw [add_comm]))
  -- The volume bias with `f = 1_A` gives `P(V(Z₀) ≤ x) = γ 𝔼 [1_A(Z) V(Z)]`.
  have hbias := hs.lintegral_zeroCellLaw hX hc hfin (measurable_one.indicator hA) fun y K ↦ by
    simp only [indicator, A, mem_ofPred_eq, V, NonemptyCompacts.measure_coe_shift, Pi.one_apply]
  rw [lintegral_indicator_one hA] at hbias
  rw [hbias]
  calc faceIntensity P X c d * ∫⁻ K, A.indicator 1 K * V K ∂ν
      ≤ faceIntensity P X c d * (p * (faceIntensity P X c d)⁻¹) := by gcongr
    _ = p := by rw [mul_left_comm, ENNReal.mul_inv_cancel hγ0 hfin, mul_one]

/-- **The moments of the volume of the zero cell dominate those of the typical cell**
(Schneider–Weil, Theorem 10.4.3). For a stationary random tessellation of `ℝ^d` under a probability
measure with finite cell intensity, `𝔼 V_d(Z)^k ≤ 𝔼 V_d(Z₀)^k` for every `k`, with `Z₀` the zero
cell and `Z` the typical cell. -/
theorem IsStationaryTessellation.lintegral_volume_pow_typicalFace_le_zeroCellLaw
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) (hfin : faceIntensity P X c d ≠ ∞) (k : ℕ) :
    ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂typicalFace P X c d ≤
      ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂zeroCellLaw P X := by
  set V := fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
    volume (K : Set (EuclideanSpace ℝ (Fin d)))
  have hV : Measurable V := NonemptyCompacts.measurable_measure_coe volume
  set ν := typicalFace P X c d
  set γ := faceIntensity P X c d
  have hγ0 := hs.faceIntensity_dim_ne_zero hX hc
  have := isProbabilityMeasure_typicalFace hγ0 hfin
  -- With `m = 𝔼 V(Z) = γ⁻¹`: `V^k m + m^k V ≤ V^k V + m^k m`, as `V^k` and `V` are monotone in `V`.
  set m := γ⁻¹
  have hpt (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      V K ^ k * m + m ^ k * V K ≤ V K ^ k * V K + m ^ k * m := by
    rcases le_total (V K) m with h | h
    · exact mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd
        (pow_le_pow_left₀ (by positivity) h k) h
    · simpa only [add_comm] using mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd
        (pow_le_pow_left₀ (by positivity) h k) h
  have hint := lintegral_mono (μ := ν) hpt
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_const,
    lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ hV,
    hs.lintegral_volume_typicalFace hX hc hfin, measure_univ, mul_one] at hint
  have hle := ENNReal.le_of_add_le_add_right
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hγ0)) (ENNReal.inv_ne_top.2 hγ0))
    hint
  -- The volume bias with `f = V^k` gives `𝔼 V(Z₀)^k = γ 𝔼 [V(Z)^k V(Z)]`.
  rw [hs.lintegral_zeroCellLaw hX hc hfin (hV.pow_const k) fun y K ↦ by
    simp only [V, NonemptyCompacts.measure_coe_shift]]
  calc ∫⁻ K, V K ^ k ∂ν = γ * ((∫⁻ K, V K ^ k ∂ν) * m) := by
        rw [mul_comm _ m, ← mul_assoc, ENNReal.mul_inv_cancel hγ0 hfin, one_mul]
    _ ≤ γ * ∫⁻ K, V K ^ k * V K ∂ν := by gcongr

end Euclidean

end TauCeti
