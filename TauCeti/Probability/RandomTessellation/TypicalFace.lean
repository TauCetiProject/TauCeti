/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Probability.PointProcess.Window.Cube
public import TauCeti.Probability.RandomMeasure.Intensity
public import TauCeti.Probability.RandomTessellation.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.ConditionalProbability
import TauCeti.Topology.Algebra.Module.SecondCountable

/-!
# Typical faces of a stationary random tessellation

A *centre function* `c` assigns to each nonempty compact set `K` a point `c K`, measurably and
covariantly under translations: `c (K + x) = c K + x` (`TauCeti.IsCentreFunction`). For a random
tessellation `X` the *centred face measure* over a window `B` is the measure
`A ↦ 𝔼 #{F : F a k-face of X, c F ∈ B, F - c F ∈ A}` on nonempty compact sets
(`TauCeti.centredFaceMeasure`); it is the image under `F ↦ F - c F` of the intensity measure of the
`k`-face counting measure restricted to the faces with centre in `B`.

For a stationary random tessellation with finitely many faces per window on average, the centred
face measure over `B` is proportional to the Haar measure of `B`
(`TauCeti.IsStationaryTessellation.measure_smul_centredFaceMeasure`); on `ℝ^d` it is `λ(B)` times
the one over the unit cube `[0, 1)^d`
(`TauCeti.IsStationaryTessellation.centredFaceMeasure_eq_volume_smul`).
Equivalently, the image of the intensity measure of the faces under `F ↦ (c F, F - c F)` is the
product of Lebesgue measure and the centred face measure over the unit cube, which is Campbell's
formula for the faces (`TauCeti.IsStationaryTessellation.lintegral_lintegral_faceMeasure_eq`).

The *intensity* `γ^(k)` of the `k`-faces is the mass of the centred face measure over the unit
cube, the mean number of `k`-faces with centre in `[0, 1)^d` (`TauCeti.faceIntensity`), and the
*typical `k`-face* is its normalization (`TauCeti.typicalFace`). Changing the centre function from
`c` to `c'` only re-centres the typical face by `K ↦ K - c' K`
(`TauCeti.IsStationaryTessellation.map_centredFaceMeasure_recentre`), so the intensity does not
depend on the centre function (`TauCeti.IsStationaryTessellation.faceIntensity_recentre`). The
mean volume of the typical cell is in `TauCeti.Probability.RandomTessellation.ZeroCell`.

Every cell of a tessellation of `ℝ^d` has faces of every dimension `k ≤ d`, and by window
independence the mean number of `k`-faces in the whole space is `γ^(k) λ(ℝ^d)`. So the `k`-face
intensity of a stationary random tessellation is positive exactly for `k ≤ d`
(`TauCeti.IsStationaryTessellation.faceIntensity_ne_zero`,
`TauCeti.IsStationaryTessellation.faceIntensity_eq_zero_iff`); for `k > d` there are no `k`-faces
(`TauCeti.faceIntensity_eq_zero_of_lt`).

## Main definitions

* `TauCeti.centredFaceMeasure P X c k B`: the measure of the centred `k`-faces of `X` with centre
  in `B`.
* `TauCeti.faceIntensity P X c k`: the intensity `γ^(k)` of the `k`-faces of a random tessellation
  of `ℝ^d`.
* `TauCeti.typicalFace P X c k`: the law of the typical `k`-face.

## Main results

* `TauCeti.IsStationaryTessellation.map_shift_intensity_faceMeasure`: the intensity measure of the
  faces of a stationary random tessellation is translation invariant.
* `TauCeti.IsStationaryTessellation.measure_smul_centredFaceMeasure` and
  `TauCeti.IsStationaryTessellation.centredFaceMeasure_eq_volume_smul`: window independence.
* `TauCeti.IsStationaryTessellation.map_intensity_faceMeasure_eq_prod` and
  `TauCeti.IsStationaryTessellation.lintegral_lintegral_faceMeasure_eq`: Campbell's formula for
  the centred faces.
* `TauCeti.IsStationaryTessellation.map_centredFaceMeasure_recentre`,
  `TauCeti.IsStationaryTessellation.map_typicalFace_recentre` and
  `TauCeti.IsStationaryTessellation.faceIntensity_recentre`: a change of centre function re-centres
  the typical face and leaves the intensity unchanged.
* `TauCeti.isProbabilityMeasure_typicalFace`: for a positive finite intensity the typical face is a
  probability measure.
* `TauCeti.IsRandomTessellation.ae_interior_nonempty_intensity_faceMeasure`: almost every cell has
  nonempty interior.
* `TauCeti.IsRandomTessellation.sFinite_intensity_faceMeasure`: the intensity measure of the
  `k`-faces is s-finite, for an s-finite measure `P`.
* `TauCeti.IsStationaryTessellation.sigmaFinite_of_lintegral_intensity_faceMeasure_ne_top`:
  a test for σ-finiteness of the base measure using translates of a face function.
* `TauCeti.IsStationaryTessellation.sigmaFinite_of_centredFaceMeasure_ne_top`: if the mean number of
  `k`-faces with centre in a window with nonempty interior is finite and `k` does not exceed the
  dimension, then `P` is σ-finite.
* `TauCeti.faceIntensity_smul_typicalFace`: for a finite intensity, the centred face measure over
  the unit cube is the intensity times the law of the typical face.
* `TauCeti.IsRandomTessellation.centredFaceMeasure_apply_eq_zero`: the centred `k`-face measure is
  null on a measurable set that almost surely contains no centring of a `k`-face.
* `TauCeti.IsRandomTessellation.ae_centredFaceMeasure_addHaar_interior_eq`: for the centred cell
  measure, the interior of almost every set has the Haar measure of the set.
* `TauCeti.IsRandomTessellation.ae_centredFaceMeasure_measure_ne_zero`: for the centred cell
  measure, almost every set has positive measure under any measure that is positive on
  nonempty open sets.
* `TauCeti.IsStationaryTessellation.faceIntensity_ne_zero` and
  `TauCeti.IsStationaryTessellation.faceIntensity_eq_zero_iff`: the `k`-face intensity is positive
  exactly for `k ≤ d`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 4.1.1 and
  (4.2)–(4.3), p. 101, and the remark on the centre function, p. 102.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.3.2, pp. 358–359.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- The **centred `k`-face measure** of a random tessellation `X` over a window `B`, for a centre
function `c`: the measure `A ↦ 𝔼 #{F : F a k-face of X, c F ∈ B, F - c F ∈ A}`. It is the image
under the centring `F ↦ F - c F` of the intensity measure of the `k`-face counting measure,
restricted to the faces with centre in `B`. -/
def centredFaceMeasure (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E))
    (c : NonemptyCompacts E → E) (k : ℕ) (B : Set E) : Measure (NonemptyCompacts E) :=
  ((Measure.intensity P fun ω ↦ faceMeasure k (X ω)).restrict (c ⁻¹' B)).map
    (NonemptyCompacts.center c)

/-- The defining formula of `TauCeti.centredFaceMeasure`. -/
theorem centredFaceMeasure_def (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E))
    (c : NonemptyCompacts E → E) (k : ℕ) (B : Set E) :
    centredFaceMeasure P X c k B =
      ((Measure.intensity P fun ω ↦ faceMeasure k (X ω)).restrict (c ⁻¹' B)).map
        (NonemptyCompacts.center c) :=
  (rfl)

variable {d : ℕ}

/-- The **intensity** `γ^(k)` of the `k`-faces of a random tessellation `X` of `ℝ^d` for a centre
function `c`: the mean number of `k`-faces with centre in the unit cube `[0, 1)^d`. -/
def faceIntensity (P : Measure Ω) (X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))))
    (c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ℝ≥0∞ :=
  centredFaceMeasure P X c k (unitCube d) univ

/-- The defining formula of `TauCeti.faceIntensity`. -/
theorem faceIntensity_def (P : Measure Ω)
    (X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))))
    (c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    faceIntensity P X c k = centredFaceMeasure P X c k (unitCube d) univ :=
  (rfl)

/-- The law of the **typical `k`-face** of a random tessellation `X` of `ℝ^d` for a centre
function `c`: the centred face measure over the unit cube, normalized by the intensity `γ^(k)`.
The typical cell is the case `k = d`. -/
def typicalFace (P : Measure Ω) (X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))))
    (c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :=
  (faceIntensity P X c k)⁻¹ • centredFaceMeasure P X c k (unitCube d)

/-- The defining formula of `TauCeti.typicalFace`. -/
theorem typicalFace_def (P : Measure Ω)
    (X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))))
    (c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    typicalFace P X c k = (faceIntensity P X c k)⁻¹ • centredFaceMeasure P X c k (unitCube d) :=
  (rfl)

end Definitions

section Apply

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopologyEither E (NonemptyCompacts E)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E} {k : ℕ}

/-- On a measurable set `A`, the centred face measure over `B` is the intensity of the faces with
centre in `B` whose centring lies in `A`. -/
theorem centredFaceMeasure_apply (hc : Measurable c) (B : Set E) {A : Set (NonemptyCompacts E)}
    (hA : MeasurableSet A) :
    centredFaceMeasure P X c k B A = Measure.intensity P (fun ω ↦ faceMeasure k (X ω))
      (c ⁻¹' B ∩ NonemptyCompacts.center c ⁻¹' A) := by
  have hcent := NonemptyCompacts.measurable_center hc
  rw [centredFaceMeasure_def, Measure.map_apply hcent hA, Measure.restrict_apply (hcent hA),
    inter_comm]

/-- On a measurable set `A`, the centred face measure over a measurable window `B` is the mean
number of `k`-faces `F` with `c F ∈ B` and `F - c F ∈ A`. -/
theorem centredFaceMeasure_apply_eq_lintegral (hX : Measurable fun ω ↦ faceMeasure k (X ω))
    (hc : Measurable c) {B : Set E} (hB : MeasurableSet B) {A : Set (NonemptyCompacts E)}
    (hA : MeasurableSet A) :
    centredFaceMeasure P X c k B A =
      ∫⁻ ω, faceMeasure k (X ω) (c ⁻¹' B ∩ NonemptyCompacts.center c ⁻¹' A) ∂P := by
  rw [centredFaceMeasure_apply hc B hA, Measure.intensity_apply hX.aemeasurable
    ((hc hB).inter (NonemptyCompacts.measurable_center hc hA))]

/-- On a measurable set `A`, the centred face measure over a measurable window `B` is the mean
cardinality of the set of `k`-faces `F` with `c F ∈ B` and `F - c F ∈ A`. -/
theorem centredFaceMeasure_apply_eq_lintegral_encard [T2Space E]
    (hX : Measurable fun ω ↦ faceMeasure k (X ω)) (hc : Measurable c) {B : Set E}
    (hB : MeasurableSet B) {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    centredFaceMeasure P X c k B A =
      ∫⁻ ω, ({F ∈ tessFaces k (X ω) | c F ∈ B ∧ NonemptyCompacts.center c F ∈ A}.encard : ℝ≥0∞)
        ∂P := by
  rw [centredFaceMeasure_apply_eq_lintegral hX hc hB hA]
  refine lintegral_congr fun ω ↦ ?_
  rw [faceMeasure_apply k _ ((hc hB).inter (NonemptyCompacts.measurable_center hc hA))]
  congr 2
  ext F
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  tauto

/-- A measurable set of nonempty compact sets that almost surely contains no centring of a `k`-face
of a random tessellation is null for its centred `k`-face measure. -/
theorem IsRandomTessellation.centredFaceMeasure_apply_eq_zero
    (hX : IsRandomTessellation P X) (hc : Measurable c) (B : Set E)
    {S : Set (NonemptyCompacts E)} (hS : MeasurableSet S)
    (hface : ∀ᵐ ω ∂P, ∀ F ∈ tessFaces k (X ω), NonemptyCompacts.center c F ∉ S) :
    centredFaceMeasure P X c k B S = 0 := by
  have hcS := NonemptyCompacts.measurable_center hc hS
  rw [centredFaceMeasure_apply hc B hS]
  refine measure_mono_null inter_subset_right ?_
  rw [(hX.measurable_faceMeasure _).aemeasurable.intensity_apply_eq_zero_iff
    hcS.nullMeasurableSet]
  filter_upwards [hface] with ω hω
  have h : NonemptyCompacts.center c ⁻¹' S ∩ tessFaces k (X ω) = ∅ :=
    eq_empty_of_forall_notMem fun F hF ↦ hω F hF.2 hF.1
  rw [faceMeasure_def, Measure.restrict_apply hcS, h, measure_empty]

end Apply

section Stationary

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- **The intensity measure of the faces of a stationary random tessellation is translation
invariant**: translating every face by `x` does not change the mean number of faces in a set. -/
theorem IsStationaryTessellation.map_shift_intensity_faceMeasure
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (k : ℕ) (x : E) :
    (Measure.intensity P fun ω ↦ faceMeasure k (X ω)).map
        (fun K ↦ NonemptyCompacts.shift (x, K)) =
      Measure.intensity P fun ω ↦ faceMeasure k (X ω) := by
  have hsh := NonemptyCompacts.measurable_shift_left x
  have hmap : Measurable fun μ : Measure (NonemptyCompacts E) ↦
      μ.map fun K ↦ NonemptyCompacts.shift (x, K) := Measure.measurable_map _ hsh
  have hXk := hX.measurable_faceMeasure k
  -- The translated face measures have the law of the face measures.
  rw [Measure.intensity_def, Measure.map_bind hXk.aemeasurable hsh.aemeasurable]
  have h := Measure.bind_map (m := P)
    (f := fun ω ↦ (faceMeasure k (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) (g := id)
    (hmap.comp hXk).aemeasurable aemeasurable_id
  have h' := Measure.bind_map (m := P) hXk.aemeasurable (g := id) aemeasurable_id
  rw [hs.map_shift_faceMeasure_eq hX k x] at h
  exact h.symm.trans h'

variable [ContinuousSMul ℝ E] [T2Space E]

/-- Almost every cell of a random tessellation, for the intensity measure of the cells, has nonempty
interior. -/
theorem IsRandomTessellation.ae_interior_nonempty_intensity_faceMeasure
    (hX : IsRandomTessellation P X) :
    ∀ᵐ (K : NonemptyCompacts E) ∂Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω),
      (interior (K : Set E)).Nonempty := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [Measure.intensity_def]
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  have hA : MeasurableSet {K : NonemptyCompacts E | (interior (K : Set E)).Nonempty} :=
    measurableSet_setOf_interior_nonempty
  rw [ae_iff, ← compl_ofPred,
    (hX.measurable_faceMeasure _).aemeasurable.intensity_apply_eq_zero_iff
      hA.compl.nullMeasurableSet]
  filter_upwards [hX.ae_isTessellation] with ω hω
  rw [hω.faceMeasure_eq_zero_iff, hω.tessFaces_finrank]
  exact fun K hK h ↦ h (hω.interior_nonempty K hK)

/-- Under an s-finite base measure the intensity of the `k`-faces is s-finite, even if the mean
number of faces meeting a compact set is infinite. -/
theorem IsRandomTessellation.sFinite_intensity_faceMeasure [SFinite P]
    (hX : IsRandomTessellation P X) (k : ℕ) :
    SFinite (Measure.intensity P fun ω ↦ faceMeasure k (X ω)) := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simpa [Measure.intensity_def] using inferInstanceAs (SFinite (0 : Measure (NonemptyCompacts E)))
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  have := borelSpace_nonemptyCompacts E
  have hA (n : ℕ) : MeasurableSet
      {F : NonemptyCompacts E | ((F : Set E) ∩ compactCovering E n).Nonempty} :=
    (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
      (isCompact_compactCovering E n).isClosed).measurableSet
  refine (hX.measurable_faceMeasure k).aemeasurable.sFinite_intensity
    ⟨_, fun n ↦ ⟨hA n, ?_⟩, ?_⟩
  · filter_upwards [hX.ae_isTessellation] with ω hω
    rw [faceMeasure_apply k _ (hA n), Ne, ENat.toENNReal_eq_top, encard_eq_top_iff, not_infinite,
      inter_comm]
    exact hω.finite_setOf_tessFaces_inter_nonempty k (isCompact_compactCovering E n)
  · refine eq_univ_of_forall fun F ↦ ?_
    obtain ⟨x, hx⟩ := F.nonempty
    obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    exact mem_iUnion.2 ⟨n, x, hx, hn⟩

/-- For a stationary random tessellation, suppose `g` is a.e. measurable and has finite integral
against the `k`-face intensity. The base measure is σ-finite if almost surely some `k`-face has
a nonempty open set of translations on which `g` is nonzero. -/
theorem IsStationaryTessellation.sigmaFinite_of_lintegral_intensity_faceMeasure_ne_top
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    {k : ℕ} {g : NonemptyCompacts E → ℝ≥0∞}
    (hg : AEMeasurable g (Measure.intensity P fun ω ↦ faceMeasure k (X ω)))
    (hpos : ∀ᵐ ω ∂P, ∃ K ∈ tessFaces k (X ω),
      ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g (NonemptyCompacts.shift (x, K)) ≠ 0)
    (hfin : ∫⁻ K, g K ∂(Measure.intensity P fun ω ↦ faceMeasure k (X ω)) ≠ ∞) :
    SigmaFinite P := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · infer_instance
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  obtain ⟨f, hf, hgf, heq⟩ :=
    hg.exists_measurable_ge_ae_eq_of_ae_le Filter.EventuallyLE.rfl measurable_const fun _ ↦ le_top
  rw [lintegral_congr_ae heq] at hfin
  have hgs (x : E) : Measurable fun K ↦ f (NonemptyCompacts.shift (x, K)) :=
    hf.comp (NonemptyCompacts.measurable_shift_left x)
  refine sigmaFinite_of_ae_exists_ne_zero (f := fun (n : ℕ) ω ↦
    ∫⁻ K, f (NonemptyCompacts.shift (denseSeq E n, K)) ∂faceMeasure k (X ω))
    (fun n ↦ ((Measure.measurable_lintegral (hgs _)).comp
      (hX.measurable_faceMeasure _)).aemeasurable) (fun n ↦ ?_) ?_
  · rwa [← Measure.lintegral_intensity (hX.measurable_faceMeasure _).aemeasurable
      (hgs _).aemeasurable, ← lintegral_map hf (NonemptyCompacts.measurable_shift_left _),
      hs.map_shift_intensity_faceMeasure hX]
  · filter_upwards [hX.ae_isTessellation, hpos] with ω hω hposω
    obtain ⟨K, hK, V, hV, hne, h⟩ := hposω
    obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_mem_open hV hne
    refine ⟨n, fun hz ↦ ?_⟩
    rw [lintegral_eq_zero_iff (hgs _), Filter.EventuallyEq, ae_iff,
      hω.faceMeasure_eq_zero_iff] at hz
    exact hz K hK (ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero (h _ hn)) (hgf _)))

variable [MeasurableSpace E] [OpensMeasurableSpace E] {c : NonemptyCompacts E → E}

/-- For a stationary random tessellation and `k` at most the dimension, the base measure is
σ-finite if the mean number of `k`-faces centred in a window with nonempty interior is finite. -/
theorem IsStationaryTessellation.sigmaFinite_of_centredFaceMeasure_ne_top
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    {k : ℕ} (hk : k ≤ finrank ℝ E) {U : Set E} (hU : (interior U).Nonempty)
    (hfin : centredFaceMeasure P X c k U univ ≠ ∞) : SigmaFinite P := by
  let A := c ⁻¹' interior U
  have hA : MeasurableSet A := hc.measurable isOpen_interior.measurableSet
  refine hs.sigmaFinite_of_lintegral_intensity_faceMeasure_ne_top hX (k := k)
    (measurable_one.indicator hA).aemeasurable ?_ ?_
  · filter_upwards [hX.ae_isTessellation] with ω hω
    -- Apply the normed-space face existence theorem in finite-dimensional coordinates.
    have := hω.finiteDimensional
    let e := (Module.finBasis ℝ E).equivFunL.toContinuousAffineEquiv
    have hfaces := (hω.image_map e).tessFaces_nonempty_iff (k := k)
    rw [tessFaces_image_map, image_nonempty, finrank_pi] at hfaces
    obtain ⟨K, hK⟩ := hfaces.2 (by simpa using hk)
    refine ⟨K, hK, (c K + ·) ⁻¹' interior U, isOpen_interior.preimage (continuous_const_add _),
      hU.preimage (add_left_surjective _), fun x hx ↦ ?_⟩
    have hmem : NonemptyCompacts.shift (x, K) ∈ A := by
      rwa [mem_preimage, hc.apply_shift]
    exact (indicator_of_mem hmem _).trans_ne one_ne_zero
  · obtain rfl | _ := hX.eq_zero_or_finiteDimensional
    · simp [Measure.intensity_def]
    have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
    have := SecondCountableTopology.of_locallyCompact_module ℝ E
    rw [lintegral_indicator_one hA]
    rw [centredFaceMeasure_apply hc.measurable U .univ, preimage_univ, inter_univ] at hfin
    exact ne_top_of_le_ne_top hfin (measure_mono (preimage_mono interior_subset))

end Stationary

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E} {k : ℕ}

/-- For a stationary random tessellation and a measurable set `A` of centred faces, the mean number
of `k`-faces with centre in `B` and centring in `A` is a constant multiple of the Haar measure of
`B`, once it is finite for some window `U` with nonempty interior. -/
private theorem IsStationaryTessellation.exists_centredFaceMeasure_apply_eq_mul
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUm : MeasurableSet U)
    (hU : (interior U).Nonempty) (hfin : centredFaceMeasure P X c k U univ ≠ ∞)
    {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    ∃ s : ℝ≥0∞, ∀ B, MeasurableSet B → centredFaceMeasure P X c k B A = s * μ B := by
  set Θ := Measure.intensity P fun ω ↦ faceMeasure k (X ω)
  have hcent := NonemptyCompacts.measurable_center hc.measurable
  -- `ν B` is the mean number of faces with centre in `B` and centring in `A`.
  set ν : Measure E := (Θ.restrict (NonemptyCompacts.center c ⁻¹' A)).map c
  have hν (B : Set E) (hB : MeasurableSet B) : ν B = centredFaceMeasure P X c k B A := by
    rw [Measure.map_apply hc.measurable hB, Measure.restrict_apply (hc.measurable hB),
      centredFaceMeasure_apply hc.measurable B hA]
  have : ν.IsAddLeftInvariant := by
    refine ⟨fun x ↦ Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply (measurable_const_add x) hB, hν B hB,
      hν _ (measurable_const_add x hB), centredFaceMeasure_apply hc.measurable _ hA,
      centredFaceMeasure_apply hc.measurable _ hA]
    conv_rhs => rw [← hs.map_shift_intensity_faceMeasure hX k x,
      Measure.map_apply (NonemptyCompacts.measurable_shift_left x)
        ((hc.measurable hB).inter (hcent hA))]
    congr 1
    ext F
    simp only [mem_inter_iff, mem_preimage, hc.apply_shift, hc.center_shift, add_comm x]
  have hνU : ν U ≠ ∞ := by
    rw [hν U hUm]
    exact ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hK ↦ measure_lt_top_of_isCompact_of_isAddLeftInvariant' hU hνU hK⟩
  refine ⟨Measure.addHaarScalarFactor ν μ, fun B hB ↦ ?_⟩
  rw [← hν B hB]
  -- Evaluate Haar uniqueness `ν = addHaarScalarFactor ν μ • μ` at `B`.
  have h := congr($(Measure.isAddLeftInvariant_eq_smul ν μ) B)
  rwa [smul_apply, Measure.nnreal_smul_coe_apply] at h

/-- **Window independence of the centred faces.** For a stationary random tessellation whose
`k`-faces have finite mean number with centre in some measurable window `U` with nonempty
interior, the centred face measure over a measurable window `B` is proportional to the Haar measure
of `B`: `μ U • centredFaceMeasure B = μ B • centredFaceMeasure U`. -/
theorem IsStationaryTessellation.measure_smul_centredFaceMeasure
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUm : MeasurableSet U)
    (hU : (interior U).Nonempty) (hfin : centredFaceMeasure P X c k U univ ≠ ∞) {B : Set E}
    (hB : MeasurableSet B) :
    μ U • centredFaceMeasure P X c k B = μ B • centredFaceMeasure P X c k U := by
  ext A hA
  obtain ⟨s, hsA⟩ := hs.exists_centredFaceMeasure_apply_eq_mul hX hc μ hUm hU hfin hA
  simp only [smul_apply, smul_eq_mul, hsA B hB, hsA U hUm]
  ring

/-- **Campbell's formula for the centred faces**, as an identity of measures. For a stationary
random tessellation whose `k`-faces have finite mean number with centre in a measurable window `U`
with nonempty interior and finite Haar measure, the image of the intensity measure of the `k`-faces
under `F ↦ (c F, F - c F)` is the product of the Haar measure `μ` and the centred face measure over
`U` normalized by `μ U`. -/
theorem IsStationaryTessellation.map_intensity_faceMeasure_eq_prod
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUm : MeasurableSet U)
    (hU : (interior U).Nonempty) (hμU : μ U ≠ ∞) (hfin : centredFaceMeasure P X c k U univ ≠ ∞) :
    (Measure.intensity P fun ω ↦ faceMeasure k (X ω)).map
        (fun F ↦ (c F, NonemptyCompacts.center c F)) =
      μ.prod ((μ U)⁻¹ • centredFaceMeasure P X c k U) := by
  have hcent := NonemptyCompacts.measurable_center hc.measurable
  have hμU0 : μ U ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ hU).ne'
  have : IsFiniteMeasure (centredFaceMeasure P X c k U) := ⟨hfin.lt_top⟩
  have := (centredFaceMeasure P X c k U).smul_finite (ENNReal.inv_ne_top.2 hμU0)
  refine (Measure.prod_eq fun B A hB hA ↦ ?_).symm
  -- Window independence evaluated at `A`: `μ U * Q_B A = μ B * Q_U A`.
  have h := congr($(hs.measure_smul_centredFaceMeasure hX hc μ hUm hU hfin hB) A)
  simp only [smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply (hc.measurable.prodMk hcent) (hB.prod hA), mk_preimage_prod,
    ← centredFaceMeasure_apply hc.measurable B hA, smul_apply, smul_eq_mul, mul_left_comm, ← h,
    ← mul_assoc, ENNReal.inv_mul_cancel hμU0 hμU, one_mul]

/-- **Campbell's formula for the centred faces.** Under the hypotheses of
`TauCeti.IsStationaryTessellation.map_intensity_faceMeasure_eq_prod`, the mean of the sum of
`f (c F, F - c F)` over the `k`-faces `F` is `(μ U)⁻¹ ∫∫ f (x, K) dQ(K) dμ(x)`, with `Q` the
centred face measure over `U`. -/
theorem IsStationaryTessellation.lintegral_lintegral_faceMeasure_eq_inv_mul
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUm : MeasurableSet U)
    (hU : (interior U).Nonempty) (hμU : μ U ≠ ∞) (hfin : centredFaceMeasure P X c k U univ ≠ ∞)
    {f : E × NonemptyCompacts E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ F, f (c F, NonemptyCompacts.center c F) ∂faceMeasure k (X ω) ∂P =
      (μ U)⁻¹ * ∫⁻ x, ∫⁻ K, f (x, K) ∂centredFaceMeasure P X c k U ∂μ := by
  have hg : Measurable fun F ↦ (c F, NonemptyCompacts.center c F) :=
    hc.measurable.prodMk (NonemptyCompacts.measurable_center hc.measurable)
  have hμU0 : μ U ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ hU).ne'
  have : IsFiniteMeasure (centredFaceMeasure P X c k U) := ⟨hfin.lt_top⟩
  have := (centredFaceMeasure P X c k U).smul_finite (ENNReal.inv_ne_top.2 hμU0)
  rw [← Measure.lintegral_intensity (f := fun F ↦ f (c F, NonemptyCompacts.center c F))
      (hX.measurable_faceMeasure k).aemeasurable (hf.comp hg).aemeasurable, ← lintegral_map hf hg,
    hs.map_intensity_faceMeasure_eq_prod hX hc μ hUm hU hμU hfin, lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul _ (hf.lintegral_prod_right')]
  simp only [lintegral_smul_measure, smul_eq_mul]

/-- A window `U` with nonempty interior contains a bounded window with nonempty interior, and the
mean number of faces with centre in it is at most the one for `U`. -/
private theorem exists_isBounded_centredFaceMeasure_ne_top (hc : Measurable c) {U : Set E}
    (hUm : MeasurableSet U) (hU : (interior U).Nonempty)
    (hfin : centredFaceMeasure P X c k U univ ≠ ∞) :
    ∃ V ⊆ U, MeasurableSet V ∧ (interior V).Nonempty ∧ Bornology.IsBounded V ∧
      centredFaceMeasure P X c k V univ ≠ ∞ := by
  obtain ⟨x, hx⟩ := hU
  refine ⟨U ∩ Metric.ball x 1, inter_subset_left, hUm.inter measurableSet_ball, ⟨x, ?_⟩,
    Metric.isBounded_ball.subset inter_subset_right, ne_top_of_le_ne_top hfin ?_⟩
  · rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact ⟨hx, Metric.mem_ball_self one_pos⟩
  · simp only [centredFaceMeasure_apply hc _ MeasurableSet.univ]
    exact measure_mono (inter_subset_inter_left _ (preimage_mono inter_subset_left))

/-- **Re-centring the faces** (Schneider–Weil, p. 102). For a stationary random tessellation whose
`k`-faces have finite mean number with centre in some measurable window with nonempty interior for
the centre function `c`, the centred face measure over a measurable window `B` for another centre
function `c'` is the image of the one for `c` under the re-centring `K ↦ K - c' K`. -/
theorem IsStationaryTessellation.map_centredFaceMeasure_recentre
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    {c' : NonemptyCompacts E → E} (hc' : IsCentreFunction c') {U : Set E}
    (hUm : MeasurableSet U) (hU : (interior U).Nonempty)
    (hfin : centredFaceMeasure P X c k U univ ≠ ∞) {B : Set E} (hB : MeasurableSet B) :
    (centredFaceMeasure P X c k B).map (NonemptyCompacts.center c') =
      centredFaceMeasure P X c' k B := by
  obtain ⟨V, -, hVm, hV, hVb, hVfin⟩ :=
    exists_isBounded_centredFaceMeasure_ne_top hc.measurable hUm hU hfin
  set μ : Measure E := Measure.addHaar
  set Q := (μ V)⁻¹ • centredFaceMeasure P X c k V
  have : IsFiniteMeasure (centredFaceMeasure P X c k V) := ⟨hVfin.lt_top⟩
  have hcent := NonemptyCompacts.measurable_center hc.measurable
  have hcent' := NonemptyCompacts.measurable_center hc'.measurable
  have hprod := hs.map_intensity_faceMeasure_eq_prod hX hc μ hVm hV hVb.measure_lt_top.ne hVfin
  -- Both sides are `μ B` times the `Q`-measure of the sets whose `c'`-centring lies in `A`.
  have hrect {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
      centredFaceMeasure P X c k B A = μ B * Q A := by
    rw [centredFaceMeasure_apply hc.measurable B hA, ← mk_preimage_prod,
      ← Measure.map_apply (hc.measurable.prodMk hcent) (hB.prod hA), hprod,
      Measure.prod_prod]
  have hh : Measurable fun p : E × NonemptyCompacts E ↦
      (p.1 + c' p.2, NonemptyCompacts.center c' p.2) :=
    (measurable_fst.add (hc'.measurable.comp measurable_snd)).prodMk (hcent'.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hcent' hA, hrect (hcent' hA), centredFaceMeasure_apply hc'.measurable B hA,
    ← mk_preimage_prod, ← Measure.map_apply (hc'.measurable.prodMk hcent') (hB.prod hA)]
  -- The `c'`-centres and `c'`-centrings are functions of the `c`-centres and `c`-centrings.
  have hcomp : (fun F ↦ (c' F, NonemptyCompacts.center c' F)) =
      (fun p : E × NonemptyCompacts E ↦ (p.1 + c' p.2, NonemptyCompacts.center c' p.2)) ∘
        fun F ↦ (c F, NonemptyCompacts.center c F) := by
    funext F
    simp only [Function.comp_apply, hc'.center_center, add_comm (c F),
      ← hc'.apply_eq_apply_center_add c F]
  rw [hcomp, ← Measure.map_map hh (hc.measurable.prodMk hcent), hprod,
    Measure.map_apply hh (hB.prod hA), Measure.prod_apply_symm (hh (hB.prod hA)),
    ← lintegral_indicator_const (hcent' hA)]
  refine lintegral_congr fun K ↦ ?_
  -- The section at `K` is the translate of `B` by `-c' K` when `K - c' K ∈ A`, and empty otherwise.
  by_cases hK : NonemptyCompacts.center c' K ∈ A
  · rw [indicator_of_mem (mem_preimage.2 hK), ← measure_preimage_add_right μ (c' K) B]
    congr 1
    ext x
    simp [hK]
  · rw [indicator_of_notMem (mt mem_preimage.1 hK), eq_comm, ← measure_empty (μ := μ)]
    congr 1
    ext x
    simp [hK]

end Window

section CellMeasure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E}

/-- The centred cells of a random tessellation have nonempty interiors, so for a measure
that is positive on nonempty open sets, almost every set has positive measure under the centred
cell measure. -/
theorem IsRandomTessellation.ae_centredFaceMeasure_measure_ne_zero
    (hX : IsRandomTessellation P X) (hc : Measurable c) (U : Set E) (μ : Measure E)
    [μ.IsOpenPosMeasure] :
    ∀ᵐ (K : NonemptyCompacts E) ∂centredFaceMeasure P X c (finrank ℝ E) U, μ (K : Set E) ≠ 0 := by
  by_cases hP : P = 0
  · simp [hP, centredFaceMeasure_def, Measure.intensity_def]
  obtain ⟨T, hT⟩ := hX.exists_isTessellation hP
  have := hT.locallyCompactSpace
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  have hi : ∀ᵐ (K : NonemptyCompacts E) ∂centredFaceMeasure P X c (finrank ℝ E) U,
      (interior (K : Set E)).Nonempty := by
    rw [centredFaceMeasure_def, ae_map_iff (NonemptyCompacts.measurable_center hc).aemeasurable
      measurableSet_setOf_interior_nonempty]
    refine ae_restrict_of_ae (hX.ae_interior_nonempty_intensity_faceMeasure.mono fun K hK ↦ ?_)
    rw [NonemptyCompacts.interior_center]
    exact hK.image _
  exact hi.mono fun K hK h0 ↦
    isOpen_interior.measure_ne_zero μ hK (measure_mono_null interior_subset h0)

end CellMeasure

section CellHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E}

/-- The centred cells of a random tessellation are convex, so for a Haar measure their interiors
almost surely have the measure of the cells under the centred cell measure. -/
theorem IsRandomTessellation.ae_centredFaceMeasure_addHaar_interior_eq
    (hX : IsRandomTessellation P X) (hc : Measurable c) (U : Set E) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    ∀ᵐ (K : NonemptyCompacts E) ∂centredFaceMeasure P X c (finrank ℝ E) U,
      μ (interior (K : Set E)) = μ (K : Set E) := by
  by_cases hP : P = 0
  · simp [hP, centredFaceMeasure_def, Measure.intensity_def]
  obtain ⟨T, hT⟩ := hX.exists_isTessellation hP
  have := hT.finiteDimensional
  have hmint : Measurable fun K : NonemptyCompacts E ↦ μ (interior (K : Set E)) :=
    measurable_measure_prodMk_right (μ := μ) measurableSet_setOfPred_mem_interior
  rw [ae_iff]
  refine hX.centredFaceMeasure_apply_eq_zero hc U
    (measurableSet_eq_fun hmint NonemptyCompacts.measurable_measure_coe).compl
    (hX.ae_isTessellation.mono fun ω hT K hK ↦ ?_)
  rw [hT.tessFaces_finrank] at hK
  simp only [mem_ofPred_eq, not_not]
  refine measure_interior_of_null_frontier (Convex.addHaar_frontier μ ?_)
  rw [NonemptyCompacts.coe_center]
  simpa only [sub_eq_neg_add] using (hT.convex K hK).translate (-c K)

end CellHaar

section Euclidean

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
  {c c' : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)} {k : ℕ}

/-- The intensity `γ^(k)` is the mean number of `k`-faces with centre in the unit cube. -/
theorem faceIntensity_eq_lintegral (hX : Measurable fun ω ↦ faceMeasure k (X ω))
    (hc : Measurable c) :
    faceIntensity P X c k = ∫⁻ ω, faceMeasure k (X ω) (c ⁻¹' unitCube d) ∂P := by
  rw [faceIntensity_def, centredFaceMeasure_apply_eq_lintegral hX hc (measurableSet_unitCube d)
    MeasurableSet.univ, preimage_univ, inter_univ]

/-- **Window independence of the centred faces** on `ℝ^d` (Schneider–Weil, Theorem 4.1.1). For a
stationary random tessellation with finite `k`-face intensity, the centred face measure over a
measurable window `B` is `λ(B)` times the one over the unit cube. -/
theorem IsStationaryTessellation.centredFaceMeasure_eq_volume_smul
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c k ≠ ∞) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    centredFaceMeasure P X c k B = volume B • centredFaceMeasure P X c k (unitCube d) := by
  simpa using hs.measure_smul_centredFaceMeasure hX hc volume (measurableSet_unitCube d)
    (interior_unitCube_nonempty d) hfin hB

/-- **Campbell's formula for the centred faces** on `ℝ^d` (Schneider–Weil, Theorem 4.1.1, (4.3)).
For a stationary random tessellation with finite `k`-face intensity, the mean of the sum of
`f (c F, F - c F)` over the `k`-faces `F` is `∫∫ f (x, K) dQ(K) dx`, with `Q` the centred face
measure over the unit cube, which is `γ^(k)` times the law of the typical `k`-face. -/
theorem IsStationaryTessellation.lintegral_lintegral_faceMeasure_eq
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c k ≠ ∞)
    {f : EuclideanSpace ℝ (Fin d) × NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ F, f (c F, NonemptyCompacts.center c F) ∂faceMeasure k (X ω) ∂P =
      ∫⁻ x, ∫⁻ K, f (x, K) ∂centredFaceMeasure P X c k (unitCube d) := by
  simpa using hs.lintegral_lintegral_faceMeasure_eq_inv_mul hX hc volume
    (measurableSet_unitCube d) (interior_unitCube_nonempty d) (by simp) hfin hf

/-- **The intensity does not depend on the centre function** (Schneider–Weil, p. 102). For a
stationary random tessellation with finite `k`-face intensity for the centre function `c`, the
`k`-face intensity for any other centre function `c'` is the same. -/
theorem IsStationaryTessellation.faceIntensity_recentre (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) (hc : IsCentreFunction c) (hc' : IsCentreFunction c')
    (hfin : faceIntensity P X c k ≠ ∞) : faceIntensity P X c' k = faceIntensity P X c k := by
  rw [faceIntensity_def, faceIntensity_def, ← hs.map_centredFaceMeasure_recentre hX hc hc'
    (measurableSet_unitCube d) (interior_unitCube_nonempty d) hfin (measurableSet_unitCube d),
    Measure.map_apply (NonemptyCompacts.measurable_center hc'.measurable) MeasurableSet.univ,
    preimage_univ]

/-- **Re-centring the typical face** (Schneider–Weil, p. 102). For a stationary random
tessellation with finite `k`-face intensity for the centre function `c`, the typical `k`-face for
another centre function `c'` is the image of the one for `c` under `K ↦ K - c' K`. -/
theorem IsStationaryTessellation.map_typicalFace_recentre (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) (hc : IsCentreFunction c) (hc' : IsCentreFunction c')
    (hfin : faceIntensity P X c k ≠ ∞) :
    (typicalFace P X c k).map (NonemptyCompacts.center c') = typicalFace P X c' k := by
  rw [typicalFace_def, typicalFace_def,
    Measure.map_smul _ (NonemptyCompacts.measurable_center hc'.measurable).aemeasurable,
    hs.map_centredFaceMeasure_recentre hX hc hc' (measurableSet_unitCube d)
      (interior_unitCube_nonempty d) hfin (measurableSet_unitCube d),
    hs.faceIntensity_recentre hX hc hc' hfin]

/-- A tessellation of `ℝ^d` has no `k`-faces for `k > d`, so the `k`-face intensity vanishes. -/
theorem faceIntensity_eq_zero_of_lt (hk : d < k) : faceIntensity P X c k = 0 := by
  have h (ω : Ω) : faceMeasure k (X ω) = 0 :=
    faceMeasure_eq_zero_of_finrank_lt (by rwa [finrank_euclideanSpace_fin]) _
  simp [faceIntensity_def, centredFaceMeasure_def, Measure.intensity_def, h]

/-- **The face intensities are positive.** A stationary random tessellation of `ℝ^d` under a
nonzero measure has positive `k`-face intensity `γ^(k)` for every `k ≤ d`, whatever the centre
function. -/
theorem IsStationaryTessellation.faceIntensity_ne_zero [NeZero P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hk : k ≤ d) : faceIntensity P X c k ≠ 0 := by
  intro h0
  have hXk := hX.measurable_faceMeasure k
  have hm : Measurable fun ω ↦ faceMeasure k (X ω) univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp hXk
  -- By window independence for the window `ℝ^d`, there are almost surely no `k`-faces.
  have hzero : centredFaceMeasure P X c k univ univ = 0 := by
    rw [hs.centredFaceMeasure_eq_volume_smul hX hc (by simp [h0]) MeasurableSet.univ,
      smul_apply, ← faceIntensity_def, h0, smul_zero]
  rw [centredFaceMeasure_apply_eq_lintegral hXk hc.measurable MeasurableSet.univ
      MeasurableSet.univ, preimage_univ, preimage_univ, inter_univ,
    lintegral_eq_zero_iff hm] at hzero
  obtain ⟨ω, hω, hT⟩ := (hzero.and hX.ae_isTessellation).exists
  -- But a tessellation of `ℝ^d` has `k`-faces.
  obtain ⟨F, hF⟩ := (hT.tessFaces_nonempty_iff (k := k)).2 (by rwa [finrank_euclideanSpace_fin])
  dsimp only [Pi.zero_apply] at hω
  rw [faceMeasure_apply k _ MeasurableSet.univ, univ_inter, ENat.toENNReal_eq_zero,
    encard_eq_zero] at hω
  simp [hω] at hF

/-- The `k`-face intensity of a stationary random tessellation of `ℝ^d` under a nonzero measure
vanishes exactly for `k > d`. -/
theorem IsStationaryTessellation.faceIntensity_eq_zero_iff [NeZero P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) : faceIntensity P X c k = 0 ↔ d < k :=
  ⟨fun h ↦ not_le.1 fun hk ↦ hs.faceIntensity_ne_zero hX hc hk h, faceIntensity_eq_zero_of_lt⟩

/-- The typical `k`-face is a probability measure when the `k`-face intensity is positive and
finite. -/
theorem isProbabilityMeasure_typicalFace (h0 : faceIntensity P X c k ≠ 0)
    (hfin : faceIntensity P X c k ≠ ∞) : IsProbabilityMeasure (typicalFace P X c k) := by
  refine ⟨?_⟩
  rw [typicalFace_def, smul_apply, smul_eq_mul, ← faceIntensity_def,
    ENNReal.inv_mul_cancel h0 hfin]

/-- For a finite intensity `γ^(k)`, the centred `k`-face measure over the unit cube is `γ^(k)`
times the law of the typical `k`-face; for `γ^(k) = 0` both sides vanish. -/
theorem faceIntensity_smul_typicalFace (hfin : faceIntensity P X c k ≠ ∞) :
    faceIntensity P X c k • typicalFace P X c k = centredFaceMeasure P X c k (unitCube d) := by
  -- The typical face is the centred face measure conditioned on the whole space.
  have h : typicalFace P X c k =
      ProbabilityTheory.cond (centredFaceMeasure P X c k (unitCube d)) univ := by
    ext A
    rw [typicalFace_def, smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply .univ, univ_inter,
      faceIntensity_def]
  rw [faceIntensity_def] at hfin ⊢
  rw [h, ProbabilityTheory.measure_smul_cond hfin, Measure.restrict_univ]

/-- A stationary random tessellation of `ℝ^d` with finite `k`-face intensity for `k ≤ d` lives on a
σ-finite measure space. -/
theorem IsStationaryTessellation.sigmaFinite_of_faceIntensity_ne_top
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hk : k ≤ d) (hfin : faceIntensity P X c k ≠ ∞) : SigmaFinite P :=
  hs.sigmaFinite_of_centredFaceMeasure_ne_top hX hc (k := k)
    (by rwa [finrank_euclideanSpace_fin]) (interior_unitCube_nonempty d)
    (by rwa [← faceIntensity_def])

end Euclidean

end TauCeti
