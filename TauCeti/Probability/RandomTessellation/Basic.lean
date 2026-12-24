/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Geometry.Convex.Tessellation.Map
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import TauCeti.MeasureTheory.Measure.Count.MeasurePreserving

/-!
# Random tessellations and stationarity

The cells and faces of a tessellation of a real topological vector space `E` are nonempty compact
sets, which carry the Borel σ-algebra of the Vietoris topology (`TauCeti.compactsMeasurableSpace`,
the topology of the Hausdorff metric when `E` is a metric space). The `k`-faces of a set of cells
`T` are recorded by their counting measure `TauCeti.faceMeasure k T`; for a tessellation of a space
of dimension `d` the `d`-face counting measure is the counting measure of the cells.

A *random tessellation* is a map `X : Ω → Set (NonemptyCompacts E)` which is almost surely a
face-to-face tessellation and whose face counting measures `ω ↦ faceMeasure k (X ω)` are
measurable (`TauCeti.IsRandomTessellation`). It is *stationary* when the joint law of its face
counting measures of all dimensions is invariant under translations
(`TauCeti.IsStationaryTessellation`). The face counting measures of a translated tessellation are
the images of the original ones under the translation (`TauCeti.faceMeasure_image_shift`), so
stationarity says that the law of the family `k ↦ faceMeasure k (X ω)` is invariant under the
action of the translations on families of measures
(`TauCeti.IsRandomTessellation.isStationaryTessellation_iff`). In particular the law of the cell
counting measure of a stationary random tessellation is translation invariant
(`TauCeti.IsStationaryTessellation.map_map_count_restrict`). The tessellation of the line by unit
intervals, translated by a uniform random variable on `[0, 1)`, is a stationary random tessellation
(`TauCeti.isStationaryTessellation_image_shift_range_unitIntervalCell`, among the examples).

## Main definitions

* `TauCeti.faceMeasure k T`: the counting measure of the `k`-faces of a set of cells `T`.
* `TauCeti.IsRandomTessellation P X`: `X` is almost surely a face-to-face tessellation, with
  measurable face counting measures.
* `TauCeti.IsStationaryTessellation P X`: the joint law of the face counting measures of `X` is
  invariant under translations.

## Main results

* `TauCeti.faceMeasure_image_map`: the face counting measures of the image of a set of cells under
  a continuous affine equivalence are the images of its face counting measures.
* `TauCeti.faceMeasure_image_shift`: the same for translations.
* `TauCeti.measurable_map_shift`: the translate of an s-finite measure on the nonempty compact sets
  by `x` depends measurably on `x`, as needed for randomly translated tessellations.
* `TauCeti.IsTessellation.faceMeasure_finrank`: the top-dimensional face counting measure of a
  tessellation is the counting measure of its cells.
* `TauCeti.isRandomTessellation_const`: a deterministic face-to-face tessellation is a random
  tessellation.
* `TauCeti.IsRandomTessellation.image_map` and `TauCeti.IsRandomTessellation.image_shift`: the
  image of a random tessellation under a continuous affine equivalence, in particular its translate,
  is a random tessellation.
* `TauCeti.IsStationaryTessellation.map_map_faceMeasure` and
  `TauCeti.IsStationaryTessellation.map_map_count_restrict`: for a stationary random tessellation,
  the law of each face counting measure, and that of the cell counting measure, is invariant under
  translations.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 10.1.2
  and the face processes, p. 449.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.3.1, p. 357.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The **`k`-face counting measure** of a set of cells `T`: the counting measure of its
`k`-faces, a measure on the nonempty compact sets with the Borel σ-algebra of the Vietoris
topology. -/
def faceMeasure (k : ℕ) (T : Set (NonemptyCompacts E)) : Measure (NonemptyCompacts E) :=
  Measure.count.restrict (tessFaces k T)

/-- The defining formula of `TauCeti.faceMeasure`. -/
theorem faceMeasure_def (k : ℕ) (T : Set (NonemptyCompacts E)) :
    faceMeasure k T = Measure.count.restrict (tessFaces k T) :=
  (rfl)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **random tessellation**: a map `X` from a probability space to sets of cells which is almost
surely a face-to-face tessellation and whose face counting measures are measurable. -/
structure IsRandomTessellation (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) : Prop where
  /-- Almost surely, `X` is a tessellation. -/
  ae_isTessellation : ∀ᵐ ω ∂P, IsTessellation (X ω)
  /-- Almost surely, `X` is face-to-face. -/
  ae_isFaceToFace : ∀ᵐ ω ∂P, IsFaceToFace (X ω)
  /-- The face counting measures of `X` are measurable. -/
  measurable_faceMeasure (k : ℕ) : Measurable fun ω ↦ faceMeasure k (X ω)

/-- A random tessellation is **stationary** when the joint law of its face counting measures of
all dimensions is invariant under translations: translating every cell by `x` does not change the
law of `k ↦ faceMeasure k (X ω)`. The condition is meant for random tessellations
(`TauCeti.IsRandomTessellation`), whose face counting measures are measurable, so that these laws
are the images of `P`. -/
def IsStationaryTessellation [ContinuousAdd E] (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) :
    Prop :=
  ∀ x : E, P.map (fun ω k ↦ faceMeasure k ((fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω)) =
    P.map fun ω k ↦ faceMeasure k (X ω)

/-- The defining property of `TauCeti.IsStationaryTessellation`. -/
theorem isStationaryTessellation_iff [ContinuousAdd E] {P : Measure Ω}
    {X : Ω → Set (NonemptyCompacts E)} :
    IsStationaryTessellation P X ↔
      ∀ x : E, P.map (fun ω k ↦ faceMeasure k ((fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω)) =
        P.map fun ω k ↦ faceMeasure k (X ω) :=
  Iff.rfl

end Definitions

section FaceMeasure

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- On a measurable set `A`, the `k`-face counting measure of `T` counts the `k`-faces of `T` in
`A`. -/
theorem faceMeasure_apply [T2Space E] (k : ℕ) (T : Set (NonemptyCompacts E))
    {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    faceMeasure k T A = (A ∩ tessFaces k T).encard := by
  have := borelSpace_nonemptyCompacts E
  rw [faceMeasure_def, Measure.restrict_apply hA]
  rcases (A ∩ tessFaces k T).finite_or_infinite with hfin | hinf
  · exact Measure.count_apply hfin.measurableSet
  · rw [Measure.count_apply_infinite hinf, hinf.encard_eq, ENat.toENNReal_top]

/-- A set of cells in a space of dimension `d` has no `k`-faces for `k > d`, so its `k`-face
counting measure vanishes. -/
theorem faceMeasure_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : finrank ℝ E < k)
    (T : Set (NonemptyCompacts E)) : faceMeasure k T = 0 := by
  rw [faceMeasure_def, tessFaces_eq_empty_of_finrank_lt hk, Measure.restrict_empty]

/-- The face counting measures of the image of a set of cells under a continuous affine
equivalence `e` are the images of its face counting measures under `K ↦ e '' K`. -/
theorem faceMeasure_image_map (e : E ≃ᴬ[ℝ] F) (k : ℕ) (T : Set (NonemptyCompacts E)) :
    faceMeasure k ((fun K ↦ K.map e e.continuous) '' T) =
      (faceMeasure k T).map fun K ↦ K.map e e.continuous := by
  have hemb := e.toHomeomorph.isClosedEmbedding.measurableEmbedding_nonemptyCompacts_map
  have hbij : Function.Bijective fun K : NonemptyCompacts E ↦ K.map e e.continuous := by
    refine ⟨NonemptyCompacts.map_injective e.continuous e.injective, fun K ↦
      ⟨K.map e.symm e.symm.continuous, NonemptyCompacts.ext ?_⟩⟩
    simp only [NonemptyCompacts.coe_map, e.image_symm_image]
  rw [faceMeasure_def, faceMeasure_def, tessFaces_image_map]
  exact ((Measure.measurePreserving_count hemb.measurable hbij).restrict_image_emb hemb
    _).map_eq.symm

/-- The translate `K + x` of a nonempty compact set is its image under the continuous affine
equivalence `y ↦ x + y`. -/
private theorem shift_eq_map_constVAdd [IsTopologicalAddGroup E] (x : E) :
    (fun K ↦ NonemptyCompacts.shift (x, K)) =
      fun K : NonemptyCompacts E ↦ K.map (ContinuousAffineEquiv.constVAdd ℝ E x)
        (ContinuousAffineEquiv.constVAdd ℝ E x).continuous := by
  funext K
  refine NonemptyCompacts.ext ?_
  simp only [NonemptyCompacts.coe_shift, NonemptyCompacts.coe_map]
  refine image_congr fun y _ ↦ ?_
  simp [← ContinuousAffineEquiv.coe_coe, ContinuousAffineEquiv.constVAdd_coe, add_comm]

/-- The translate of a tessellation is a tessellation. -/
theorem IsTessellation.image_shift [IsTopologicalAddGroup E] {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) (x : E) :
    IsTessellation ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) := by
  rw [shift_eq_map_constVAdd]
  exact hT.image_map _

/-- The translate of a face-to-face set of cells is face-to-face. -/
theorem IsFaceToFace.image_shift [IsTopologicalAddGroup E] {T : Set (NonemptyCompacts E)}
    (hT : IsFaceToFace T) (x : E) :
    IsFaceToFace ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) := by
  rw [shift_eq_map_constVAdd]
  exact hT.image_map _

/-- The face counting measures of the translate of a set of cells by `x` are the images of its
face counting measures under the translation by `x`. -/
theorem faceMeasure_image_shift [IsTopologicalAddGroup E] (x : E) (k : ℕ)
    (T : Set (NonemptyCompacts E)) :
    faceMeasure k ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) =
      (faceMeasure k T).map fun K ↦ NonemptyCompacts.shift (x, K) := by
  rw [shift_eq_map_constVAdd, faceMeasure_image_map]

/-- The translation `K ↦ K + x` of nonempty compact sets is measurable. -/
theorem measurable_shift_left [IsTopologicalAddGroup E] (x : E) :
    Measurable fun K : NonemptyCompacts E ↦ NonemptyCompacts.shift (x, K) := by
  rw [shift_eq_map_constVAdd]
  exact (ContinuousAffineEquiv.constVAdd ℝ E x).toHomeomorph.isClosedEmbedding
    |>.measurableEmbedding_nonemptyCompacts_map.measurable

/-- For an s-finite measure `μ` on the nonempty compact sets, the translate of `μ` by `x` depends
measurably on `x`. -/
theorem measurable_map_shift [IsTopologicalAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E (NonemptyCompacts E)] (μ : Measure (NonemptyCompacts E))
    [SFinite μ] : Measurable fun x : E ↦ μ.map fun K ↦ NonemptyCompacts.shift (x, K) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.map_apply (measurable_shift_left _) hA]
  exact measurable_measure_prodMk_left (NonemptyCompacts.measurable_shift hA)

/-- The top-dimensional face counting measure of a tessellation of a space of dimension `d` is the
counting measure of its cells: its `d`-faces are its cells. -/
theorem IsTessellation.faceMeasure_finrank [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) :
    faceMeasure (finrank ℝ E) T = Measure.count.restrict T := by
  rw [faceMeasure_def, hT.tessFaces_finrank]

end FaceMeasure

section Random

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- A deterministic face-to-face tessellation is a random tessellation. -/
theorem isRandomTessellation_const {T : Set (NonemptyCompacts E)} (hT : IsTessellation T)
    (hT' : IsFaceToFace T) : IsRandomTessellation P fun _ ↦ T where
  ae_isTessellation := .of_forall fun _ ↦ hT
  ae_isFaceToFace := .of_forall fun _ ↦ hT'
  measurable_faceMeasure _ := measurable_const

/-- The image of a random tessellation under a continuous affine equivalence is a random
tessellation. -/
theorem IsRandomTessellation.image_map (hX : IsRandomTessellation P X) (e : E ≃ᴬ[ℝ] F) :
    IsRandomTessellation P fun ω ↦ (fun K ↦ K.map e e.continuous) '' X ω where
  ae_isTessellation := hX.ae_isTessellation.mono fun _ h ↦ h.image_map e
  ae_isFaceToFace := hX.ae_isFaceToFace.mono fun _ h ↦ h.image_map e
  measurable_faceMeasure k := by
    simp only [faceMeasure_image_map]
    exact (Measure.measurable_map _ (e.toHomeomorph.isClosedEmbedding
      |>.measurableEmbedding_nonemptyCompacts_map.measurable)).comp (hX.measurable_faceMeasure k)

/-- The joint face counting measure `k ↦ faceMeasure k (X ω)` of a random tessellation is
measurable. -/
theorem IsRandomTessellation.measurable_pi_faceMeasure (hX : IsRandomTessellation P X) :
    Measurable fun ω k ↦ faceMeasure k (X ω) :=
  .of_eval hX.measurable_faceMeasure

variable [IsTopologicalAddGroup E]

/-- The translate of a random tessellation by a fixed vector is a random tessellation. -/
theorem IsRandomTessellation.image_shift (hX : IsRandomTessellation P X) (x : E) :
    IsRandomTessellation P fun ω ↦ (fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω where
  ae_isTessellation := hX.ae_isTessellation.mono fun _ h ↦ h.image_shift x
  ae_isFaceToFace := hX.ae_isFaceToFace.mono fun _ h ↦ h.image_shift x
  measurable_faceMeasure k := by
    simp only [faceMeasure_image_shift]
    exact (Measure.measurable_map _ (measurable_shift_left x)).comp (hX.measurable_faceMeasure k)

/-- Translating every measure of a family of measures on the nonempty compact sets by `x` is a
measurable operation on families. -/
private theorem measurable_pi_map_shift (x : E) :
    Measurable fun (μ : ℕ → Measure (NonemptyCompacts E)) (k : ℕ) ↦
      (μ k).map fun K ↦ NonemptyCompacts.shift (x, K) :=
  .of_eval fun k ↦ (Measure.measurable_map _ (measurable_shift_left x)).comp (measurable_pi_apply k)

/-- A random tessellation is stationary exactly when the law of its joint face counting measure
`k ↦ faceMeasure k (X ω)` is invariant under translating every measure of the family. -/
theorem IsRandomTessellation.isStationaryTessellation_iff (hX : IsRandomTessellation P X) :
    IsStationaryTessellation P X ↔ ∀ x : E,
      (P.map fun ω k ↦ faceMeasure k (X ω)).map
          (fun μ k ↦ (μ k).map fun K ↦ NonemptyCompacts.shift (x, K)) =
        P.map fun ω k ↦ faceMeasure k (X ω) := by
  refine forall_congr' fun x ↦ ?_
  rw [Measure.map_map (measurable_pi_map_shift x) hX.measurable_pi_faceMeasure]
  simp only [Function.comp_def, faceMeasure_image_shift]

/-- For a stationary random tessellation, the law of each face counting measure is invariant
under translations. -/
theorem IsStationaryTessellation.map_map_faceMeasure (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) (k : ℕ) (x : E) :
    P.map (fun ω ↦ (faceMeasure k (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) =
      P.map fun ω ↦ faceMeasure k (X ω) := by
  have h := congrArg (Measure.map fun μ : ℕ → Measure (NonemptyCompacts E) ↦ μ k) (hs x)
  rw [Measure.map_map (measurable_pi_apply k) (hX.image_shift x).measurable_pi_faceMeasure,
    Measure.map_map (measurable_pi_apply k) hX.measurable_pi_faceMeasure] at h
  simpa only [Function.comp_def, faceMeasure_image_shift] using h

/-- For a stationary random tessellation, the law of the counting measure of its cells is
invariant under translations. -/
theorem IsStationaryTessellation.map_map_count_restrict [ContinuousSMul ℝ E] [T2Space E]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    P.map (fun ω ↦ (Measure.count.restrict (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) =
      P.map fun ω ↦ Measure.count.restrict (X ω) := by
  have hae : (fun ω ↦ faceMeasure (finrank ℝ E) (X ω)) =ᵐ[P]
      fun ω ↦ Measure.count.restrict (X ω) :=
    hX.ae_isTessellation.mono fun _ h ↦ h.faceMeasure_finrank
  have hae' : (fun ω ↦ (faceMeasure (finrank ℝ E) (X ω)).map
      fun K ↦ NonemptyCompacts.shift (x, K)) =ᵐ[P]
      fun ω ↦ (Measure.count.restrict (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K) :=
    hX.ae_isTessellation.mono fun _ h ↦ by simp only [h.faceMeasure_finrank]
  rw [← Measure.map_congr hae, ← Measure.map_congr hae']
  exact hs.map_map_faceMeasure hX _ x

end Random

end TauCeti
