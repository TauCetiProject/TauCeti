/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.Geometry.Convex.Tessellation.Map
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.MeasureTheory.Measure.Count.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Measurability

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
(`TauCeti.IsStationaryTessellation.map_shift_count_restrict_eq`).

A tessellation of a Hausdorff real topological vector space has countably many faces, so its face
counting measures are s-finite (`TauCeti.IsTessellation.sFinite_faceMeasure`). A deterministic
face-to-face tessellation, translated by a random vector, is a random tessellation
(`TauCeti.isRandomTessellation_image_shift_const`). If the
tessellation is invariant under the translations by a countable subgroup `Λ` and the random vector
is distributed according to a translation-invariant measure restricted to a fundamental domain of
`Λ`, the translate is stationary
(`TauCeti.isStationaryTessellation_image_shift_of_isAddFundamentalDomain`): translating it by `x`
replaces the fundamental domain by another one. The tessellation of the line by unit intervals,
translated by a uniform random variable on `[0, 1)`, is an instance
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
* `TauCeti.IsTessellation.faceMeasure_finrank`: the top-dimensional face counting measure of a
  tessellation is the counting measure of its cells.
* `TauCeti.IsTessellation.faceMeasure_finrank_eq_zero_iff`: that measure of a set vanishes
  exactly when the set contains no cell.
* `TauCeti.IsTessellation.sFinite_faceMeasure`: the face counting measures of a tessellation are
  s-finite.
* `TauCeti.isRandomTessellation_const`: a deterministic face-to-face tessellation is a random
  tessellation.
* `TauCeti.IsRandomTessellation.image_map` and `TauCeti.IsRandomTessellation.image_shift`: the
  image of a random tessellation under a continuous affine equivalence, in particular its translate,
  is a random tessellation.
* `TauCeti.measurable_faceMeasure_image_shift`: for s-finite face counting measures, those of the
  translate by `u` depend measurably on `u`.
* `TauCeti.isRandomTessellation_image_shift_const`: a deterministic face-to-face tessellation,
  translated by a random vector, is a random tessellation.
* `TauCeti.isStationaryTessellation_image_shift_of_isAddFundamentalDomain`: a tessellation with
  s-finite face counting measures invariant under a countable group of translations, translated by
  a random vector uniform on a fundamental domain, is stationary.
* `TauCeti.IsStationaryTessellation.map_shift_faceMeasure_eq` and
  `TauCeti.IsStationaryTessellation.map_shift_count_restrict_eq`: for a stationary random
  tessellation, the law of each face counting measure, and that of the cell counting measure, is
  invariant under translations.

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

/-- A **random tessellation**: a map `X` from a measure space `(Ω, P)` to sets of cells which is
`P`-almost surely a face-to-face tessellation and whose face counting measures are measurable. The
measure `P` is not required to be a probability measure. -/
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

/-- The face counting measures of the translate of a set of cells by `x` are the images of its
face counting measures under the translation by `x`. -/
theorem faceMeasure_image_shift [ContinuousAdd E] (x : E) (k : ℕ)
    (T : Set (NonemptyCompacts E)) :
    faceMeasure k ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) =
      (faceMeasure k T).map fun K ↦ NonemptyCompacts.shift (x, K) := by
  simp_rw [NonemptyCompacts.shift_eq_map_constVAdd ℝ, faceMeasure_image_map]

/-- The top-dimensional face counting measure of a tessellation of a space of dimension `d` is the
counting measure of its cells: its `d`-faces are its cells. -/
theorem IsTessellation.faceMeasure_finrank [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) :
    faceMeasure (finrank ℝ E) T = Measure.count.restrict T := by
  rw [faceMeasure_def, hT.tessFaces_finrank]

/-- The top-dimensional face counting measure of a tessellation gives mass zero to a set exactly
when no cell belongs to the set. -/
theorem IsTessellation.faceMeasure_finrank_eq_zero_iff [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {T : Set (NonemptyCompacts E)} (hT : IsTessellation T)
    {A : Set (NonemptyCompacts E)} : faceMeasure (finrank ℝ E) T A = 0 ↔ ∀ K ∈ T, K ∉ A := by
  have := borelSpace_nonemptyCompacts E
  rw [hT.faceMeasure_finrank, Measure.restrict_apply' hT.countable.measurableSet,
    Measure.count_eq_zero_iff, ← disjoint_iff_inter_eq_empty, disjoint_right]

/-- The face counting measures of a tessellation of a Hausdorff real topological vector space are
s-finite, since it has countably many faces. -/
theorem IsTessellation.sFinite_faceMeasure [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) (k : ℕ) :
    SFinite (faceMeasure k T) := by
  have := borelSpace_nonemptyCompacts E
  rw [faceMeasure_def]
  exact Measure.sFinite_count_restrict (hT.countable_tessFaces k)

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

/-- A space with a random tessellation under a nonzero measure has a tessellation. -/
theorem IsRandomTessellation.exists_isTessellation (hX : IsRandomTessellation P X) (hP : P ≠ 0) :
    ∃ T : Set (NonemptyCompacts E), IsTessellation T :=
  have : NeZero P := ⟨hP⟩
  let ⟨ω, hT⟩ := hX.ae_isTessellation.exists
  ⟨X ω, hT⟩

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

/-- A Hausdorff real topological vector space with a random tessellation under a nonzero measure is
finite-dimensional. -/
theorem IsRandomTessellation.eq_zero_or_finiteDimensional [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (hX : IsRandomTessellation P X) :
    P = 0 ∨ FiniteDimensional ℝ E := by
  refine (eq_zero_or_neZero P).imp_right fun h ↦ ?_
  have := ae_neBot.2 h.ne
  obtain ⟨ω, hω⟩ := hX.ae_isTessellation.exists
  exact hω.finiteDimensional

/-- The joint face counting measure `k ↦ faceMeasure k (X ω)` of a random tessellation is
measurable. -/
theorem IsRandomTessellation.measurable_pi_faceMeasure (hX : IsRandomTessellation P X) :
    Measurable fun ω k ↦ faceMeasure k (X ω) :=
  .of_eval hX.measurable_faceMeasure

section Shift

variable [ContinuousAdd E]

/-- The translate of a random tessellation by a fixed vector is a random tessellation. -/
theorem IsRandomTessellation.image_shift (hX : IsRandomTessellation P X) (x : E) :
    IsRandomTessellation P fun ω ↦ (fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω := by
  simp_rw [NonemptyCompacts.shift_eq_map_constVAdd ℝ]
  exact hX.image_map _

/-- A random tessellation is stationary exactly when the law of its joint face counting measure
`k ↦ faceMeasure k (X ω)` is invariant under translating every measure of the family. -/
theorem IsRandomTessellation.isStationaryTessellation_iff (hX : IsRandomTessellation P X) :
    IsStationaryTessellation P X ↔ ∀ x : E,
      (P.map fun ω k ↦ faceMeasure k (X ω)).map
          (fun μ k ↦ (μ k).map fun K ↦ NonemptyCompacts.shift (x, K)) =
        P.map fun ω k ↦ faceMeasure k (X ω) := by
  refine forall_congr' fun x ↦ ?_
  -- Translating every measure of a family by `x` is measurable on families.
  have hshift : Measurable fun (μ : ℕ → Measure (NonemptyCompacts E)) (k : ℕ) ↦
      (μ k).map fun K ↦ NonemptyCompacts.shift (x, K) :=
    .of_eval fun k ↦ (Measure.measurable_map _ (NonemptyCompacts.measurable_shift_left x)).comp
      (measurable_pi_apply k)
  rw [Measure.map_map hshift hX.measurable_pi_faceMeasure]
  simp only [Function.comp_def, faceMeasure_image_shift]

/-- For a stationary random tessellation, the law of each face counting measure is invariant
under translations. -/
theorem IsStationaryTessellation.map_shift_faceMeasure_eq (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) (k : ℕ) (x : E) :
    P.map (fun ω ↦ (faceMeasure k (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) =
      P.map fun ω ↦ faceMeasure k (X ω) := by
  have h := congrArg (Measure.map fun μ : ℕ → Measure (NonemptyCompacts E) ↦ μ k) (hs x)
  rw [Measure.map_map (measurable_pi_apply k) (hX.image_shift x).measurable_pi_faceMeasure,
    Measure.map_map (measurable_pi_apply k) hX.measurable_pi_faceMeasure] at h
  simpa only [Function.comp_def, faceMeasure_image_shift] using h

end Shift

/-- For a stationary random tessellation, the law of the counting measure of its cells is
invariant under translations. -/
theorem IsStationaryTessellation.map_shift_count_restrict_eq [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E]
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
  exact hs.map_shift_faceMeasure_eq hX _ x

end Random

section RandomTranslate

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopologyEither E (NonemptyCompacts E)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Set (NonemptyCompacts E)} {U : Ω → E}

/-- If the `k`-face counting measure of a set of cells `T` is s-finite, that of the translate of
`T` by `u` depends measurably on `u`. -/
theorem measurable_faceMeasure_image_shift (k : ℕ) [SFinite (faceMeasure k T)] :
    Measurable fun u : E ↦ faceMeasure k ((fun K ↦ NonemptyCompacts.shift (u, K)) '' T) := by
  simp only [faceMeasure_image_shift]
  exact MeasureTheory.measurable_map_of_measurable_uncurry
    (f := fun u K ↦ NonemptyCompacts.shift (u, K)) NonemptyCompacts.measurable_shift

/-- **A randomly translated periodic tessellation is stationary.** Let `T` be a set of cells with
s-finite face counting measures which is invariant under the translations by the vectors of a
countable subgroup `Λ`, let `D` be a fundamental domain of `Λ` for a translation-invariant measure
`μ`, and let `U` be a random vector with law `μ` restricted to `D`. Then the translate of `T` by `U`
is stationary. -/
theorem isStationaryTessellation_image_shift_of_isAddFundamentalDomain [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddLeftInvariant] {Λ : AddSubgroup E} [Countable Λ] {D : Set E}
    (hD : IsAddFundamentalDomain Λ D μ) [∀ k, SFinite (faceMeasure k T)]
    (hΛ : ∀ v ∈ Λ, (fun K ↦ NonemptyCompacts.shift (v, K)) '' T = T) (hU : AEMeasurable U P)
    (hUlaw : P.map U = μ.restrict D) :
    IsStationaryTessellation P fun ω ↦ (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' T := by
  -- The joint face counting measure `F u` of the translate of `T` by `u` is `Λ`-periodic.
  set F : E → ℕ → Measure (NonemptyCompacts E) := fun u k ↦
    faceMeasure k ((fun K ↦ NonemptyCompacts.shift (u, K)) '' T) with hF
  have hFm : Measurable F := .of_eval fun k ↦ measurable_faceMeasure_image_shift k
  have hper (v : Λ) (u : E) : F (v + u) = F u := by
    have h : (fun K ↦ NonemptyCompacts.shift ((v : E) + u, K)) '' T =
        (fun K ↦ NonemptyCompacts.shift (u, K)) ''
          ((fun K ↦ NonemptyCompacts.shift ((v : E), K)) '' T) := by
      simp only [image_image, NonemptyCompacts.shift_shift]
    simp only [hF, h, hΛ v v.property]
  refine isStationaryTessellation_iff.2 fun x ↦ ?_
  have hFx : Measurable (F ∘ (· + x)) := hFm.comp (measurable_add_const x)
  simp only [image_image, NonemptyCompacts.shift_shift]
  -- By definition of `F`, the goal is `P.map (fun ω ↦ F (U ω + x)) = P.map (fun ω ↦ F (U ω))`.
  change P.map ((F ∘ (· + x)) ∘ U) = P.map (F ∘ U)
  rw [← AEMeasurable.map_map_of_aemeasurable hFx.aemeasurable hU,
    ← AEMeasurable.map_map_of_aemeasurable hFm.aemeasurable hU, hUlaw]
  -- Translating by `x` replaces `D` by the fundamental domain `D - x`, and the `Λ`-invariant event
  -- `F (· + x) ∈ A` has the same measure on both.
  have hD' : IsAddFundamentalDomain Λ ((· + x) ⁻¹' D) μ :=
    hD.preimage_of_equiv (measurePreserving_add_right μ x).quasiMeasurePreserving
      Function.bijective_id fun g y ↦ by simp [AddSubgroup.vadd_def, add_assoc]
  ext A hA
  rw [Measure.map_apply hFx hA, Measure.map_apply hFm hA, Measure.restrict_apply (hFx hA),
    Measure.restrict_apply (hFm hA), hD.measure_set_eq hD' (hFx hA) fun g ↦ ?_, preimage_comp,
    ← preimage_inter, measure_preimage_add_right]
  ext y
  simp [AddSubgroup.vadd_def, ← hper g (y + x), add_assoc]

end RandomTranslate

section RandomTranslateTessellation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopologyEither E (NonemptyCompacts E)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Set (NonemptyCompacts E)} {U : Ω → E}

/-- A deterministic face-to-face tessellation of a Hausdorff real topological vector space,
translated by a random vector `U`, is a random tessellation. -/
theorem isRandomTessellation_image_shift_const (hT : IsTessellation T) (hT' : IsFaceToFace T)
    (hU : Measurable U) :
    IsRandomTessellation P fun ω ↦ (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' T where
  ae_isTessellation := .of_forall fun ω ↦ hT.image_shift (U ω)
  ae_isFaceToFace := .of_forall fun ω ↦ hT'.image_shift (U ω)
  measurable_faceMeasure k :=
    have := hT.sFinite_faceMeasure k
    (measurable_faceMeasure_image_shift k).comp hU

end RandomTranslateTessellation

end TauCeti
