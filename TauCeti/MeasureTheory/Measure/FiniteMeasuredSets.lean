/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UniformSpace.Separation
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Topology.EMetricSpace.SeparationQuotient

/-!
# The metric space of finite-measure sets modulo null sets

For an arbitrary measure `μ`, the measurable sets of finite measure carry the pseudo-distance
`μ (s ∆ t)`. They form the type `TauCeti.FiniteMeasuredSets μ`, the finite-measure part of
Mathlib's `MeasureTheory.MeasuredSets μ`. The extended distance of `MeasuredSets μ` is finite on
these sets, so it is turned into the real pseudo-distance `μ.real (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.dist_def`).

Two sets are at distance zero exactly when they agree almost everywhere
(`TauCeti.FiniteMeasuredSets.inseparable_iff`). The separation quotient
`SeparationQuotient (FiniteMeasuredSets μ)` is therefore the metric space of finite-measure sets
modulo null sets: two sets have the same class exactly when they agree almost everywhere
(`TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`), and the distance of two classes is the measure
of the symmetric difference of any representatives (`TauCeti.FiniteMeasuredSets.dist_mk_mk`,
`TauCeti.FiniteMeasuredSets.edist_mk_mk`). For a finite measure every measurable set appears and
this is the measure algebra of `μ` with its usual metric. For an arbitrary measure only the sets of
finite measure appear.

Separability of this metric space is separability of the measure
(`TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`). This is the condition on
the measure in the separability criterion for Bochner spaces: for `1 ≤ p < ∞` and nonzero
`Lᵖ(μ; E)`, the space `Lᵖ(μ; E)` is separable exactly when `μ` is separable and the coefficient
space `E` is separable.

The quotient is natural in the measure space:

* A measure-preserving map `f` pulls finite-measure sets back to finite-measure sets
  (`TauCeti.FiniteMeasuredSets.preimage`), preserving the distance, so it induces an isometry of
  the quotients (`TauCeti.FiniteMeasuredSets.isometry_map_preimage`). This pullback respects
  identities and composition and depends only on the almost everywhere class of `f`
  (`TauCeti.FiniteMeasuredSets.map_preimage_congr_ae`). If `f` is also a measurable embedding,
  the induced map of quotients is an isometric equivalence
  (`TauCeti.FiniteMeasuredSets.preimageIsometryEquiv`).
* Restriction of the measure to a set `A` is a contraction
  (`TauCeti.FiniteMeasuredSets.restrict`, `TauCeti.FiniteMeasuredSets.lipschitzWith_restrict`),
  and so is the induced map of the quotients
  (`TauCeti.FiniteMeasuredSets.lipschitzWith_map_restrict`). For measurable `A`, intersection with
  `A` embeds the quotient for `μ.restrict A` isometrically into the quotient for `μ`
  (`TauCeti.FiniteMeasuredSets.ofRestrict`, `TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`).
* Completing the measure does not change the quotient: the inclusion of measurable sets into
  null-measurable sets induces an isometric equivalence
  `TauCeti.FiniteMeasuredSets.completionIsometryEquiv μ` with the quotient for `μ.completion`.

## Main declarations

* `TauCeti.FiniteMeasuredSets μ`: the measurable sets of finite `μ`-measure, with the
  pseudo-distance `μ.real (s ∆ t)`.
* `TauCeti.FiniteMeasuredSets.mk_eq_mk_iff_ae_eq`: two sets have the same class in the separation
  quotient exactly when they agree almost everywhere.
* `TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff`: the quotient is separable
  exactly when `μ` is separable.
* `TauCeti.FiniteMeasuredSets.completionIsometryEquiv`: the isometric equivalence with the quotient
  for the completed measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.27 and Proposition 1.2.29.
* P. R. Halmos, *Measure Theory*, Springer, 1974, Chapter VIII (measure rings).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-- The measurable sets of finite `μ`-measure. It carries the pseudo-distance `μ.real (s ∆ t)`
(`TauCeti.FiniteMeasuredSets.dist_def`), the restriction of the extended distance of
`MeasureTheory.MeasuredSets μ`. -/
@[expose] def FiniteMeasuredSets (μ : Measure α) : Type _ := {s : MeasuredSets μ // μ s ≠ ∞}

namespace FiniteMeasuredSets

instance : SetLike (FiniteMeasuredSets μ) α where
  coe s := (s.val : Set α)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

@[ext]
theorem ext {s t : FiniteMeasuredSets μ} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

theorem measurableSet (s : FiniteMeasuredSets μ) : MeasurableSet (s : Set α) :=
  s.val.property

theorem measure_ne_top (s : FiniteMeasuredSets μ) : μ s ≠ ∞ :=
  s.property

/-- A measurable set of finite measure, as an element of `FiniteMeasuredSets μ`. -/
def ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : FiniteMeasuredSets μ :=
  ⟨⟨s, hs⟩, hμs⟩

@[simp]
theorem mem_ofMeasurableSet {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {x : α} :
    x ∈ ofMeasurableSet s hs hμs ↔ x ∈ s :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_ofMeasurableSet (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    (ofMeasurableSet s hs hμs : Set α) = s :=
  (rfl)

/-- The pseudo-distance `μ.real (s ∆ t)`. Its extended distance is that of the subtype of
`MeasureTheory.MeasuredSets μ`, which is finite on sets of finite measure. -/
noncomputable instance : PseudoMetricSpace (FiniteMeasuredSets μ) :=
  letI : PseudoEMetricSpace (FiniteMeasuredSets μ) :=
    inferInstanceAs (PseudoEMetricSpace {s : MeasuredSets μ // μ s ≠ ∞})
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist (fun s t ↦ μ.real ((s : Set α) ∆ t))
    (fun _ _ ↦ measureReal_nonneg) fun s t ↦
      (ofReal_measureReal (measure_symmDiff_ne_top s.measure_ne_top t.measure_ne_top)).symm

theorem edist_def (s t : FiniteMeasuredSets μ) : edist s t = μ ((s : Set α) ∆ t) :=
  (rfl)

theorem dist_def (s t : FiniteMeasuredSets μ) : dist s t = μ.real ((s : Set α) ∆ t) :=
  (rfl)

/-- Two measurable sets of finite measure are inseparable exactly when they agree almost
everywhere. -/
@[simp]
theorem inseparable_iff {s t : FiniteMeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, edist_def, measure_symmDiff_eq_zero_iff]

/-- A measure `μ` is separable exactly when its measurable sets of finite measure, with the
pseudo-distance `μ (s ∆ t)`, form a separable space. -/
theorem separableSpace_iff : SeparableSpace (FiniteMeasuredSets μ) ↔ IsSeparable μ :=
  -- The topology is that of the subtype of `MeasuredSets μ`, by construction of the instance.
  isSeparable_iff_separableSpace_measuredSets_measure_ne_top.symm

/-! ### The separation quotient -/

open SeparationQuotient

/-- Two measurable sets of finite measure have the same class modulo null sets exactly when they
agree almost everywhere. -/
theorem mk_eq_mk_iff_ae_eq {s t : FiniteMeasuredSets μ} :
    (mk s : SeparationQuotient (FiniteMeasuredSets μ)) = mk t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [mk_eq_mk, inseparable_iff]

/-- The extended distance between two classes of finite-measure sets is the measure `μ (s ∆ t)`
of the symmetric difference of any of their representatives. -/
theorem edist_mk_mk (s t : FiniteMeasuredSets μ) :
    edist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) (mk t) = μ ((s : Set α) ∆ t) :=
  edist_mk s t

/-- The distance between two classes of finite-measure sets is the real measure `μ.real (s ∆ t)`
of the symmetric difference of any of their representatives. -/
theorem dist_mk_mk (s t : FiniteMeasuredSets μ) :
    dist (mk s : SeparationQuotient (FiniteMeasuredSets μ)) (mk t) = μ.real ((s : Set α) ∆ t) :=
  dist_mk s t

/-- A measure is separable exactly when the metric space of its finite-measure sets modulo null
sets is separable. -/
theorem separableSpace_separationQuotient_iff :
    SeparableSpace (SeparationQuotient (FiniteMeasuredSets μ)) ↔ IsSeparable μ := by
  rw [← separableSpace_iff]
  exact ⟨fun _ ↦ isOpenMap_mk.separableSpace_of_isInducing isInducing_mk,
    fun _ ↦ isQuotientMap_mk.separableSpace⟩

/-! ### Measure-preserving maps -/

/-- The preimage of a measurable set of finite measure under a measure-preserving map. -/
def preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    FiniteMeasuredSets μ :=
  .ofMeasurableSet (f ⁻¹' t) (hf.measurable t.measurableSet)
    ((hf.measure_preimage t.measurableSet.nullMeasurableSet).trans_ne t.measure_ne_top)

@[simp, norm_cast]
theorem coe_preimage {f : α → β} (t : FiniteMeasuredSets ν) (hf : MeasurePreserving f μ ν) :
    (t.preimage hf : Set α) = f ⁻¹' t :=
  (rfl)

/-- Pulling back finite-measure sets along a measure-preserving map preserves the extended
distance `μ (s ∆ t)`. -/
theorem isometry_preimage {f : α → β} (hf : MeasurePreserving f μ ν) :
    Isometry fun t : FiniteMeasuredSets ν ↦ t.preimage hf := fun s t ↦ by
  simp only [edist_def, coe_preimage, ← preimage_symmDiff]
  exact hf.measure_preimage (s.measurableSet.symmDiff t.measurableSet).nullMeasurableSet

/-- A measure-preserving map induces an isometry of the metric spaces of finite-measure sets
modulo null sets. -/
theorem isometry_map_preimage {f : α → β} (hf : MeasurePreserving f μ ν) :
    Isometry (SeparationQuotient.map fun t : FiniteMeasuredSets ν ↦ t.preimage hf) :=
  (isometry_preimage hf).separationQuotient_map

@[simp]
theorem map_preimage_mk {f : α → β} (hf : MeasurePreserving f μ ν) (t : FiniteMeasuredSets ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) (mk t) =
      mk (t.preimage hf) :=
  map_mk (isometry_preimage hf).uniformContinuous t

/-- Pulling back along the identity fixes every finite-measure set. -/
@[simp]
theorem preimage_id (t : FiniteMeasuredSets μ) : t.preimage (.id μ) = t :=
  (rfl)

/-- Pulling back finite-measure sets reverses composition of measure-preserving maps. -/
theorem preimage_comp {f : α → β} {g : β → γ} (t : FiniteMeasuredSets ρ)
    (hg : MeasurePreserving g ν ρ) (hf : MeasurePreserving f μ ν) :
    t.preimage (hg.comp hf) = (t.preimage hg).preimage hf :=
  (rfl)

/-- Pulling back along the identity fixes every class of finite-measure sets modulo null sets. -/
theorem map_preimage_id :
    SeparationQuotient.map (fun t : FiniteMeasuredSets μ ↦ t.preimage (.id μ)) = id :=
  map_id

/-- Pulling back classes of finite-measure sets modulo null sets reverses composition of
measure-preserving maps. -/
theorem map_preimage_comp {f : α → β} {g : β → γ} (hg : MeasurePreserving g ν ρ)
    (hf : MeasurePreserving f μ ν) :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ρ ↦ t.preimage (hg.comp hf)) =
      SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) ∘
        SeparationQuotient.map (fun t : FiniteMeasuredSets ρ ↦ t.preimage hg) :=
  (map_comp (isometry_preimage hg).uniformContinuous
    (isometry_preimage hf).uniformContinuous).symm

/-- Measure-preserving maps that agree almost everywhere induce the same map of finite-measure
sets modulo null sets. -/
theorem map_preimage_congr_ae {f f' : α → β} (hf : MeasurePreserving f μ ν)
    (hf' : MeasurePreserving f' μ ν) (h : f =ᵐ[μ] f') :
    SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf) =
      SeparationQuotient.map (fun t : FiniteMeasuredSets ν ↦ t.preimage hf') :=
  funext <| surjective_mk.forall.2 fun t ↦ by
    rw [map_preimage_mk, map_preimage_mk, mk_eq_mk_iff_ae_eq, coe_preimage, coe_preimage]
    exact h.preimage _

/-- If a measure-preserving map is a measurable embedding, every finite-measure set is the
preimage of a finite-measure set. -/
theorem preimage_surjective {f : α → β} (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) :
    Function.Surjective fun t : FiniteMeasuredSets ν ↦ t.preimage hf := fun s ↦ by
  have hpre : f ⁻¹' (f '' s) = s := he.injective.preimage_image _
  have hm : MeasurableSet (f '' s) := he.measurableSet_image.2 s.measurableSet
  refine ⟨.ofMeasurableSet (f '' s) hm ?_, SetLike.coe_injective hpre⟩
  rw [← hf.measure_preimage hm.nullMeasurableSet, hpre]
  exact s.measure_ne_top

/-- If a measure-preserving map is a measurable embedding, every class of finite-measure sets
modulo null sets is the image of a class under pullback. -/
theorem map_preimage_surjective {f : α → β} (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) :
    Function.Surjective (SeparationQuotient.map fun t : FiniteMeasuredSets ν ↦ t.preimage hf) :=
  surjective_mk.forall.2 fun s ↦ by
    obtain ⟨t, rfl⟩ := preimage_surjective hf he s
    exact ⟨mk t, map_preimage_mk hf t⟩

/-- A measure-preserving measurable embedding induces, by pullback, an isometric equivalence of
the metric spaces of finite-measure sets modulo null sets. -/
noncomputable def preimageIsometryEquiv {f : α → β} (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) :
    SeparationQuotient (FiniteMeasuredSets ν) ≃ᵢ SeparationQuotient (FiniteMeasuredSets μ) where
  toEquiv := .ofBijective _ ⟨(isometry_map_preimage hf).injective, map_preimage_surjective hf he⟩
  isometry_toFun := isometry_map_preimage hf

@[simp]
theorem preimageIsometryEquiv_mk {f : α → β} (hf : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) (t : FiniteMeasuredSets ν) :
    preimageIsometryEquiv hf he (mk t) = mk (t.preimage hf) :=
  map_preimage_mk hf t

/-! ### Restriction of the measure -/

/-- A measurable set of finite `μ`-measure, as a set of finite measure for the restriction of `μ`
to `A`. -/
noncomputable def restrict (s : FiniteMeasuredSets μ) (A : Set α) :
    FiniteMeasuredSets (μ.restrict A) :=
  .ofMeasurableSet s s.measurableSet
    (ne_top_of_le_ne_top s.measure_ne_top (μ.restrict_apply_le A s))

@[simp]
theorem coe_restrict (s : FiniteMeasuredSets μ) (A : Set α) : (s.restrict A : Set α) = s :=
  (rfl)

/-- Restricting the measure decreases the extended distance `μ (s ∆ t)`. -/
theorem lipschitzWith_restrict (A : Set α) :
    LipschitzWith 1 fun s : FiniteMeasuredSets μ ↦ s.restrict A :=
  .of_edist_le fun s t ↦ by
    simpa only [edist_def, coe_restrict] using μ.restrict_apply_le A _

/-- Restricting the measure induces a contraction of the metric spaces of finite-measure sets
modulo null sets. -/
theorem lipschitzWith_map_restrict (A : Set α) :
    LipschitzWith 1 (SeparationQuotient.map fun s : FiniteMeasuredSets μ ↦ s.restrict A) :=
  (lipschitzWith_restrict A).separationQuotient_map

@[simp]
theorem map_restrict_mk (A : Set α) (s : FiniteMeasuredSets μ) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets μ ↦ s.restrict A) (mk s) =
      mk (s.restrict A) :=
  map_mk (lipschitzWith_restrict A).uniformContinuous s

/-- The trace on a measurable set `A` of a measurable set of finite `μ.restrict A`-measure, as a
set of finite `μ`-measure. -/
noncomputable def ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A))
    (hA : MeasurableSet A) : FiniteMeasuredSets μ :=
  .ofMeasurableSet ((s : Set α) ∩ A) (s.measurableSet.inter hA)
    ((Measure.restrict_apply s.measurableSet).symm.trans_ne s.measure_ne_top)

@[simp, norm_cast]
theorem coe_ofRestrict {A : Set α} (s : FiniteMeasuredSets (μ.restrict A)) (hA : MeasurableSet A) :
    (s.ofRestrict hA : Set α) = (s : Set α) ∩ A :=
  (rfl)

/-- Intersection with a measurable set `A` preserves the pseudo-distance between finite-measure
sets of `μ.restrict A`, taken to finite-measure sets of `μ`. It need not be injective before
passing to the separation quotient (`TauCeti.FiniteMeasuredSets.isometry_map_ofRestrict`). -/
theorem isometry_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA := fun s t ↦ by
  rw [edist_def, edist_def, coe_ofRestrict, coe_ofRestrict, ← inter_symmDiff_distrib_right,
    Measure.restrict_apply (s.measurableSet.symmDiff t.measurableSet)]

/-- Intersection with a measurable set `A` induces an isometric embedding of the finite-measure
sets of `μ.restrict A` modulo null sets into those of `μ`. -/
theorem isometry_map_ofRestrict {A : Set α} (hA : MeasurableSet A) :
    Isometry
      (SeparationQuotient.map fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) :=
  (isometry_ofRestrict hA).separationQuotient_map

@[simp]
theorem map_ofRestrict_mk {A : Set α} (hA : MeasurableSet A)
    (s : FiniteMeasuredSets (μ.restrict A)) :
    SeparationQuotient.map (fun s : FiniteMeasuredSets (μ.restrict A) ↦ s.ofRestrict hA) (mk s) =
      mk (s.ofRestrict hA) :=
  map_mk (isometry_ofRestrict hA).uniformContinuous s

/-! ### Completion of the measure -/

/-- A measurable set of finite `μ`-measure, as a set of finite measure for the completion of
`μ`. -/
def toCompletion (s : FiniteMeasuredSets μ) : FiniteMeasuredSets μ.completion :=
  .ofMeasurableSet (s : Set α) s.measurableSet.nullMeasurableSet
    ((Measure.completion_apply μ s).trans_ne s.measure_ne_top)

@[simp]
theorem coe_toCompletion (s : FiniteMeasuredSets μ) :
    (s.toCompletion : Set (NullMeasurableSpace α μ)) = (s : Set α) :=
  (rfl)

theorem isometry_toCompletion : Isometry (toCompletion (μ := μ)) := fun s t ↦ by
  rw [edist_def, edist_def, coe_toCompletion, coe_toCompletion]
  exact Measure.completion_apply μ _

/-- The inclusion of measurable sets into null-measurable sets induces an isometry of the metric
spaces of finite-measure sets modulo null sets. -/
theorem isometry_map_toCompletion :
    Isometry (SeparationQuotient.map (toCompletion (μ := μ))) :=
  isometry_toCompletion.separationQuotient_map

/-- Every null-measurable set of finite measure agrees almost everywhere with a measurable one. -/
theorem surjective_map_toCompletion :
    Function.Surjective (SeparationQuotient.map (toCompletion (μ := μ))) :=
  surjective_mk.forall.2 fun t ↦ by
    let t' : Set α := (t : Set (NullMeasurableSpace α μ))
    -- `NullMeasurableSet t' μ` is defined as measurability in `NullMeasurableSpace α μ`.
    have ht : NullMeasurableSet t' μ := t.measurableSet
    let s : FiniteMeasuredSets μ :=
      .ofMeasurableSet (toMeasurable μ t') (measurableSet_toMeasurable μ t')
        ((measure_toMeasurable t').trans_ne t.measure_ne_top)
    refine ⟨mk s, ?_⟩
    rw [map_mk isometry_toCompletion.uniformContinuous, mk_eq_mk_iff_ae_eq, coe_toCompletion,
      Measure.ae_completion, coe_ofMeasurableSet]
    exact ht.toMeasurable_ae_eq

/-- Completing the measure does not change the metric space of finite-measure sets modulo null
sets: the inclusion of measurable sets into null-measurable sets induces an isometric
equivalence. -/
noncomputable def completionIsometryEquiv (μ : Measure α) :
    SeparationQuotient (FiniteMeasuredSets μ) ≃ᵢ
      SeparationQuotient (FiniteMeasuredSets μ.completion) where
  toEquiv := .ofBijective _ ⟨isometry_map_toCompletion.injective, surjective_map_toCompletion⟩
  isometry_toFun := isometry_map_toCompletion

@[simp]
theorem completionIsometryEquiv_mk (s : FiniteMeasuredSets μ) :
    completionIsometryEquiv μ (mk s) = mk s.toCompletion :=
  map_mk isometry_toCompletion.uniformContinuous s

end FiniteMeasuredSets

end TauCeti
