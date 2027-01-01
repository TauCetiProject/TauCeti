/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The type of locally finite measures

A locally finite measure on a topological space `S` is a measure that is finite on every compact
set. Random measures and point processes on a locally compact Polish space take values in the
type `TauCeti.LocallyFiniteMeasure S` of such measures, as in Kallenberg and Last–Penrose; this
file sets up the type, its coercion to `Measure S`, its additive structure (superposition) and
its measurable structure (inherited from measure evaluation), and does the same for the marked
measures below.

A marked locally finite measure on `S × E` is a measure whose projection to `S` is finite on
compact sets, so the marks in `E` need no topology. On an `R1Space` with measurable open sets
this says exactly that every cylinder `K ×ˢ univ` over a compact `K` has finite mass
(`MeasureTheory.Measure.isFiniteMeasureOnCompacts_fst_iff`), and such a measure is bundled by
`TauCeti.MarkedLocallyFiniteMeasure.mk'`. On a linear order with least element `⊥` it suffices that
the cylinders over `{⊥}` and over the intervals `(⊥, t]` have finite mass
(`MeasureTheory.Measure.measure_prod_univ_lt_top_of_forall_Ioc`). The ground measure of a marked
locally finite measure, its projection to `S`, is a locally finite measure
(`TauCeti.MarkedLocallyFiniteMeasure.ground`). On a σ-compact `S`, a marked locally finite measure
is σ-finite.

## Main definitions

* `TauCeti.LocallyFiniteMeasure S`: measures on `S` finite on compact sets.
* `TauCeti.MarkedLocallyFiniteMeasure S E`: measures on `S × E` with locally finite projection
  to `S`.
* `TauCeti.MarkedLocallyFiniteMeasure.ground`: the projection of a marked measure to `S`.

## References

* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, §1.1.
* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapters 2 and 6.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The type of measures on `S` that are finite on every compact set. -/
@[expose] def LocallyFiniteMeasure (S : Type*) [TopologicalSpace S] [MeasurableSpace S] :
    Type _ :=
  {μ : Measure S // IsFiniteMeasureOnCompacts μ}

/-- The type of measures on `S × E` whose projection to `S` is finite on every compact set: the
marked locally finite measures, with marks in `E`. -/
@[expose] def MarkedLocallyFiniteMeasure (S E : Type*) [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSpace E] : Type _ :=
  {μ : Measure (S × E) // IsFiniteMeasureOnCompacts μ.fst}

variable {S E : Type*} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace E]

namespace LocallyFiniteMeasure

/-- The underlying measure of a locally finite measure. -/
@[coe] def toMeasure : LocallyFiniteMeasure S → Measure S := Subtype.val

instance : CoeOut (LocallyFiniteMeasure S) (Measure S) := ⟨toMeasure⟩

instance (μ : LocallyFiniteMeasure S) : IsFiniteMeasureOnCompacts (μ : Measure S) := μ.property

/-- A measure finite on compact sets, as a locally finite measure. -/
def mk (μ : Measure S) [IsFiniteMeasureOnCompacts μ] : LocallyFiniteMeasure S := ⟨μ, ‹_›⟩

@[simp, norm_cast]
theorem toMeasure_mk (μ : Measure S) [IsFiniteMeasureOnCompacts μ] :
    (mk μ : Measure S) = μ := (rfl)

@[simp]
theorem mk_toMeasure (μ : LocallyFiniteMeasure S) : mk (μ : Measure S) = μ := (rfl)

theorem toMeasure_injective : Function.Injective (toMeasure : LocallyFiniteMeasure S → Measure S) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem toMeasure_inj {μ ν : LocallyFiniteMeasure S} : (μ : Measure S) = ν ↔ μ = ν :=
  toMeasure_injective.eq_iff

@[ext]
theorem ext {μ ν : LocallyFiniteMeasure S} (h : (μ : Measure S) = ν) : μ = ν :=
  toMeasure_injective h

instance : Zero (LocallyFiniteMeasure S) := ⟨mk 0⟩

instance : Add (LocallyFiniteMeasure S) := ⟨fun μ ν ↦ mk ((μ : Measure S) + ν)⟩

instance : SMul ℕ (LocallyFiniteMeasure S) := ⟨fun n μ ↦ mk (n • (μ : Measure S))⟩

@[simp, norm_cast]
theorem toMeasure_zero : ((0 : LocallyFiniteMeasure S) : Measure S) = 0 := (rfl)

@[simp, norm_cast]
theorem toMeasure_add (μ ν : LocallyFiniteMeasure S) :
    ((μ + ν : LocallyFiniteMeasure S) : Measure S) = μ + ν := (rfl)

@[simp, norm_cast]
theorem toMeasure_nsmul (n : ℕ) (μ : LocallyFiniteMeasure S) :
    ((n • μ : LocallyFiniteMeasure S) : Measure S) = n • (μ : Measure S) := (rfl)

/-- Locally finite measures form an additive commutative monoid under superposition. -/
instance : AddCommMonoid (LocallyFiniteMeasure S) :=
  toMeasure_injective.addCommMonoid _ toMeasure_zero toMeasure_add fun _ _ ↦ toMeasure_nsmul _ _

/-- Locally finite measures inherit their measurable structure from measure evaluation. -/
instance : MeasurableSpace (LocallyFiniteMeasure S) :=
  MeasurableSpace.comap toMeasure inferInstance

/-- Measurability of a family of measures finite on compact sets is tested on its measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → LocallyFiniteMeasure S} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure S) :=
  measurable_comap_iff

/-- Forgetting finiteness on compact sets is measurable. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable (fun μ : LocallyFiniteMeasure S ↦ (μ : Measure S)) :=
  comap_measurable toMeasure

end LocallyFiniteMeasure

namespace MarkedLocallyFiniteMeasure

/-- The underlying measure on `S × E` of a marked locally finite measure. -/
@[coe] def toMeasure : MarkedLocallyFiniteMeasure S E → Measure (S × E) := Subtype.val

instance : CoeOut (MarkedLocallyFiniteMeasure S E) (Measure (S × E)) := ⟨toMeasure⟩

instance (μ : MarkedLocallyFiniteMeasure S E) :
    IsFiniteMeasureOnCompacts (μ : Measure (S × E)).fst :=
  μ.property

/-- A measure on `S × E` whose projection to `S` is finite on compact sets, as a marked locally
finite measure. -/
def mk (μ : Measure (S × E)) [IsFiniteMeasureOnCompacts μ.fst] :
    MarkedLocallyFiniteMeasure S E :=
  ⟨μ, ‹_›⟩

@[simp, norm_cast]
theorem toMeasure_mk (μ : Measure (S × E)) [IsFiniteMeasureOnCompacts μ.fst] :
    (mk μ : Measure (S × E)) = μ := (rfl)

@[simp]
theorem mk_toMeasure (μ : MarkedLocallyFiniteMeasure S E) : mk (μ : Measure (S × E)) = μ := (rfl)

theorem toMeasure_injective :
    Function.Injective (toMeasure : MarkedLocallyFiniteMeasure S E → Measure (S × E)) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem toMeasure_inj {μ ν : MarkedLocallyFiniteMeasure S E} :
    (μ : Measure (S × E)) = ν ↔ μ = ν :=
  toMeasure_injective.eq_iff

@[ext]
theorem ext {μ ν : MarkedLocallyFiniteMeasure S E} (h : (μ : Measure (S × E)) = ν) : μ = ν :=
  toMeasure_injective h

instance : Zero (MarkedLocallyFiniteMeasure S E) := ⟨⟨0, by rw [Measure.fst_zero]; infer_instance⟩⟩

instance : Add (MarkedLocallyFiniteMeasure S E) :=
  ⟨fun μ ν ↦ ⟨(μ : Measure (S × E)) + ν, by rw [Measure.fst_add]; infer_instance⟩⟩

instance : SMul ℕ (MarkedLocallyFiniteMeasure S E) :=
  ⟨fun n μ ↦ ⟨n • (μ : Measure (S × E)), by rw [Measure.fst_smul]; infer_instance⟩⟩

@[simp, norm_cast]
theorem toMeasure_zero : ((0 : MarkedLocallyFiniteMeasure S E) : Measure (S × E)) = 0 := (rfl)

@[simp, norm_cast]
theorem toMeasure_add (μ ν : MarkedLocallyFiniteMeasure S E) :
    ((μ + ν : MarkedLocallyFiniteMeasure S E) : Measure (S × E)) = μ + ν := (rfl)

@[simp, norm_cast]
theorem toMeasure_nsmul (n : ℕ) (μ : MarkedLocallyFiniteMeasure S E) :
    ((n • μ : MarkedLocallyFiniteMeasure S E) : Measure (S × E)) = n • (μ : Measure (S × E)) :=
  (rfl)

/-- Marked locally finite measures form an additive commutative monoid under superposition. -/
instance : AddCommMonoid (MarkedLocallyFiniteMeasure S E) :=
  toMeasure_injective.addCommMonoid _ toMeasure_zero toMeasure_add fun _ _ ↦ toMeasure_nsmul _ _

/-- On a linear order with least element `⊥`, a measure on `S × E` that is finite on the cylinders
over `{⊥}` and over the intervals `(⊥, t]` is finite on the cylinder over every compact set. -/
theorem _root_.MeasureTheory.Measure.measure_prod_univ_lt_top_of_forall_Ioc [LinearOrder S]
    [OrderBot S] [ClosedIciTopology S] {μ : Measure (S × E)} (h0 : μ ({⊥} ×ˢ univ) < ∞)
    (h : ∀ t : S, μ (Ioc ⊥ t ×ˢ univ) < ∞) {K : Set S} (hK : IsCompact K) :
    μ (K ×ˢ univ) < ∞ := by
  obtain ⟨t, ht⟩ := hK.bddAbove
  have hsub : (K ×ˢ univ : Set (S × E)) ⊆ ({⊥} ×ˢ univ) ∪ (Ioc ⊥ t ×ˢ univ) := fun p hp ↦ by
    rcases eq_or_ne p.1 ⊥ with hp0 | hp0
    · exact .inl ⟨hp0, trivial⟩
    · exact .inr ⟨⟨bot_lt_iff_ne_bot.2 hp0, ht hp.1⟩, trivial⟩
  exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨h0, h t⟩))

/-- A measure on `S × E` that is finite on every cylinder `K ×ˢ univ` over a compact set `K`, as
a marked locally finite measure, on an `R1Space` with measurable open sets. -/
def mk' [R1Space S] [OpensMeasurableSpace S] (μ : Measure (S × E))
    (hμ : ∀ K : Set S, IsCompact K → μ (K ×ˢ univ) < ∞) : MarkedLocallyFiniteMeasure S E :=
  ⟨μ, Measure.isFiniteMeasureOnCompacts_fst_iff.2 hμ⟩

@[simp, norm_cast]
theorem toMeasure_mk' [R1Space S] [OpensMeasurableSpace S] (μ : Measure (S × E))
    (hμ : ∀ K : Set S, IsCompact K → μ (K ×ˢ univ) < ∞) :
    (mk' μ hμ : Measure (S × E)) = μ := (rfl)

/-- A marked locally finite measure gives finite mass to the cylinder over a compact set. -/
theorem measure_prod_univ_lt_top (μ : MarkedLocallyFiniteMeasure S E) {K : Set S}
    (hK : IsCompact K) : (μ : Measure (S × E)) (K ×ˢ univ) < ∞ :=
  Measure.measure_prod_univ_lt_top_of_isFiniteMeasureOnCompacts_fst hK

/-- The ground measure of a marked locally finite measure: its projection to `S`, which forgets
the marks. -/
def ground (μ : MarkedLocallyFiniteMeasure S E) : LocallyFiniteMeasure S :=
  LocallyFiniteMeasure.mk (μ : Measure (S × E)).fst

@[simp]
theorem toMeasure_ground (μ : MarkedLocallyFiniteMeasure S E) :
    (μ.ground : Measure S) = (μ : Measure (S × E)).fst := (rfl)

/-- The ground measure of a measurable set is the mass of the cylinder over it. -/
theorem ground_apply (μ : MarkedLocallyFiniteMeasure S E) {A : Set S} (hA : MeasurableSet A) :
    (μ.ground : Measure S) A = (μ : Measure (S × E)) (A ×ˢ univ) := by
  rw [toMeasure_ground, Measure.fst_apply hA, prod_univ]

@[simp]
theorem ground_zero : (0 : MarkedLocallyFiniteMeasure S E).ground = 0 :=
  LocallyFiniteMeasure.ext (by simp)

@[simp]
theorem ground_add (μ ν : MarkedLocallyFiniteMeasure S E) :
    (μ + ν).ground = μ.ground + ν.ground :=
  LocallyFiniteMeasure.ext (by simp)

@[simp]
theorem ground_nsmul (n : ℕ) (μ : MarkedLocallyFiniteMeasure S E) :
    (n • μ).ground = n • μ.ground :=
  LocallyFiniteMeasure.ext (by simp)

/-- A marked locally finite measure is σ-finite when its ground space is σ-compact. -/
instance [SigmaCompactSpace S] (μ : MarkedLocallyFiniteMeasure S E) :
    SigmaFinite (μ : Measure (S × E)) := by
  -- The ground measure `Measure.fst` is by definition the image under `Prod.fst`, and it is
  -- locally finite on the σ-compact space `S`.
  have h : SigmaFinite (μ : Measure (S × E)).fst := inferInstance
  rw [Measure.fst] at h
  exact SigmaFinite.of_map _ measurable_fst.aemeasurable h

/-! ### Measurable structure -/

/-- Marked locally finite measures inherit their measurable structure from measure
evaluation. -/
instance : MeasurableSpace (MarkedLocallyFiniteMeasure S E) :=
  MeasurableSpace.comap toMeasure inferInstance

/-- Measurability of a family of marked locally finite measures is tested on its underlying
measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → MarkedLocallyFiniteMeasure S E} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure (S × E)) :=
  measurable_comap_iff

/-- Forgetting local finiteness of a marked measure is measurable. -/
@[fun_prop]
theorem measurable_toMeasure :
    Measurable (fun μ : MarkedLocallyFiniteMeasure S E ↦ (μ : Measure (S × E))) :=
  comap_measurable toMeasure

/-- Forgetting the marks is measurable. -/
@[fun_prop]
theorem measurable_ground : Measurable (ground (S := S) (E := E)) :=
  LocallyFiniteMeasure.measurable_iff.2 <| by
    simpa only [toMeasure_ground, Measure.fst, Function.comp_def] using
      (Measure.measurable_map _ measurable_fst).comp (measurable_toMeasure (S := S) (E := E))

end MarkedLocallyFiniteMeasure

end TauCeti
