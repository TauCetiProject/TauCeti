/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Measure.MeasuredSets.Completion
import TauCeti.MeasureTheory.Function.Lp.Separable
import TauCeti.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The measure algebra of a measure

The *measure algebra* of a measure `μ` on `α` is the Boolean algebra of measurable sets modulo
`μ`-null sets: two measurable sets are identified when their symmetric difference is null. It
carries the Fréchet–Nikodym extended metric `edist [s] [t] = μ (s ∆ t)`, a genuine metric when `μ`
is finite, and the measure descends to it.

We realize it as the separation quotient of Mathlib's pseudo-extended-metric space
`MeasureTheory.MeasuredSets μ`, so that its metric and topology are those of the quotient. This
realization is not exposed: functions on the measure algebra are defined through the descent
principles `TauCeti.MeasureAlgebra.lift` and `TauCeti.MeasureAlgebra.lift₂`, which turn a function
of measurable sets respecting almost-everywhere equality into a function of classes. The Boolean
operations of sets descend in this way. Union, intersection, complement and difference are
Lipschitz for the metric, and the measure of a class is additive on disjoint classes.

For a finite measure the measure algebra is separable exactly when `μ` is separable in the sense
of `MeasureTheory.IsSeparable`, and hence exactly when `Lᵖ(μ; E)` is separable, for any
`1 ≤ p < ∞` and any nonzero separable normed space `E` (in particular for scalar `L²`). The
exponent `p = ∞` is excluded: Lebesgue measure on `[0, 1]` has a separable measure algebra but a
nonseparable `L∞`.

## Main declarations

* `TauCeti.MeasureAlgebra μ`: the measure algebra of `μ`, with `TauCeti.MeasureAlgebra.mk s hs`
  the class of a measurable set `s`; `TauCeti.MeasureAlgebra.mk_eq_mk` characterizes equality of
  classes by almost-everywhere equality of sets, and `TauCeti.MeasureAlgebra.ind` (with
  `TauCeti.MeasureAlgebra.ind₂` and `TauCeti.MeasureAlgebra.ind₃`) says every element is a class.
* `TauCeti.MeasureAlgebra.lift` and `TauCeti.MeasureAlgebra.lift₂`: the universal property of the
  quotient, with `TauCeti.MeasureAlgebra.lift_mk` and `TauCeti.MeasureAlgebra.lift_unique`.
* `TauCeti.MeasureAlgebra.instBooleanAlgebra`: the Boolean algebra structure, with
  `TauCeti.MeasureAlgebra.mk_sup`, `mk_inf`, `mk_compl`, `mk_sdiff`, `mk_himp` and
  `TauCeti.MeasureAlgebra.mk_le_mk`.
* `TauCeti.MeasureAlgebra.measure`: the measure of a class, with
  `TauCeti.MeasureAlgebra.measure_sup_add_measure_inf` and
  `TauCeti.MeasureAlgebra.measure_eq_zero_iff`.
* `TauCeti.MeasureAlgebra.edist_eq_measure_symmDiff`: `edist a b = (a ∆ b).measure`; the lattice
  operations are continuous (`TauCeti.MeasureAlgebra.instTopologicalLattice`) and complement is an
  isometry (`TauCeti.MeasureAlgebra.isometry_compl`).
* `TauCeti.MeasureAlgebra.isSeparable_iff_separableSpace` and
  `TauCeti.MeasureAlgebra.separableSpace_iff_separableSpace_Lp`: separability of the measure
  algebra of a finite measure.
* `TauCeti.MeasureAlgebra.completionIsometryEquiv`: completing `μ` does not change its measure
  algebra.

## References

* P. R. Halmos, *Measure Theory*, Van Nostrand, 1950, §40 (the metric space of a measure ring).
* D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin, 2002, §§321 and 323 (measure
  algebras and their topology).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Function Filter
open scoped ENNReal symmDiff

namespace MeasureTheory.MeasuredSets

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Two measurable sets are inseparable in `MeasuredSets μ` exactly when they agree almost
everywhere. -/
theorem inseparable_iff_ae_eq {s t : MeasuredSets μ} :
    Inseparable s t ↔ (s : Set α) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, edist_def, measure_symmDiff_eq_zero_iff]

end MeasureTheory.MeasuredSets

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable (μ) in
/-- The measure algebra of `μ`: measurable sets modulo `μ`-null sets, realized as the separation
quotient of the pseudo-extended-metric space `MeasureTheory.MeasuredSets μ`, whose distance is
`edist s t = μ (s ∆ t)`. -/
def MeasureAlgebra : Type _ := SeparationQuotient (MeasuredSets μ)

namespace MeasureAlgebra

/-- The extended metric of the measure algebra, `edist [s] [t] = μ (s ∆ t)`
(`TauCeti.MeasureAlgebra.edist_mk_mk`). -/
instance : EMetricSpace (MeasureAlgebra μ) :=
  inferInstanceAs (EMetricSpace (SeparationQuotient (MeasuredSets μ)))

/-- The class of a measurable set in the measure algebra. -/
def mk (s : Set α) (hs : MeasurableSet s) : MeasureAlgebra μ :=
  SeparationQuotient.mk (Subtype.mk s hs : MeasuredSets μ)

variable {s t : Set α} {hs : MeasurableSet s} {ht : MeasurableSet t}

/-- Induction principle for the measure algebra: every element is the class of a measurable
set. -/
@[elab_as_elim]
theorem ind {p : MeasureAlgebra μ → Prop} (h : ∀ s hs, p (mk s hs)) (a : MeasureAlgebra μ) :
    p a :=
  SeparationQuotient.surjective_mk.forall.2 (fun s : MeasuredSets μ ↦ h s.val s.property) a

/-- Induction principle for two elements of the measure algebra. -/
@[elab_as_elim]
theorem ind₂ {p : MeasureAlgebra μ → MeasureAlgebra μ → Prop}
    (h : ∀ s hs t ht, p (mk s hs) (mk t ht)) (a b : MeasureAlgebra μ) : p a b :=
  ind (p := fun a ↦ p a b) (fun s hs ↦ ind (h s hs) b) a

/-- Induction principle for three elements of the measure algebra. -/
@[elab_as_elim]
theorem ind₃ {p : MeasureAlgebra μ → MeasureAlgebra μ → MeasureAlgebra μ → Prop}
    (h : ∀ s hs t ht u hu, p (mk s hs) (mk t ht) (mk u hu)) (a b c : MeasureAlgebra μ) :
    p a b c :=
  ind₂ (p := fun a b ↦ p a b c) (fun s hs t ht ↦ ind (h s hs t ht) c) a b

theorem exists_mk_eq (a : MeasureAlgebra μ) : ∃ s hs, mk s hs = a :=
  ind (fun s hs ↦ ⟨s, hs, rfl⟩) a

/-- Two measurable sets have the same class exactly when they agree almost everywhere. -/
@[simp]
theorem mk_eq_mk : (mk s hs : MeasureAlgebra μ) = mk t ht ↔ s =ᵐ[μ] t :=
  SeparationQuotient.mk_eq_mk.trans MeasuredSets.inseparable_iff_ae_eq

theorem mk_eq_mk_iff_measure_symmDiff : (mk s hs : MeasureAlgebra μ) = mk t ht ↔ μ (s ∆ t) = 0 :=
  mk_eq_mk.trans measure_symmDiff_eq_zero_iff.symm

theorem mk_congr (h : s = t) : (mk s hs : MeasureAlgebra μ) = mk t ht := by
  subst h; rfl

/-! ### The universal property -/

section Lift

variable {β : Type*}

/-- Descend a function of measurable sets that takes equal values on almost everywhere equal
sets to the measure algebra. -/
def lift (f : ∀ s : Set α, MeasurableSet s → β)
    (hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht) : MeasureAlgebra μ → β :=
  SeparationQuotient.lift (fun s : MeasuredSets μ ↦ f s s.property)
    fun s t h ↦ hf s t s.property t.property (MeasuredSets.inseparable_iff_ae_eq.1 h)

@[simp]
theorem lift_mk (f : ∀ s : Set α, MeasurableSet s → β)
    (hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht) (s : Set α) (hs : MeasurableSet s) :
    lift f hf (mk s hs : MeasureAlgebra μ) = f s hs := (rfl)

/-- A function on the measure algebra is determined by its values on classes: it is the lift of
its restriction to measurable sets. -/
theorem lift_unique {f : ∀ s : Set α, MeasurableSet s → β}
    (hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht) {g : MeasureAlgebra μ → β}
    (hg : ∀ s hs, g (mk s hs) = f s hs) : lift f hf = g := by
  funext a
  induction a using ind with | h s hs => rw [lift_mk, hg]

/-- Descend a function of two measurable sets that takes equal values on almost everywhere equal
pairs of sets to the measure algebra. -/
def lift₂ (f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β)
    (hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
      f s hs t ht = f s' hs' t' ht') :
    MeasureAlgebra μ → MeasureAlgebra μ → β :=
  SeparationQuotient.lift₂ (fun s t : MeasuredSets μ ↦ f s s.property t t.property)
    fun s t s' t' hs ht ↦ hf s t s' t' s.property t.property s'.property t'.property
      (MeasuredSets.inseparable_iff_ae_eq.1 hs) (MeasuredSets.inseparable_iff_ae_eq.1 ht)

@[simp]
theorem lift₂_mk (f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β)
    (hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
      f s hs t ht = f s' hs' t' ht')
    (s : Set α) (hs : MeasurableSet s) (t : Set α) (ht : MeasurableSet t) :
    lift₂ f hf (mk s hs : MeasureAlgebra μ) (mk t ht) = f s hs t ht := (rfl)

/-- A function of two elements of the measure algebra is determined by its values on classes: it
is the lift of its restriction to pairs of measurable sets. -/
theorem lift₂_unique {f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β}
    (hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
      f s hs t ht = f s' hs' t' ht')
    {g : MeasureAlgebra μ → MeasureAlgebra μ → β}
    (hg : ∀ s hs t ht, g (mk s hs) (mk t ht) = f s hs t ht) : lift₂ f hf = g := by
  funext a b
  induction a, b using ind₂ with | h s hs t ht => rw [lift₂_mk, hg]

end Lift

/-! ### Boolean operations -/

/-- The order of the measure algebra: almost-everywhere inclusion of representatives
(`TauCeti.MeasureAlgebra.mk_le_mk`). -/
instance : LE (MeasureAlgebra μ) where
  le := lift₂ (fun s _ t _ ↦ s ≤ᵐ[μ] t) fun _ _ _ _ _ _ _ _ hs ht ↦
    propext ⟨fun h ↦ h.congr hs ht, fun h ↦ h.congr hs.symm ht.symm⟩

instance : Max (MeasureAlgebra μ) where
  max := lift₂ (fun s hs t ht ↦ mk (s ∪ t) (hs.union ht)) fun _ _ _ _ _ _ _ _ hs ht ↦
    mk_eq_mk.2 (ae_eq_set_union hs ht)

instance : Min (MeasureAlgebra μ) where
  min := lift₂ (fun s hs t ht ↦ mk (s ∩ t) (hs.inter ht)) fun _ _ _ _ _ _ _ _ hs ht ↦
    mk_eq_mk.2 (ae_eq_set_inter hs ht)

instance : Compl (MeasureAlgebra μ) where
  compl := lift (fun s hs ↦ mk sᶜ hs.compl) fun _ _ _ _ h ↦ mk_eq_mk.2 (ae_eq_set_compl_compl.2 h)

instance : SDiff (MeasureAlgebra μ) where
  sdiff := lift₂ (fun s hs t ht ↦ mk (s \ t) (hs.diff ht)) fun _ _ _ _ _ _ _ _ hs ht ↦
    mk_eq_mk.2 (ae_eq_set_sdiff hs ht)

instance : HImp (MeasureAlgebra μ) where
  himp := lift₂ (fun s hs t ht ↦ mk (t ∪ sᶜ) (ht.union hs.compl)) fun _ _ _ _ _ _ _ _ hs ht ↦
    mk_eq_mk.2 (ae_eq_set_union ht (ae_eq_set_compl_compl.2 hs))

instance : Top (MeasureAlgebra μ) := ⟨mk univ .univ⟩

instance : Bot (MeasureAlgebra μ) := ⟨mk ∅ .empty⟩

/-- The order of the measure algebra is almost-everywhere inclusion of representatives. -/
@[simp]
theorem mk_le_mk : (mk s hs : MeasureAlgebra μ) ≤ mk t ht ↔ s ≤ᵐ[μ] t :=
  Iff.of_eq (lift₂_mk _ _ s hs t ht)

theorem mk_le_mk_iff_measure_sdiff : (mk s hs : MeasureAlgebra μ) ≤ mk t ht ↔ μ (s \ t) = 0 :=
  mk_le_mk.trans ae_subset

theorem mk_le_mk_of_subset (h : s ⊆ t) : (mk s hs : MeasureAlgebra μ) ≤ mk t ht :=
  mk_le_mk.2 (EventuallySubset.of_subset h)

@[simp]
theorem mk_sup : (mk s hs ⊔ mk t ht : MeasureAlgebra μ) = mk (s ∪ t) (hs.union ht) :=
  lift₂_mk _ _ s hs t ht

@[simp]
theorem mk_inf : (mk s hs ⊓ mk t ht : MeasureAlgebra μ) = mk (s ∩ t) (hs.inter ht) :=
  lift₂_mk _ _ s hs t ht

@[simp]
theorem mk_compl : (mk s hs : MeasureAlgebra μ)ᶜ = mk sᶜ hs.compl :=
  lift_mk _ _ s hs

@[simp]
theorem mk_sdiff : (mk s hs \ mk t ht : MeasureAlgebra μ) = mk (s \ t) (hs.diff ht) :=
  lift₂_mk _ _ s hs t ht

@[simp]
theorem mk_himp : (mk s hs ⇨ mk t ht : MeasureAlgebra μ) = mk (t ∪ sᶜ) (ht.union hs.compl) :=
  lift₂_mk _ _ s hs t ht

@[simp]
theorem mk_empty : (mk ∅ .empty : MeasureAlgebra μ) = ⊥ := (rfl)

@[simp]
theorem mk_univ : (mk univ .univ : MeasureAlgebra μ) = ⊤ := (rfl)

/-- The partial order of the measure algebra: almost-everywhere inclusion of representatives. -/
instance instPartialOrder : PartialOrder (MeasureAlgebra μ) where
  le_refl a := by
    induction a using ind with | h s hs => exact mk_le_mk_of_subset subset_rfl
  le_trans a b c := by
    induction a, b, c using ind₃ with | h s hs t ht u hu => ?_
    simp only [mk_le_mk]
    exact fun hst htu ↦ hst.trans htu
  le_antisymm a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    simp only [mk_le_mk, mk_eq_mk]
    exact fun hst hts ↦ hst.antisymm hts

/-- The distributive lattice of the measure algebra: union and intersection of representatives
(`TauCeti.MeasureAlgebra.mk_sup` and `TauCeti.MeasureAlgebra.mk_inf`). -/
instance instDistribLattice : DistribLattice (MeasureAlgebra μ) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_sup]
    exact mk_le_mk_of_subset subset_union_left
  le_sup_right a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_sup]
    exact mk_le_mk_of_subset subset_union_right
  sup_le a b c := by
    induction a, b, c using ind₃ with | h s hs t ht u hu => ?_
    simp only [mk_sup, mk_le_mk]
    exact fun hsu htu ↦ (hsu.union htu).trans (EventuallySubset.of_subset (union_self u).le)
  inf_le_left a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_inf]
    exact mk_le_mk_of_subset inter_subset_left
  inf_le_right a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_inf]
    exact mk_le_mk_of_subset inter_subset_right
  le_inf a b c := by
    induction a, b, c using ind₃ with | h s hs t ht u hu => ?_
    simp only [mk_inf, mk_le_mk]
    exact fun hst hsu ↦ (EventuallySubset.of_subset (inter_self s).ge).trans (hst.inter hsu)
  le_sup_inf a b c := by
    induction a, b, c using ind₃ with | h s hs t ht u hu => ?_
    simp only [mk_sup, mk_inf]
    exact mk_le_mk_of_subset (union_inter_distrib_left s t u).ge

/-- The Boolean algebra of the measure algebra: complement, difference, top and bottom are those of
representatives (`TauCeti.MeasureAlgebra.mk_compl` and its companions). -/
instance instBooleanAlgebra : BooleanAlgebra (MeasureAlgebra μ) where
  __ := instDistribLattice
  inf_compl_le_bot a := by
    induction a using ind with | h s hs => ?_
    rw [mk_compl, mk_inf, ← mk_empty]
    exact mk_le_mk_of_subset (inter_compl_self s).le
  top_le_sup_compl a := by
    induction a using ind with | h s hs => ?_
    rw [mk_compl, mk_sup, ← mk_univ]
    exact mk_le_mk_of_subset (union_compl_self s).ge
  le_top a := by
    induction a using ind with | h s hs => ?_
    rw [← mk_univ]
    exact mk_le_mk_of_subset (subset_univ s)
  bot_le a := by
    induction a using ind with | h s hs => ?_
    rw [← mk_empty]
    exact mk_le_mk_of_subset (empty_subset s)
  sdiff_eq a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_sdiff, mk_compl, mk_inf]
    exact mk_congr (Set.sdiff_eq s t)
  himp_eq a b := by
    induction a, b using ind₂ with | h s hs t ht => ?_
    rw [mk_himp, mk_compl, mk_sup]

@[simp]
theorem mk_eq_bot : (mk s hs : MeasureAlgebra μ) = ⊥ ↔ μ s = 0 := by
  rw [← mk_empty, mk_eq_mk, ae_eq_empty]

@[simp]
theorem mk_eq_top : (mk s hs : MeasureAlgebra μ) = ⊤ ↔ μ sᶜ = 0 := by
  rw [← mk_univ, mk_eq_mk, ae_eq_univ]

@[simp]
theorem mk_symmDiff : (mk s hs ∆ mk t ht : MeasureAlgebra μ) = mk (s ∆ t) (hs.symmDiff ht) := by
  rw [symmDiff_def, mk_sdiff, mk_sdiff, mk_sup]
  exact mk_congr (symmDiff_def _ _).symm

instance : Inhabited (MeasureAlgebra μ) := ⟨⊥⟩

@[simp]
theorem disjoint_mk : Disjoint (mk s hs : MeasureAlgebra μ) (mk t ht) ↔ μ (s ∩ t) = 0 := by
  rw [disjoint_iff, mk_inf, mk_eq_bot]

/-! ### The measure of a class -/

/-- The measure of an element of the measure algebra: the measure of any representative. -/
def measure : MeasureAlgebra μ → ℝ≥0∞ :=
  lift (fun s _ ↦ μ s) fun _ _ _ _ h ↦ measure_congr h

@[simp]
theorem measure_mk : (mk s hs : MeasureAlgebra μ).measure = μ s := (rfl)

@[simp]
theorem measure_bot : (⊥ : MeasureAlgebra μ).measure = 0 := by
  rw [← mk_empty, measure_mk, measure_empty]

@[simp]
theorem measure_top : (⊤ : MeasureAlgebra μ).measure = μ univ := by
  rw [← mk_univ, measure_mk]

@[simp]
theorem measure_eq_zero_iff {a : MeasureAlgebra μ} : a.measure = 0 ↔ a = ⊥ := by
  induction a using ind
  rw [measure_mk, mk_eq_bot]

@[gcongr]
theorem measure_mono {a b : MeasureAlgebra μ} (h : a ≤ b) : a.measure ≤ b.measure := by
  induction a, b using ind₂
  exact measure_mono_ae (mk_le_mk.1 h)

theorem measure_sup_add_measure_inf (a b : MeasureAlgebra μ) :
    (a ⊔ b).measure + (a ⊓ b).measure = a.measure + b.measure := by
  induction a, b using ind₂ with | h s hs t ht => ?_
  simp only [mk_sup, mk_inf, measure_mk]
  exact measure_union_add_inter s ht

theorem measure_sup_of_disjoint {a b : MeasureAlgebra μ} (h : Disjoint a b) :
    (a ⊔ b).measure = a.measure + b.measure := by
  rw [← measure_sup_add_measure_inf, h.eq_bot, measure_bot, add_zero]

theorem measure_sup_le (a b : MeasureAlgebra μ) : (a ⊔ b).measure ≤ a.measure + b.measure :=
  (le_self_add).trans (measure_sup_add_measure_inf a b).le

/-! ### The metric -/

@[simp]
theorem edist_mk_mk : edist (mk s hs : MeasureAlgebra μ) (mk t ht) = μ (s ∆ t) :=
  (SeparationQuotient.edist_mk _ _).trans (MeasuredSets.edist_def _ _)

/-- The distance between two classes is the measure of their symmetric difference. -/
theorem edist_eq_measure_symmDiff (a b : MeasureAlgebra μ) : edist a b = (a ∆ b).measure := by
  induction a, b using ind₂
  rw [edist_mk_mk, mk_symmDiff, measure_mk]

/-- For a finite measure, the measure algebra is a metric space. -/
instance [IsFiniteMeasure μ] : MetricSpace (MeasureAlgebra μ) :=
  EMetricSpace.toMetricSpace fun a b ↦ by
    induction a, b using ind₂
    rw [edist_mk_mk]
    exact measure_ne_top _ _

@[simp]
theorem dist_mk_mk [IsFiniteMeasure μ] :
    dist (mk s hs : MeasureAlgebra μ) (mk t ht) = μ.real (s ∆ t) := by
  rw [dist_edist, edist_mk_mk, measureReal_def]

theorem edist_bot_right (a : MeasureAlgebra μ) : edist a ⊥ = a.measure := by
  rw [edist_eq_measure_symmDiff, symmDiff_bot]

theorem edist_compl_compl (a b : MeasureAlgebra μ) : edist aᶜ bᶜ = edist a b := by
  rw [edist_eq_measure_symmDiff, edist_eq_measure_symmDiff, compl_symmDiff_compl]

/-- Complementation is an isometric involution of the measure algebra. -/
theorem isometry_compl : Isometry (compl : MeasureAlgebra μ → MeasureAlgebra μ) :=
  edist_compl_compl

theorem continuous_measure : Continuous (measure : MeasureAlgebra μ → ℝ≥0∞) :=
  -- By definition, `measure` is the descent `SeparationQuotient.lift` of `s ↦ μ s` along the
  -- quotient map `MeasuredSets μ → MeasureAlgebra μ`, whose continuity Mathlib provides.
  SeparationQuotient.continuous_lift MeasuredSets.continuous_measure

theorem edist_sup_sup_le (a b c d : MeasureAlgebra μ) :
    edist (a ⊔ b) (c ⊔ d) ≤ edist a c + edist b d := by
  induction a, c using ind₂; induction b, d using ind₂
  simp only [mk_sup, edist_mk_mk]
  exact (MeasureTheory.measure_mono union_symmDiff_union_subset).trans (measure_union_le _ _)

theorem edist_inf_inf_le (a b c d : MeasureAlgebra μ) :
    edist (a ⊓ b) (c ⊓ d) ≤ edist a c + edist b d := by
  rw [← edist_compl_compl, compl_inf, compl_inf, ← edist_compl_compl a, ← edist_compl_compl b]
  exact edist_sup_sup_le _ _ _ _

theorem edist_sdiff_sdiff_le (a b c d : MeasureAlgebra μ) :
    edist (a \ b) (c \ d) ≤ edist a c + edist b d := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq, ← edist_compl_compl b]
  exact edist_inf_inf_le _ _ _ _

instance instTopologicalLattice : TopologicalLattice (MeasureAlgebra μ) where
  continuous_sup := (LipschitzWith.uncurry_of_edist_le_add edist_sup_sup_le).continuous
  continuous_inf := (LipschitzWith.uncurry_of_edist_le_add edist_inf_inf_le).continuous

/-! ### Separability -/

/-- If the measure algebra of `μ` is separable, then `μ` is separable. -/
theorem isSeparable_of_separableSpace [h : SeparableSpace (MeasureAlgebra μ)] : IsSeparable μ :=
  -- The quotient map `MeasuredSets μ → MeasureAlgebra μ` is open and inducing, so the
  -- pseudo-extended-metric space `MeasuredSets μ` and its subspace of sets of finite measure are
  -- separable. (`MeasureAlgebra μ` is by definition that separation quotient.)
  have : SeparableSpace (SeparationQuotient (MeasuredSets μ)) := h
  have : SeparableSpace (MeasuredSets μ) :=
    SeparationQuotient.isOpenMap_mk.separableSpace_of_isInducing SeparationQuotient.isInducing_mk
  isSeparable_iff_separableSpace_measuredSets_measure_ne_top.2 inferInstance

/-- The measure algebra of a separable finite measure is separable. -/
instance [IsFiniteMeasure μ] [IsSeparable μ] : SeparableSpace (MeasureAlgebra μ) :=
  -- For finite `μ`, every class is the class of a set of finite measure, so the measure algebra
  -- is a continuous image of the separable space of measurable sets of finite measure, under the
  -- quotient map `SeparationQuotient.mk` that defines `TauCeti.MeasureAlgebra.mk`.
  have := isSeparable_iff_separableSpace_measuredSets_measure_ne_top.1 ‹IsSeparable μ›
  DenseRange.separableSpace
    (f := fun s : {s : MeasuredSets μ // μ s ≠ ∞} ↦
      (SeparationQuotient.mk s.val : MeasureAlgebra μ))
    (Function.Surjective.denseRange fun a ↦
      ind (fun s hs ↦ ⟨⟨⟨s, hs⟩, measure_ne_top μ s⟩, rfl⟩) a)
    (SeparationQuotient.continuous_mk.comp continuous_subtypeVal)

/-- A finite measure is separable exactly when its measure algebra is separable. -/
theorem isSeparable_iff_separableSpace [IsFiniteMeasure μ] :
    IsSeparable μ ↔ SeparableSpace (MeasureAlgebra μ) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isSeparable_of_separableSpace⟩

/-- For a finite measure `μ`, `1 ≤ p < ∞` and a nonzero separable normed space `E`, the measure
algebra of `μ` is separable exactly when `Lᵖ(μ; E)` is. -/
theorem separableSpace_iff_separableSpace_Lp [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [Nontrivial E] [SeparableSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : SeparableSpace (MeasureAlgebra μ) ↔ SeparableSpace (Lp E p μ) := by
  rw [← isSeparable_iff_separableSpace]
  refine ⟨fun _ ↦ ?_, fun _ ↦ TauCeti.isSeparable_of_separableSpace_Lp E p⟩
  -- Mathlib's `MeasureTheory.Lp.SecondCountableTopology` gives the forward direction.
  have : Fact (p ≠ ∞) := ⟨hp⟩
  infer_instance

/-! ### Completion of the measure -/

variable (μ) in
/-- Completing a measure does not change its measure algebra: the inclusion of measurable sets
induces an isometric equivalence of measure algebras, whose inverse sends a null measurable set to
the class of any measurable set agreeing with it almost everywhere. -/
def completionIsometryEquiv : MeasureAlgebra μ ≃ᵢ MeasureAlgebra μ.completion where
  toEquiv := .ofBijective (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ)))
    ⟨MeasuredSets.isometry_map_toCompletion.injective, MeasuredSets.surjective_map_toCompletion⟩
  isometry_toFun := MeasuredSets.isometry_map_toCompletion

/-- The completion equivalence sends the class of a measurable set to its class for the
completed measure. -/
@[simp]
theorem completionIsometryEquiv_mk (s : Set α) (hs : MeasurableSet s) :
    completionIsometryEquiv μ (mk s hs) = mk (μ := μ.completion) s hs.nullMeasurableSet :=
  (SeparationQuotient.map_mk MeasuredSets.isometry_toCompletion.uniformContinuous _).trans
    (congrArg SeparationQuotient.mk (SetLike.coe_injective (MeasuredSets.coe_toCompletion _)))

/-- The inverse completion equivalence sends the class of a null measurable set to the class of
any measurable set agreeing with it almost everywhere. -/
theorem completionIsometryEquiv_symm_mk (s : Set (NullMeasurableSpace α μ)) (hs : MeasurableSet s)
    (t : Set α) (ht : MeasurableSet t) (hst : s =ᵐ[μ] t) :
    (completionIsometryEquiv μ).symm (mk s hs) = mk t ht := by
  rw [IsometryEquiv.symm_apply_eq, completionIsometryEquiv_mk]
  exact mk_eq_mk.2 (by rwa [Measure.ae_completion])

end MeasureAlgebra

end TauCeti
