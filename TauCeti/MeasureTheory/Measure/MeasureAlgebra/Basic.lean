/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Order.Lattice
public import TauCeti.MeasureTheory.Measure.MeasuredSets.Basic
public import TauCeti.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Topology.Algebra.SeparationQuotient.Lattice
import Mathlib.Order.Heyting.Hom
import TauCeti.MeasureTheory.Measure.MeasuredSets.Completion
import TauCeti.MeasureTheory.Measure.SeparableMeasure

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
of measurable sets respecting almost-everywhere equality into a function of classes. Topological
facts about `MeasuredSets μ` carry over along the class map `s ↦ mk s`, which is an isometry
(`TauCeti.MeasureAlgebra.isometry_mk`) and an open quotient map
(`TauCeti.MeasureAlgebra.isOpenQuotientMap_mk`).

Union and intersection descend as for any topological lattice (`SeparationQuotient.instLattice`),
and complement descends by `TauCeti.MeasureAlgebra.lift`. Union, intersection, complement and
difference are Lipschitz for the metric, and the measure of a class is additive on disjoint classes.

For a finite measure the measure algebra is separable exactly when `μ` is separable in the sense
of `MeasureTheory.IsSeparable`. The comparison with separability of `Lᵖ(μ; E)`, scalar `L²`
included, is `TauCeti.MeasureAlgebra.separableSpace_iff_separableSpace_Lp` in
`TauCeti.MeasureTheory.Function.Lp.Separable`.

## Main declarations

* `TauCeti.MeasureAlgebra μ`: the measure algebra of `μ`, with `TauCeti.MeasureAlgebra.mk s hs`
  the class of a measurable set `s`; `TauCeti.MeasureAlgebra.mk_eq_mk` characterizes equality of
  classes by almost-everywhere equality of sets, and `TauCeti.MeasureAlgebra.ind` (with
  `TauCeti.MeasureAlgebra.ind₂` and `TauCeti.MeasureAlgebra.ind₃`) says every element is a class.
* `TauCeti.MeasureAlgebra.lift` and `TauCeti.MeasureAlgebra.lift₂`: the universal property of the
  quotient, with `TauCeti.MeasureAlgebra.lift_mk` and `TauCeti.MeasureAlgebra.lift_unique`, and
  evaluation at the classes `⊥` and `⊤` of `∅` and `univ` (`TauCeti.MeasureAlgebra.lift_bot`,
  `TauCeti.MeasureAlgebra.lift₂_bot_left` and their companions).
* `TauCeti.MeasureAlgebra.isometry_mk` and `TauCeti.MeasureAlgebra.isOpenQuotientMap_mk`: the class
  map from `MeasuredSets μ` is an isometry and an open quotient map, so a descended function is
  continuous exactly when it is continuous on `MeasuredSets μ`
  (`TauCeti.MeasureAlgebra.continuous_lift_iff` and `TauCeti.MeasureAlgebra.continuous_lift₂_iff`).
* `TauCeti.MeasureAlgebra.instBooleanAlgebra`: the Boolean algebra structure, with
  `TauCeti.MeasureAlgebra.mk_sup_mk`, `mk_inf_mk`, `compl_mk`, `mk_sdiff_mk`, `mk_himp_mk` and
  `TauCeti.MeasureAlgebra.mk_le_mk`.
* `TauCeti.MeasureAlgebra.measure`: the measure of a class, with
  `TauCeti.MeasureAlgebra.measure_sup_add_measure_inf`,
  `TauCeti.MeasureAlgebra.measure_inf_add_measure_sdiff`,
  `TauCeti.MeasureAlgebra.measure_add_measure_compl` and
  `TauCeti.MeasureAlgebra.measure_eq_zero_iff`.
* `TauCeti.MeasureAlgebra.edist_eq_measure_symmDiff`: `edist a b = (a ∆ b).measure`, with the
  real-valued form `TauCeti.MeasureAlgebra.dist_eq_measure_symmDiff` for finite `μ`; the lattice
  operations are continuous (`TauCeti.MeasureAlgebra.instTopologicalLattice`) and complement is an
  isometry (`TauCeti.MeasureAlgebra.isometry_compl`).
* `TauCeti.MeasureAlgebra.isSeparable_iff_separableSpace`: a finite measure is separable exactly
  when its measure algebra is.
* `TauCeti.MeasureAlgebra.completionIsometryEquiv`: completing `μ` does not change its measure
  algebra; the equivalence preserves the distance, the order
  (`TauCeti.MeasureAlgebra.completionIsometryEquiv_le_iff`), the Boolean operations
  (`TauCeti.MeasureAlgebra.completionIsometryEquiv_sup`, `completionIsometryEquiv_inf`,
  `completionIsometryEquiv_sdiff`, `completionIsometryEquiv_compl`,
  `completionIsometryEquiv_symmDiff` and `completionIsometryEquiv_himp`) and the measure
  (`TauCeti.MeasureAlgebra.measure_completionIsometryEquiv`), and so does its inverse
  (`TauCeti.MeasureAlgebra.completionIsometryEquiv_symm_sup` and its companions). As an order
  isomorphism it is `TauCeti.MeasureAlgebra.completionOrderIso`.

## References

* P. R. Halmos, *Measure Theory*, Van Nostrand, 1950, §40 (the metric space of a measure ring).
* D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin, 2002, §§321 and 323 (measure
  algebras and their topology).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Function Filter
open scoped ENNReal symmDiff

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

/-- The realization of `mk` as a class of the separation quotient. -/
private theorem mk_def :
    (mk s hs : MeasureAlgebra μ) = SeparationQuotient.mk (X := MeasuredSets μ) ⟨s, hs⟩ := rfl

/-- The class in the separation quotient of an element of `MeasuredSets μ` with underlying set `s`
is `mk s`. -/
private theorem mk_coe_eq {a : MeasuredSets μ} (h : (a : Set α) = s) :
    (SeparationQuotient.mk a : MeasureAlgebra μ) = mk s hs :=
  congrArg SeparationQuotient.mk (SetLike.coe_injective h)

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

theorem mk_congr (h : s = t) : (mk s hs : MeasureAlgebra μ) = mk t ht := by
  subst h; rfl

/-! ### The class map -/

/-- The class map from `MeasuredSets μ` to the measure algebra is an isometry. -/
theorem isometry_mk :
    Isometry fun s : MeasuredSets μ ↦ (mk (s : Set α) s.property : MeasureAlgebra μ) :=
  -- By definition, this map is `SeparationQuotient.mk`.
  SeparationQuotient.edist_mk

/-- The class map from `MeasuredSets μ` to the measure algebra is an open quotient map, so the
measure algebra carries the quotient topology. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun s : MeasuredSets μ ↦ (mk (s : Set α) s.property : MeasureAlgebra μ) :=
  -- By definition, this map is `SeparationQuotient.mk`.
  SeparationQuotient.isOpenQuotientMap_mk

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
    lift f hf (mk s hs : MeasureAlgebra μ) = f s hs :=
  SeparationQuotient.lift_mk _ _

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
    lift₂ f hf (mk s hs : MeasureAlgebra μ) (mk t ht) = f s hs t ht :=
  SeparationQuotient.lift₂_mk _ _ _

/-- A function of two elements of the measure algebra is determined by its values on classes: it
is the lift of its restriction to pairs of measurable sets. -/
theorem lift₂_unique {f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β}
    (hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
      f s hs t ht = f s' hs' t' ht')
    {g : MeasureAlgebra μ → MeasureAlgebra μ → β}
    (hg : ∀ s hs t ht, g (mk s hs) (mk t ht) = f s hs t ht) : lift₂ f hf = g := by
  funext a b
  induction a, b using ind₂ with | h s hs t ht => rw [lift₂_mk, hg]

variable [TopologicalSpace β]

/-- A descended function is continuous exactly when it is continuous on `MeasuredSets μ`. -/
@[simp]
theorem continuous_lift_iff {f : ∀ s : Set α, MeasurableSet s → β}
    {hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht} :
    Continuous (lift f hf) ↔ Continuous fun s : MeasuredSets μ ↦ f s s.property := by
  simp only [isOpenQuotientMap_mk.isQuotientMap.continuous_iff, comp_def, lift_mk]

/-- A descended function of two variables is jointly continuous exactly when it is jointly
continuous on `MeasuredSets μ`. -/
@[simp]
theorem continuous_lift₂_iff
    {f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β}
    {hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
      f s hs t ht = f s' hs' t' ht'} :
    Continuous (uncurry (lift₂ f hf)) ↔
      Continuous fun p : MeasuredSets μ × MeasuredSets μ ↦
        f p.1 p.1.property p.2 p.2.property := by
  simp only [(isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff,
    comp_def, Prod.map, uncurry, lift₂_mk]

end Lift

/-! ### Boolean operations -/

/-- The lattice of the measure algebra: union and intersection of representatives
(`TauCeti.MeasureAlgebra.mk_sup_mk` and `TauCeti.MeasureAlgebra.mk_inf_mk`), ordered by
almost-everywhere inclusion (`TauCeti.MeasureAlgebra.mk_le_mk`). -/
instance instLattice : Lattice (MeasureAlgebra μ) :=
  inferInstanceAs (Lattice (SeparationQuotient (MeasuredSets μ)))

instance instOrderBot : OrderBot (MeasureAlgebra μ) :=
  inferInstanceAs (OrderBot (SeparationQuotient (MeasuredSets μ)))

/-- The lattice operations of the measure algebra are continuous. -/
instance instTopologicalLattice : TopologicalLattice (MeasureAlgebra μ) :=
  inferInstanceAs (TopologicalLattice (SeparationQuotient (MeasuredSets μ)))

instance : Compl (MeasureAlgebra μ) where
  compl := lift (fun s hs ↦ mk sᶜ hs.compl) fun _ _ _ _ h ↦ mk_eq_mk.2 (ae_eq_set_compl_compl.2 h)

instance : Top (MeasureAlgebra μ) := ⟨mk univ .univ⟩

@[simp]
theorem mk_sup_mk : (mk s hs ⊔ mk t ht : MeasureAlgebra μ) = mk (s ∪ t) (hs.union ht) :=
  (SeparationQuotient.mk_sup (X := MeasuredSets μ) ⟨s, hs⟩ ⟨t, ht⟩).symm.trans
    (mk_coe_eq (MeasuredSets.coe_sup _ _))

@[simp]
theorem mk_inf_mk : (mk s hs ⊓ mk t ht : MeasureAlgebra μ) = mk (s ∩ t) (hs.inter ht) :=
  (SeparationQuotient.mk_inf (X := MeasuredSets μ) ⟨s, hs⟩ ⟨t, ht⟩).symm.trans
    (mk_coe_eq (MeasuredSets.coe_inf _ _))

@[simp]
theorem compl_mk : (mk s hs : MeasureAlgebra μ)ᶜ = mk sᶜ hs.compl :=
  lift_mk _ _ s hs

@[simp]
theorem mk_empty : (mk ∅ .empty : MeasureAlgebra μ) = ⊥ :=
  (mk_coe_eq MeasuredSets.coe_bot).symm.trans SeparationQuotient.mk_bot

@[simp]
theorem mk_univ : (mk univ .univ : MeasureAlgebra μ) = ⊤ := (rfl)

/-! The classes of `∅` and `univ` simplify to `⊥` and `⊤`, where descended functions are evaluated
by the following lemmas. -/

section Lift

variable {β : Type*}

@[simp]
theorem lift_bot (f : ∀ s : Set α, MeasurableSet s → β)
    (hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht) :
    lift f hf (⊥ : MeasureAlgebra μ) = f ∅ .empty := by
  rw [← mk_empty, lift_mk]

@[simp]
theorem lift_top (f : ∀ s : Set α, MeasurableSet s → β)
    (hf : ∀ (s t : Set α) hs ht, s =ᵐ[μ] t → f s hs = f t ht) :
    lift f hf (⊤ : MeasureAlgebra μ) = f univ .univ := by
  rw [← mk_univ, lift_mk]

variable (f : ∀ s : Set α, MeasurableSet s → ∀ t : Set α, MeasurableSet t → β)
  (hf : ∀ (s t s' t' : Set α) hs ht hs' ht', s =ᵐ[μ] s' → t =ᵐ[μ] t' →
    f s hs t ht = f s' hs' t' ht')

@[simp]
theorem lift₂_bot_left (b : MeasureAlgebra μ) :
    lift₂ f hf ⊥ b =
      lift (f ∅ .empty) (fun _ _ ht ht' h ↦ hf _ _ _ _ .empty ht .empty ht' .rfl h) b := by
  induction b using ind
  rw [← mk_empty, lift₂_mk, lift_mk]

@[simp]
theorem lift₂_bot_right (a : MeasureAlgebra μ) :
    lift₂ f hf a ⊥ =
      lift (f · · ∅ .empty) (fun _ _ hs hs' h ↦ hf _ _ _ _ hs .empty hs' .empty h .rfl) a := by
  induction a using ind
  rw [← mk_empty, lift₂_mk, lift_mk]

@[simp]
theorem lift₂_top_left (b : MeasureAlgebra μ) :
    lift₂ f hf ⊤ b =
      lift (f univ .univ) (fun _ _ ht ht' h ↦ hf _ _ _ _ .univ ht .univ ht' .rfl h) b := by
  induction b using ind
  rw [← mk_univ, lift₂_mk, lift_mk]

@[simp]
theorem lift₂_top_right (a : MeasureAlgebra μ) :
    lift₂ f hf a ⊤ =
      lift (f · · univ .univ) (fun _ _ hs hs' h ↦ hf _ _ _ _ hs .univ hs' .univ h .rfl) a := by
  induction a using ind
  rw [← mk_univ, lift₂_mk, lift_mk]

end Lift

/-- The order of the measure algebra is almost-everywhere inclusion of representatives. -/
@[simp]
theorem mk_le_mk : (mk s hs : MeasureAlgebra μ) ≤ mk t ht ↔ s ≤ᵐ[μ] t := by
  rw [← sup_eq_right, mk_sup_mk, mk_eq_mk, union_ae_eq_right_iff_ae_subset]

theorem mk_le_mk_of_subset (h : s ⊆ t) : (mk s hs : MeasureAlgebra μ) ≤ mk t ht :=
  mk_le_mk.2 (EventuallySubset.of_subset h)

/-- The Boolean algebra of the measure algebra: complement, top and bottom are those of
representatives (`TauCeti.MeasureAlgebra.compl_mk` and its companions). -/
instance instBooleanAlgebra : BooleanAlgebra (MeasureAlgebra μ) where
  __ := instLattice
  __ := instOrderBot
  le_sup_inf a b c := by
    induction a, b, c using ind₃ with | h s hs t ht u hu => ?_
    simp only [mk_sup_mk, mk_inf_mk]
    exact mk_le_mk_of_subset (union_inter_distrib_left s t u).ge
  inf_compl_le_bot a := by
    induction a using ind with | h s hs => ?_
    rw [compl_mk, mk_inf_mk, ← mk_empty]
    exact mk_le_mk_of_subset (inter_compl_self s).le
  top_le_sup_compl a := by
    induction a using ind with | h s hs => ?_
    rw [compl_mk, mk_sup_mk, ← mk_univ]
    exact mk_le_mk_of_subset (union_compl_self s).ge
  le_top a := by
    induction a using ind with | h s hs => ?_
    rw [← mk_univ]
    exact mk_le_mk_of_subset (subset_univ s)

@[simp]
theorem mk_sdiff_mk : (mk s hs \ mk t ht : MeasureAlgebra μ) = mk (s \ t) (hs.diff ht) := by
  rw [_root_.sdiff_eq, compl_mk, mk_inf_mk]
  exact mk_congr (Set.sdiff_eq s t).symm

@[simp]
theorem mk_himp_mk : (mk s hs ⇨ mk t ht : MeasureAlgebra μ) = mk (t ∪ sᶜ) (ht.union hs.compl) := by
  rw [himp_eq, compl_mk, mk_sup_mk]

@[simp]
theorem mk_eq_bot : (mk s hs : MeasureAlgebra μ) = ⊥ ↔ μ s = 0 := by
  rw [← mk_empty, mk_eq_mk, ae_eq_empty]

@[simp]
theorem bot_eq_mk : ⊥ = (mk s hs : MeasureAlgebra μ) ↔ μ s = 0 :=
  eq_comm.trans mk_eq_bot

@[simp]
theorem mk_eq_top : (mk s hs : MeasureAlgebra μ) = ⊤ ↔ μ sᶜ = 0 := by
  rw [← mk_univ, mk_eq_mk, ae_eq_univ]

@[simp]
theorem top_eq_mk : ⊤ = (mk s hs : MeasureAlgebra μ) ↔ μ sᶜ = 0 :=
  eq_comm.trans mk_eq_top

@[simp]
theorem mk_symmDiff_mk : (mk s hs ∆ mk t ht : MeasureAlgebra μ) = mk (s ∆ t) (hs.symmDiff ht) := by
  rw [symmDiff_def, mk_sdiff_mk, mk_sdiff_mk, mk_sup_mk]
  exact mk_congr (symmDiff_def _ _).symm

instance : Inhabited (MeasureAlgebra μ) := ⟨⊥⟩

@[simp]
theorem disjoint_mk_mk : Disjoint (mk s hs : MeasureAlgebra μ) (mk t ht) ↔ μ (s ∩ t) = 0 := by
  rw [disjoint_iff, mk_inf_mk, mk_eq_bot]

/-! ### The measure of a class -/

/-- The measure of an element of the measure algebra: the measure of any representative. -/
def measure : MeasureAlgebra μ → ℝ≥0∞ :=
  lift (fun s _ ↦ μ s) fun _ _ _ _ h ↦ measure_congr h

@[simp]
theorem measure_mk : (mk s hs : MeasureAlgebra μ).measure = μ s :=
  lift_mk _ _ s hs

@[simp]
theorem measure_bot : (⊥ : MeasureAlgebra μ).measure = 0 := by
  rw [← mk_empty, measure_mk, measure_empty]

@[simp]
theorem measure_top : (⊤ : MeasureAlgebra μ).measure = μ univ := by
  rw [← mk_univ, measure_mk]

/-- An element of the measure algebra has measure zero exactly when it is `⊥`, the class of the null
sets. -/
@[simp]
theorem measure_eq_zero_iff {a : MeasureAlgebra μ} : a.measure = 0 ↔ a = ⊥ := by
  induction a using ind
  rw [measure_mk, mk_eq_bot]

/-- For a finite measure, every element of the measure algebra has finite measure. -/
@[simp]
theorem measure_ne_top [IsFiniteMeasure μ] (a : MeasureAlgebra μ) : a.measure ≠ ∞ := by
  induction a using ind
  rw [measure_mk]
  exact MeasureTheory.measure_ne_top _ _

/-- The measure of a class is monotone for almost-everywhere inclusion. -/
@[gcongr]
theorem measure_mono {a b : MeasureAlgebra μ} (h : a ≤ b) : a.measure ≤ b.measure := by
  induction a, b using ind₂
  rw [measure_mk, measure_mk]
  exact measure_mono_ae (mk_le_mk.1 h)

/-- The measure is modular: the measures of `a ⊔ b` and `a ⊓ b` add up to those of `a` and `b`. -/
theorem measure_sup_add_measure_inf (a b : MeasureAlgebra μ) :
    (a ⊔ b).measure + (a ⊓ b).measure = a.measure + b.measure := by
  induction a, b using ind₂ with | h s hs t ht => ?_
  simp only [mk_sup_mk, mk_inf_mk, measure_mk]
  exact measure_union_add_inter s ht

/-- The measure is additive on disjoint elements of the measure algebra. -/
theorem measure_sup_of_disjoint {a b : MeasureAlgebra μ} (h : Disjoint a b) :
    (a ⊔ b).measure = a.measure + b.measure := by
  rw [← measure_sup_add_measure_inf, h.eq_bot, measure_bot, add_zero]

/-- The measure is subadditive: the measure of `a ⊔ b` is at most the sum of those of `a` and
`b`. -/
theorem measure_sup_le (a b : MeasureAlgebra μ) : (a ⊔ b).measure ≤ a.measure + b.measure :=
  (le_self_add).trans (measure_sup_add_measure_inf a b).le

/-- The measures of `a ⊓ b` and `a \ b` add up to the measure of `a`. -/
theorem measure_inf_add_measure_sdiff (a b : MeasureAlgebra μ) :
    (a ⊓ b).measure + (a \ b).measure = a.measure := by
  rw [← measure_sup_of_disjoint disjoint_inf_sdiff, sup_inf_sdiff]

/-- The measures of a class and of its complement add up to the measure of the whole space. -/
theorem measure_add_measure_compl (a : MeasureAlgebra μ) :
    a.measure + aᶜ.measure = μ univ := by
  rw [← measure_sup_of_disjoint disjoint_compl_right, sup_compl_eq_top, measure_top]

/-! ### The metric -/

@[simp]
theorem edist_mk_mk : edist (mk s hs : MeasureAlgebra μ) (mk t ht) = μ (s ∆ t) :=
  -- The representatives are `⟨s, hs⟩` and `⟨t, ht⟩` in `MeasuredSets μ`, whose coercions to sets
  -- unfold to `s` and `t`.
  (SeparationQuotient.edist_mk _ _).trans (MeasuredSets.edist_def _ _)

/-- The extended distance between two classes is the measure of their symmetric difference. -/
theorem edist_eq_measure_symmDiff (a b : MeasureAlgebra μ) : edist a b = (a ∆ b).measure := by
  induction a, b using ind₂
  rw [edist_mk_mk, mk_symmDiff_mk, measure_mk]

/-- For a finite measure, the measure algebra is a metric space. -/
instance [IsFiniteMeasure μ] : MetricSpace (MeasureAlgebra μ) :=
  -- Built from the extended metric above, so that the two extended distances agree by unfolding
  -- instances. Transferring `SeparationQuotient.instMetricSpace` loses this outside this file.
  EMetricSpace.toMetricSpace fun a b ↦ by
    rw [edist_eq_measure_symmDiff]
    exact measure_ne_top _

@[simp]
theorem dist_mk_mk [IsFiniteMeasure μ] :
    dist (mk s hs : MeasureAlgebra μ) (mk t ht) = μ.real (s ∆ t) := by
  rw [dist_edist, edist_mk_mk, measureReal_def]

/-- For a finite measure, the distance between two classes is the measure of their symmetric
difference, as a real number. -/
theorem dist_eq_measure_symmDiff [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    dist a b = (a ∆ b).measure.toReal := by
  rw [dist_edist, edist_eq_measure_symmDiff]

/-- The measure of a class is its extended distance to `⊥`. -/
@[simp]
theorem edist_bot_right (a : MeasureAlgebra μ) : edist a ⊥ = a.measure := by
  rw [edist_eq_measure_symmDiff, symmDiff_bot]

@[simp]
theorem edist_bot_left (a : MeasureAlgebra μ) : edist ⊥ a = a.measure := by
  rw [edist_comm, edist_bot_right]

/-- For a finite measure, the measure of a class, as a real number, is its distance to `⊥`. -/
@[simp]
theorem dist_bot_right [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    dist a ⊥ = a.measure.toReal := by
  rw [dist_edist, edist_bot_right]

@[simp]
theorem dist_bot_left [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    dist ⊥ a = a.measure.toReal := by
  rw [dist_comm, dist_bot_right]

/-- Complement preserves the extended distance of the measure algebra. -/
@[simp]
theorem edist_compl_compl (a b : MeasureAlgebra μ) : edist aᶜ bᶜ = edist a b := by
  rw [edist_eq_measure_symmDiff, edist_eq_measure_symmDiff, compl_symmDiff_compl]

/-- Complementation is an isometry of the measure algebra. -/
theorem isometry_compl : Isometry (compl : MeasureAlgebra μ → MeasureAlgebra μ) :=
  edist_compl_compl

/-- For a finite measure, complement preserves the distance of the measure algebra. -/
@[simp]
theorem dist_compl_compl [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) : dist aᶜ bᶜ = dist a b :=
  isometry_compl.dist_eq a b

/-- The measure of a class depends continuously on the class. -/
theorem continuous_measure : Continuous (measure : MeasureAlgebra μ → ℝ≥0∞) :=
  continuous_lift_iff.2 MeasuredSets.continuous_measure

/-- The supremum is non-expansive in each variable: the extended distance between `a ⊔ b` and
`c ⊔ d` is at most the sum of the extended distances between `a` and `c` and between `b` and
`d`. -/
theorem edist_sup_sup_le (a b c d : MeasureAlgebra μ) :
    edist (a ⊔ b) (c ⊔ d) ≤ edist a c + edist b d := by
  -- By definition, the lattice and the extended distance are those of the separation quotient of
  -- `MeasuredSets μ`, so the bound is the one for representatives.
  have key : ∀ a b c d : SeparationQuotient (MeasuredSets μ),
      edist (a ⊔ b) (c ⊔ d) ≤ edist a c + edist b d :=
    SeparationQuotient.surjective_mk.forall₂.2 fun s t ↦
      SeparationQuotient.surjective_mk.forall₂.2 fun u v ↦ by
        simpa only [← SeparationQuotient.mk_sup, SeparationQuotient.edist_mk] using
          MeasuredSets.edist_sup_sup_le s t u v
  exact key a b c d

/-- The infimum is non-expansive in each variable: the extended distance between `a ⊓ b` and
`c ⊓ d` is at most the sum of the extended distances between `a` and `c` and between `b` and
`d`. -/
theorem edist_inf_inf_le (a b c d : MeasureAlgebra μ) :
    edist (a ⊓ b) (c ⊓ d) ≤ edist a c + edist b d := by
  rw [← edist_compl_compl, compl_inf, compl_inf, ← edist_compl_compl a, ← edist_compl_compl b]
  exact edist_sup_sup_le _ _ _ _

/-- Difference is non-expansive in each variable: the extended distance between `a \ b` and
`c \ d` is at most the sum of the extended distances between `a` and `c` and between `b` and
`d`. -/
theorem edist_sdiff_sdiff_le (a b c d : MeasureAlgebra μ) :
    edist (a \ b) (c \ d) ≤ edist a c + edist b d := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq, ← edist_compl_compl b]
  exact edist_inf_inf_le _ _ _ _

/-! ### Separability -/

/-- If the measure algebra of `μ` is separable, then `μ` is separable. -/
theorem isSeparable_of_separableSpace [SeparableSpace (MeasureAlgebra μ)] : IsSeparable μ :=
  -- The class map `MeasuredSets μ → MeasureAlgebra μ` is open and inducing, so the
  -- pseudo-extended-metric space `MeasuredSets μ` and its subspace of sets of finite measure are
  -- separable.
  have : SeparableSpace (MeasuredSets μ) :=
    isOpenQuotientMap_mk.isOpenMap.separableSpace_of_isInducing
      isometry_mk.isUniformInducing.isInducing
  isSeparable_iff_separableSpace_measuredSets_measure_ne_top.2 inferInstance

/-- The measure algebra of a separable finite measure is separable. -/
instance [IsFiniteMeasure μ] [IsSeparable μ] : SeparableSpace (MeasureAlgebra μ) :=
  -- For finite `μ`, every class is the class of a set of finite measure, so the measure algebra
  -- is a continuous image of the separable space of measurable sets of finite measure, under the
  -- class map.
  have := isSeparable_iff_separableSpace_measuredSets_measure_ne_top.1 ‹IsSeparable μ›
  DenseRange.separableSpace
    (f := fun s : {s : MeasuredSets μ // μ s ≠ ∞} ↦ (mk s.val s.val.property : MeasureAlgebra μ))
    (Function.Surjective.denseRange fun a ↦
      ind (fun s hs ↦ ⟨⟨⟨s, hs⟩, MeasureTheory.measure_ne_top μ s⟩, rfl⟩) a)
    (isometry_mk.continuous.comp continuous_subtypeVal)

/-- A finite measure is separable exactly when its measure algebra is separable. -/
theorem isSeparable_iff_separableSpace [IsFiniteMeasure μ] :
    IsSeparable μ ↔ SeparableSpace (MeasureAlgebra μ) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isSeparable_of_separableSpace⟩

/-! ### Completion of the measure -/

-- `simp↓`: cancel an equivalence of measure algebras with its inverse before the equivalence is
-- evaluated on an explicit class, such as `mk s hs`, which would hide the cancellation.
attribute [simp↓] IsometryEquiv.symm_apply_apply OrderIso.symm_apply_apply

variable (μ) in
/-- Completing a measure does not change its measure algebra: the inclusion of measurable sets
induces an isometric equivalence of measure algebras, whose inverse sends a null measurable set to
the class of any measurable set agreeing with it almost everywhere. For finite `μ` the completion is
finite (`MeasureTheory.Measure.completion.isFiniteMeasure`), so both sides are metric spaces. -/
def completionIsometryEquiv : MeasureAlgebra μ ≃ᵢ MeasureAlgebra μ.completion where
  toEquiv := .ofBijective (SeparationQuotient.map (MeasuredSets.toCompletion (μ := μ)))
    ⟨MeasuredSets.isometry_map_toCompletion.injective, MeasuredSets.surjective_map_toCompletion⟩
  isometry_toFun := MeasuredSets.isometry_map_toCompletion

/-- The completion equivalence sends the class of a measurable set to its class for the
completed measure. -/
@[simp]
theorem completionIsometryEquiv_mk (s : Set α) (hs : MeasurableSet s) :
    completionIsometryEquiv μ (mk s hs) = mk (μ := μ.completion) s hs.nullMeasurableSet := by
  -- By definition, `completionIsometryEquiv μ` is the map of separation quotients induced by
  -- `MeasuredSets.toCompletion`.
  change SeparationQuotient.map MeasuredSets.toCompletion (mk s hs) = _
  rw [mk_def]
  exact (SeparationQuotient.map_mk MeasuredSets.isometry_toCompletion.uniformContinuous
    (⟨s, hs⟩ : MeasuredSets μ)).trans (mk_coe_eq (MeasuredSets.coe_toCompletion _))

/-- The inverse completion equivalence sends the class of a null measurable set to the class of
any measurable set agreeing with it almost everywhere. -/
theorem completionIsometryEquiv_symm_mk (s : Set (NullMeasurableSpace α μ)) (hs : MeasurableSet s)
    (t : Set α) (ht : MeasurableSet t) (hst : s =ᵐ[μ] t) :
    (completionIsometryEquiv μ).symm (mk s hs) = mk t ht := by
  rw [IsometryEquiv.symm_apply_eq, completionIsometryEquiv_mk]
  exact mk_eq_mk.2 (by rwa [Measure.ae_completion])

/-- The completion equivalence preserves and reflects the order. As a simp lemma it applies before
`completionIsometryEquiv_mk` rewrites the two classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_le_iff (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ a ≤ completionIsometryEquiv μ b ↔ a ≤ b := by
  induction a, b using ind₂ with | h s hs t ht => ?_
  rw [completionIsometryEquiv_mk, completionIsometryEquiv_mk]
  refine mk_le_mk.trans ?_
  rw [Measure.ae_completion, mk_le_mk]
  -- `NullMeasurableSpace α μ` is a type synonym of `α`, so the two sides are the same almost
  -- everywhere inclusion, stated for sets in `NullMeasurableSpace α μ` and for sets in `α`.
  rfl

variable (μ) in
/-- The completion equivalence `TauCeti.MeasureAlgebra.completionIsometryEquiv μ` as an order
isomorphism, which therefore preserves the Boolean operations and all existing suprema and
infima. -/
def completionOrderIso : MeasureAlgebra μ ≃o MeasureAlgebra μ.completion where
  toEquiv := (completionIsometryEquiv μ).toEquiv
  map_rel_iff' := completionIsometryEquiv_le_iff _ _

@[simp]
theorem completionOrderIso_apply (a : MeasureAlgebra μ) :
    completionOrderIso μ a = completionIsometryEquiv μ a := (rfl)

@[simp]
theorem completionOrderIso_symm_apply (a : MeasureAlgebra μ.completion) :
    (completionOrderIso μ).symm a = (completionIsometryEquiv μ).symm a := (rfl)

/-- The completion equivalence preserves unions. As a simp lemma it applies before `mk_sup_mk`
combines two explicit classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_sup (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ (a ⊔ b) =
      completionIsometryEquiv μ a ⊔ completionIsometryEquiv μ b :=
  map_sup (completionOrderIso μ) a b

/-- The completion equivalence preserves intersections. As a simp lemma it applies before
`mk_inf_mk` combines two explicit classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_inf (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ (a ⊓ b) =
      completionIsometryEquiv μ a ⊓ completionIsometryEquiv μ b :=
  map_inf (completionOrderIso μ) a b

/-- The completion equivalence preserves differences. As a simp lemma it applies before
`mk_sdiff_mk` combines two explicit classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_sdiff (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ (a \ b) =
      completionIsometryEquiv μ a \ completionIsometryEquiv μ b :=
  map_sdiff' (completionOrderIso μ) a b

/-- The completion equivalence preserves complements. As a simp lemma it applies before `compl_mk`
rewrites the complement of an explicit class. -/
@[simp, simp↓]
theorem completionIsometryEquiv_compl (a : MeasureAlgebra μ) :
    completionIsometryEquiv μ aᶜ = (completionIsometryEquiv μ a)ᶜ :=
  map_compl' (completionOrderIso μ) a

/-- The completion equivalence preserves symmetric differences. As a simp lemma it applies before
`mk_symmDiff_mk` combines two explicit classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symmDiff (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ (a ∆ b) =
      completionIsometryEquiv μ a ∆ completionIsometryEquiv μ b :=
  map_symmDiff' (completionOrderIso μ) a b

/-- The completion equivalence preserves implications. As a simp lemma it applies before
`mk_himp_mk` combines two explicit classes. -/
@[simp, simp↓]
theorem completionIsometryEquiv_himp (a b : MeasureAlgebra μ) :
    completionIsometryEquiv μ (a ⇨ b) =
      completionIsometryEquiv μ a ⇨ completionIsometryEquiv μ b :=
  map_himp (completionOrderIso μ) a b

@[simp]
theorem completionIsometryEquiv_bot : completionIsometryEquiv μ ⊥ = ⊥ :=
  map_bot (completionOrderIso μ)

@[simp]
theorem completionIsometryEquiv_top : completionIsometryEquiv μ ⊤ = ⊤ :=
  map_top (completionOrderIso μ)

/-- The completion equivalence preserves the measure of a class. As a simp lemma it applies before
`completionIsometryEquiv_mk` rewrites the class. -/
@[simp, simp↓]
theorem measure_completionIsometryEquiv (a : MeasureAlgebra μ) :
    (completionIsometryEquiv μ a).measure = a.measure := by
  induction a using ind with | h s hs => ?_
  rw [completionIsometryEquiv_mk, measure_mk, ← μ.completion_apply s]
  -- `measure_mk` for `μ.completion` is about sets in `NullMeasurableSpace α μ`, a type synonym of
  -- `α`, so it is applied as a term rather than by rewriting.
  exact measure_mk

/-- The inverse of the completion equivalence preserves and reflects the order. Like the following
lemmas about the inverse, it applies as a simp lemma before explicit classes are combined. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_le_iff (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm a ≤ (completionIsometryEquiv μ).symm b ↔ a ≤ b :=
  (completionOrderIso μ).symm.le_iff_le

/-- The inverse of the completion equivalence preserves unions. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_sup (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm (a ⊔ b) =
      (completionIsometryEquiv μ).symm a ⊔ (completionIsometryEquiv μ).symm b :=
  map_sup (completionOrderIso μ).symm a b

/-- The inverse of the completion equivalence preserves intersections. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_inf (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm (a ⊓ b) =
      (completionIsometryEquiv μ).symm a ⊓ (completionIsometryEquiv μ).symm b :=
  map_inf (completionOrderIso μ).symm a b

/-- The inverse of the completion equivalence preserves differences. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_sdiff (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm (a \ b) =
      (completionIsometryEquiv μ).symm a \ (completionIsometryEquiv μ).symm b :=
  map_sdiff' (completionOrderIso μ).symm a b

/-- The inverse of the completion equivalence preserves complements. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_compl (a : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm aᶜ = ((completionIsometryEquiv μ).symm a)ᶜ :=
  map_compl' (completionOrderIso μ).symm a

/-- The inverse of the completion equivalence preserves symmetric differences. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_symmDiff (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm (a ∆ b) =
      (completionIsometryEquiv μ).symm a ∆ (completionIsometryEquiv μ).symm b :=
  map_symmDiff' (completionOrderIso μ).symm a b

/-- The inverse of the completion equivalence preserves implications. -/
@[simp, simp↓]
theorem completionIsometryEquiv_symm_himp (a b : MeasureAlgebra μ.completion) :
    (completionIsometryEquiv μ).symm (a ⇨ b) =
      (completionIsometryEquiv μ).symm a ⇨ (completionIsometryEquiv μ).symm b :=
  map_himp (completionOrderIso μ).symm a b

@[simp]
theorem completionIsometryEquiv_symm_bot : (completionIsometryEquiv μ).symm ⊥ = ⊥ :=
  map_bot (completionOrderIso μ).symm

@[simp]
theorem completionIsometryEquiv_symm_top : (completionIsometryEquiv μ).symm ⊤ = ⊤ :=
  map_top (completionOrderIso μ).symm

/-- The inverse of the completion equivalence preserves the measure of a class. -/
@[simp, simp↓]
theorem measure_completionIsometryEquiv_symm (a : MeasureAlgebra μ.completion) :
    ((completionIsometryEquiv μ).symm a).measure = a.measure := by
  rw [← measure_completionIsometryEquiv, IsometryEquiv.apply_symm_apply]

end MeasureAlgebra

end TauCeti
