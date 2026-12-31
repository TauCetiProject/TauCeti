/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull

/-!
# Flows defined almost everywhere

Many measure-preserving flows, such as billiards, hard-sphere systems and flows with
singularities, are defined only off a null set. A *conull flow* `Φ : TauCeti.ConullFlow μ` on a
measure space `(X, μ)` is a measurable set `Φ.carrier` with null complement, carrying a jointly
measurable action of `ℝ` that preserves the restriction of `μ`.

Extending each time-`t` map by the identity off the carrier gives `Φ.timeMap t : X → X`. These maps
are jointly measurable in `(t, x)`, preserve `μ`, and satisfy the group law at every point of `X`.
So they form a measurable flow on all of `X`, `Φ.toAddAction`. If the carrier is nonempty, which is
automatic for `μ ≠ 0`, the extended flow is isomorphic mod 0 to the flow on the carrier.

Neither the σ-finiteness of `μ` nor regularity of the measurable space `X` is needed here.

## Main definitions

* `TauCeti.ConullFlow μ`: flows defined almost everywhere on `(X, μ)`.
* `TauCeti.ConullFlow.timeMap`: the time-`t` maps, extended by the identity.
* `TauCeti.ConullFlow.timeEquiv`: the time-`t` map as a measurable equivalence.
* `TauCeti.ConullFlow.toAddAction`: the extended flow, as an action of `ℝ` on `X`.
* `TauCeti.ConullFlow.ofFamily`: the conull flow of a jointly measurable family of
  measure-preserving maps of `X` that satisfies the group law on an invariant measurable conull set.
* `TauCeti.ConullFlow.ofMeasurableEquiv`: the conull flow on a measurable conull set `s` transported
  from a measurable flow on `Y` by a measure-preserving equivalence of `s` with `Y`.
* `TauCeti.ConullFlow.ofVAdd`: a measurable flow on `X`, as a conull flow with carrier `X`.
* `TauCeti.ConullFlow.restrict`: restriction to an invariant measurable conull set.

## Main results

* `TauCeti.ConullFlow.timeMap_zero`, `TauCeti.ConullFlow.timeMap_add`: the group law everywhere.
* `TauCeti.ConullFlow.measurable_uncurry_timeMap`: joint measurability.
* `TauCeti.ConullFlow.measurePreserving_timeMap`: the extended maps preserve `μ`.
* `TauCeti.ConullFlow.ext`: a conull flow is determined by its carrier and its time-`t` maps.
* `TauCeti.ConullFlow.isIsomorphismModNullVAdd_subtypeVal`: the inclusion of a nonempty carrier is
  an isomorphism mod 0 from the flow on the carrier to the extended flow.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A *conull flow* on `(X, μ)`: a measurable set with null complement, carrying a jointly
measurable action of `ℝ` that preserves the restriction of `μ` to it. -/
structure ConullFlow (μ : Measure X) where
  /-- The set on which the flow is defined. -/
  carrier : Set X
  /-- The carrier is measurable. -/
  measurableSet_carrier : MeasurableSet carrier
  /-- The carrier is conull. -/
  measure_compl_carrier : μ carrierᶜ = 0
  /-- The flow on the carrier. -/
  addAction : AddAction ℝ carrier
  /-- The flow is jointly measurable. -/
  measurableVAdd₂ : MeasurableVAdd₂ ℝ carrier
  /-- The flow preserves the restriction of `μ` to the carrier. -/
  vaddInvariantMeasure : VAddInvariantMeasure ℝ carrier (μ.comap ((↑) : carrier → X))

namespace ConullFlow

attribute [instance] addAction measurableVAdd₂ vaddInvariantMeasure

variable (Φ Ψ : ConullFlow μ)

/-- Almost every point lies in the carrier. -/
theorem ae_mem_carrier : ∀ᵐ x ∂μ, x ∈ Φ.carrier :=
  mem_ae_iff.2 Φ.measure_compl_carrier

/-- The carrier of a conull flow for a nonzero measure is nonempty. -/
instance nonempty_carrier [NeZero μ] : Nonempty Φ.carrier :=
  nonempty_subtype.2 Φ.ae_mem_carrier.exists

/-! ### The time-`t` maps -/

open scoped Classical in
/-- The time-`t` map of a conull flow, extended by the identity off the carrier. -/
noncomputable def timeMap (t : ℝ) (x : X) : X :=
  if hx : x ∈ Φ.carrier then ((t +ᵥ (⟨x, hx⟩ : Φ.carrier) : Φ.carrier) : X) else x

variable {Φ} in
/-- On the carrier the time-`t` map is given by the flow. -/
theorem timeMap_of_mem (t : ℝ) {x : X} (hx : x ∈ Φ.carrier) :
    Φ.timeMap t x = (t +ᵥ (⟨x, hx⟩ : Φ.carrier) : Φ.carrier) :=
  dite_eq_left hx

variable {Φ} in
/-- Off the carrier the time-`t` map is the identity. -/
theorem timeMap_of_notMem (t : ℝ) {x : X} (hx : x ∉ Φ.carrier) : Φ.timeMap t x = x :=
  dite_eq_right hx

/-- On the carrier the time-`t` map is given by the flow. -/
@[simp]
theorem timeMap_coe (t : ℝ) (x : Φ.carrier) : Φ.timeMap t x = (t +ᵥ x : Φ.carrier) :=
  timeMap_of_mem t x.property

/-- The carrier and its complement are invariant under the time-`t` maps. -/
@[simp]
theorem timeMap_mem_carrier_iff {t : ℝ} {x : X} : Φ.timeMap t x ∈ Φ.carrier ↔ x ∈ Φ.carrier := by
  by_cases hx : x ∈ Φ.carrier
  · simp only [timeMap_of_mem t hx, Subtype.coe_prop, hx]
  · rw [timeMap_of_notMem t hx]

/-- The time-`t` maps preserve the carrier. -/
theorem mapsTo_timeMap (t : ℝ) : MapsTo (Φ.timeMap t) Φ.carrier Φ.carrier :=
  fun _ ↦ Φ.timeMap_mem_carrier_iff.2

/-- The time-`0` map is the identity, at every point. -/
@[simp]
theorem timeMap_zero : Φ.timeMap 0 = id := by
  ext x
  by_cases hx : x ∈ Φ.carrier
  · rw [timeMap_of_mem 0 hx, zero_vadd, id]
  · rw [timeMap_of_notMem 0 hx, id]

/-- The group law holds at every point. -/
theorem timeMap_add_apply (s t : ℝ) (x : X) :
    Φ.timeMap (s + t) x = Φ.timeMap s (Φ.timeMap t x) := by
  by_cases hx : x ∈ Φ.carrier
  · rw [timeMap_of_mem _ hx, timeMap_of_mem t hx, timeMap_coe, add_vadd]
  · rw [timeMap_of_notMem _ hx, timeMap_of_notMem t hx, timeMap_of_notMem s hx]

/-- The group law holds at every point. -/
theorem timeMap_add (s t : ℝ) : Φ.timeMap (s + t) = Φ.timeMap s ∘ Φ.timeMap t :=
  funext (Φ.timeMap_add_apply s t)

/-- The time-`(-t)` map is a left inverse of the time-`t` map. -/
@[simp]
theorem timeMap_neg_timeMap (t : ℝ) (x : X) : Φ.timeMap (-t) (Φ.timeMap t x) = x := by
  rw [← timeMap_add_apply, neg_add_cancel, timeMap_zero, id]

/-- The time-`(-t)` map is a right inverse of the time-`t` map. -/
@[simp]
theorem timeMap_timeMap_neg (t : ℝ) (x : X) : Φ.timeMap t (Φ.timeMap (-t) x) = x := by
  rw [← timeMap_add_apply, add_neg_cancel, timeMap_zero, id]

/-- The time-`t` maps of a conull flow, extended by the identity, are jointly measurable. -/
theorem measurable_uncurry_timeMap : Measurable (uncurry Φ.timeMap) := by
  classical
  have hs : MeasurableSet {p : ℝ × X | p.2 ∈ Φ.carrier} := measurable_snd Φ.measurableSet_carrier
  have hf : Measurable fun p : {p : ℝ × X | p.2 ∈ Φ.carrier} ↦
      ((p.val.1 +ᵥ (⟨p.val.2, p.property⟩ : Φ.carrier) : Φ.carrier) : X) :=
    measurable_subtypeVal.comp ((measurable_fst.comp measurable_subtypeVal).vadd
      ((measurable_snd.comp measurable_subtypeVal).subtype_mk))
  exact hf.dite (g := fun p ↦ p.val.2) (measurable_snd.comp measurable_subtypeVal) hs

/-- The time-`t` maps are measurable. -/
@[fun_prop]
theorem measurable_timeMap (t : ℝ) : Measurable (Φ.timeMap t) :=
  Φ.measurable_uncurry_timeMap.comp measurable_prodMk_left

/-- The time-`t` maps, extended by the identity, preserve `μ`. -/
theorem measurePreserving_timeMap (t : ℝ) : MeasurePreserving (Φ.timeMap t) μ μ := by
  have hext : Φ.timeMap t =
      extend ((↑) : Φ.carrier → X) (fun x ↦ ((t +ᵥ x : Φ.carrier) : X)) id := by
    ext x
    by_cases hx : x ∈ Φ.carrier
    · lift x to Φ.carrier using hx
      rw [timeMap_coe, Subtype.val_injective.extend_apply]
    · rw [timeMap_of_notMem t hx, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property), id]
  rw [hext]
  exact (measurePreserving_vadd t _).extend_subtypeVal Φ.measurableSet_carrier
    Φ.measurableSet_carrier Φ.measure_compl_carrier Φ.measure_compl_carrier measurable_id

/-- The time-`t` map of a conull flow, extended by the identity, as a measurable equivalence with
inverse the time-`(-t)` map. -/
noncomputable def timeEquiv (t : ℝ) : X ≃ᵐ X where
  toFun := Φ.timeMap t
  invFun := Φ.timeMap (-t)
  left_inv := Φ.timeMap_neg_timeMap t
  right_inv := Φ.timeMap_timeMap_neg t
  measurable_toFun := Φ.measurable_timeMap t
  measurable_invFun := Φ.measurable_timeMap (-t)

@[simp]
theorem coe_timeEquiv (t : ℝ) : ⇑(Φ.timeEquiv t) = Φ.timeMap t :=
  (rfl)

@[simp]
theorem coe_timeEquiv_symm (t : ℝ) : ⇑(Φ.timeEquiv t).symm = Φ.timeMap (-t) :=
  (rfl)

variable {Φ Ψ} in
/-- A conull flow is determined by its carrier and its time-`t` maps. -/
@[ext]
theorem ext (hc : Φ.carrier = Ψ.carrier) (h : ∀ t x, Φ.timeMap t x = Ψ.timeMap t x) : Φ = Ψ := by
  obtain ⟨s, hs, h0, aΦ, _, _⟩ := Φ
  obtain ⟨s', hs', h0', aΨ, _, _⟩ := Ψ
  obtain rfl : s = s' := hc
  have : aΦ = aΨ := by
    refine AddAction.ext (funext₂ fun t x ↦ Subtype.ext ?_)
    have hx := h t x
    rw [timeMap_of_mem (Φ := ⟨s, hs, h0, aΦ, _, _⟩) t x.property,
      timeMap_of_mem (Φ := ⟨s, hs', h0', aΨ, _, _⟩) t x.property] at hx
    exact hx
  subst this
  rfl

/-! ### The extended flow -/

/-- The flow on all of `X` obtained from a conull flow by fixing the points off the carrier. This is
not an instance, since `X` may carry several conull flows. -/
@[implicit_reducible]
noncomputable def toAddAction : AddAction ℝ X where
  vadd := Φ.timeMap
  zero_vadd x := congrFun Φ.timeMap_zero x
  add_vadd := Φ.timeMap_add_apply

/-- The action of the extended flow is given by the time-`t` maps. -/
@[simp]
theorem toAddAction_vadd (t : ℝ) (x : X) :
    letI := Φ.toAddAction
    t +ᵥ x = Φ.timeMap t x :=
  (rfl)

/-- The extended flow is jointly measurable. -/
theorem measurableVAdd₂_toAddAction :
    letI := Φ.toAddAction
    MeasurableVAdd₂ ℝ X :=
  letI := Φ.toAddAction
  ⟨Φ.measurable_uncurry_timeMap⟩

/-- The extended flow preserves `μ`. -/
theorem vaddInvariantMeasure_toAddAction :
    letI := Φ.toAddAction
    VAddInvariantMeasure ℝ X μ :=
  letI := Φ.toAddAction
  ⟨fun t _ hs ↦ (Φ.measurePreserving_timeMap t).measure_preimage hs.nullMeasurableSet⟩

/-- The inclusion of a nonempty carrier is an isomorphism mod 0 from the flow on the carrier to the
extended flow. -/
theorem isIsomorphismModNullVAdd_subtypeVal [Nonempty Φ.carrier] :
    letI := Φ.toAddAction
    IsIsomorphismModNullVAdd ℝ ((↑) : Φ.carrier → X)
      (MeasurableEmbedding.subtypeVal Φ.measurableSet_carrier).invFun (μ.comap (↑)) μ := by
  let := Φ.toAddAction
  have he := MeasurableEmbedding.subtypeVal Φ.measurableSet_carrier
  refine .of_invOn (X₀ := univ) (Y₀ := Φ.carrier) ⟨measurable_subtypeVal,
    Measure.map_comap_subtype_coe_eq_self μ Φ.measurableSet_carrier Φ.measure_compl_carrier⟩
    he.measurable_invFun (by simp) Φ.measure_compl_carrier (fun _ ↦ mapsTo_univ _ _)
    ⟨fun x _ ↦ he.leftInverse_invFun x, fun x hx ↦ ?_⟩ fun t x _ ↦ (Φ.timeMap_coe t x).symm
  exact congrArg Subtype.val (he.leftInverse_invFun ⟨x, hx⟩)

/-- The flow on a nonempty carrier is isomorphic mod 0 to the extended flow. -/
theorem isIsomorphicModNullVAdd_toAddAction [Nonempty Φ.carrier] :
    letI := Φ.toAddAction
    IsIsomorphicModNullVAdd ℝ (μ.comap ((↑) : Φ.carrier → X)) μ :=
  letI := Φ.toAddAction
  Φ.isIsomorphismModNullVAdd_subtypeVal.isIsomorphicModNullVAdd

/-! ### Constructions -/

section OfFamily

variable (s : Set X) (hs : MeasurableSet s) (h0 : μ sᶜ = 0) (T : ℝ → X → X)
  (hT : Measurable (uncurry T)) (hTμ : ∀ t, MeasurePreserving (T t) μ μ)
  (hTs : ∀ t, MapsTo (T t) s s) (hzero : ∀ x ∈ s, T 0 x = x)
  (hadd : ∀ a b, ∀ x ∈ s, T (a + b) x = T a (T b x))

/-- The conull flow of a jointly measurable family of measure-preserving maps `T t : X → X` that
satisfies the group law at the points of an invariant measurable conull set `s`. Its carrier is
`s`. -/
def ofFamily : ConullFlow μ :=
  letI : AddAction ℝ s :=
    { vadd := fun t ↦ (hTs t).restrict (T t) s s
      zero_vadd := fun x ↦ Subtype.ext (hzero x x.property)
      add_vadd := fun a b x ↦ Subtype.ext (hadd a b x x.property) }
  { carrier := s
    measurableSet_carrier := hs
    measure_compl_carrier := h0
    addAction := this
    measurableVAdd₂ := ⟨(hT.comp (measurable_fst.prodMk
      (measurable_subtypeVal.comp measurable_snd))).subtype_mk⟩
    vaddInvariantMeasure := ⟨fun t A hA ↦ by
      have hmap : MeasurePreserving (T t) ((μ.comap ((↑) : s → X)).map (↑))
          ((μ.comap ((↑) : s → X)).map (↑)) := by
        rw [Measure.map_comap_subtype_coe_eq_self μ hs h0]
        exact hTμ t
      -- The action on `s` is the restriction of the maps `T t`.
      have hcomm : ((↑) : s → X) ∘ (t +ᵥ ·) = T t ∘ (↑) := rfl
      exact (MeasurePreserving.of_comp_eq_comp measurable_subtypeVal (.subtypeVal hs) hmap
        hcomm).measure_preimage hA.nullMeasurableSet⟩ }

@[simp]
theorem carrier_ofFamily : (ofFamily s hs h0 T hT hTμ hTs hzero hadd).carrier = s :=
  (rfl)

/-- On its carrier, the conull flow of a family is given by the family. -/
theorem timeMap_ofFamily (t : ℝ) {x : X} (hx : x ∈ s) :
    (ofFamily s hs h0 T hT hTμ hTs hzero hadd).timeMap t x = T t x :=
  timeMap_of_mem (Φ := ofFamily s hs h0 T hT hTμ hTs hzero hadd) t hx

end OfFamily

section OfMeasurableEquiv

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [AddAction ℝ Y] [MeasurableVAdd₂ ℝ Y]
  [VAddInvariantMeasure ℝ Y ν] (s : Set X) (hs : MeasurableSet s) (h0 : μ sᶜ = 0) (e : s ≃ᵐ Y)
  (he : MeasurePreserving e (μ.comap (↑)) ν)

/-- The conull flow on `(X, μ)` with carrier `s` that corresponds to a measurable flow on `(Y, ν)`
under a measure-preserving measurable equivalence of `s` with `Y`. -/
def ofMeasurableEquiv : ConullFlow μ :=
  letI : AddAction ℝ s := e.toEquiv.addAction ℝ
  have hvadd (t : ℝ) (x : s) : t +ᵥ x = e.symm (t +ᵥ e x) := e.toEquiv.vadd_def t x
  { carrier := s
    measurableSet_carrier := hs
    measure_compl_carrier := h0
    addAction := this
    measurableVAdd₂ := ⟨by
      simp only [hvadd]
      exact e.symm.measurable.comp (measurable_fst.vadd (e.measurable.comp measurable_snd))⟩
    vaddInvariantMeasure := ⟨fun t _ hA ↦ by
      simp only [hvadd]
      exact ((he.symm e).comp ((measurePreserving_vadd t ν).comp he)).measure_preimage
        hA.nullMeasurableSet⟩ }

@[simp]
theorem carrier_ofMeasurableEquiv : (ofMeasurableEquiv s hs h0 e he).carrier = s :=
  (rfl)

/-- On its carrier, the transported flow is given by the flow on `Y`. -/
theorem timeMap_ofMeasurableEquiv (t : ℝ) {x : X} (hx : x ∈ s) :
    (ofMeasurableEquiv s hs h0 e he).timeMap t x = e.symm (t +ᵥ e ⟨x, hx⟩) :=
  (timeMap_of_mem (Φ := ofMeasurableEquiv s hs h0 e he) t hx).trans
    (congrArg Subtype.val (e.toEquiv.vadd_def t ⟨x, hx⟩))

end OfMeasurableEquiv

/-- A measurable flow on `X` preserving `μ`, as a conull flow whose carrier is all of `X`. -/
def ofVAdd (μ : Measure X) [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] :
    ConullFlow μ :=
  ofFamily univ .univ (by simp) (· +ᵥ ·) measurable_vadd (measurePreserving_vadd · μ)
    (fun _ ↦ mapsTo_univ _ _) (fun x _ ↦ zero_vadd ℝ x) fun a b x _ ↦ add_vadd a b x

section OfVAdd

variable [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]

@[simp]
theorem carrier_ofVAdd : (ofVAdd μ).carrier = univ :=
  carrier_ofFamily ..

@[simp]
theorem timeMap_ofVAdd (t : ℝ) (x : X) : (ofVAdd μ).timeMap t x = t +ᵥ x :=
  timeMap_ofFamily _ _ _ _ _ _ _ _ _ t (mem_univ x)

end OfVAdd

/-- The restriction of a conull flow to an invariant measurable conull set `s`. -/
noncomputable def restrict (s : Set X) (hs : MeasurableSet s) (h0 : μ sᶜ = 0)
    (hinv : ∀ t, MapsTo (Φ.timeMap t) s s) : ConullFlow μ :=
  ofFamily s hs h0 Φ.timeMap Φ.measurable_uncurry_timeMap Φ.measurePreserving_timeMap hinv
    (fun x _ ↦ congrFun Φ.timeMap_zero x) fun a b x _ ↦ Φ.timeMap_add_apply a b x

section Restrict

variable (s : Set X) (hs : MeasurableSet s) (h0 : μ sᶜ = 0) (hinv : ∀ t, MapsTo (Φ.timeMap t) s s)

@[simp]
theorem carrier_restrict : (Φ.restrict s hs h0 hinv).carrier = s :=
  carrier_ofFamily ..

/-- On its carrier, the restriction of a conull flow has the same time-`t` maps. -/
theorem timeMap_restrict (t : ℝ) {x : X} (hx : x ∈ s) :
    (Φ.restrict s hs h0 hinv).timeMap t x = Φ.timeMap t x :=
  timeMap_ofFamily _ _ _ _ _ _ _ _ _ t hx

/-- Restricting a conull flow to an invariant conull set changes its time-`t` maps only on null
sets. -/
theorem timeMap_restrict_ae_eq (t : ℝ) :
    (Φ.restrict s hs h0 hinv).timeMap t =ᵐ[μ] Φ.timeMap t := by
  filter_upwards [mem_ae_iff.2 h0] with x hx using Φ.timeMap_restrict s hs h0 hinv t hx

end Restrict

end ConullFlow

end TauCeti
