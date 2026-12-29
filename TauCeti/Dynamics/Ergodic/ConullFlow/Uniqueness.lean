/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Uniqueness of a flow defined almost everywhere up to null sets

Let `μ` be an s-finite measure on a measurable space `X` such that the diagonal of `X × X` is
measurable, for instance a standard Borel space. Let `Φ` and `Ψ` be conull flows on `(X, μ)` whose
time-`t` maps agree almost everywhere for each `t`, the exceptional set depending on `t`. For
instance `Φ` and `Ψ` may both realize the same family of maps
(`TauCeti.exists_conullFlow_realization`). Then, after restriction to invariant measurable conull
sets `s` and `s'`, the flows are conjugate by a measurable equivalence `θ : s ≃ᵐ s'` with `θ x = x`
for almost every `x` (`TauCeti.ConullFlow.exists_measurableEquiv_of_forall_ae_eq`). Here `θ x` is
the unique point `y` of the carrier of `Ψ` such that `Φ v x = Ψ v y` for almost every `v`.

In general `θ` is not the identity on any invariant conull set: the two flows may differ at some
time along every orbit. An example is the flow on `ℝ` of
`TauCeti.exists_conullFlow_ae_eq_translation_forall_exists_ne`, in
`TauCeti.Examples.Dynamics.Ergodic.ConullFlow`, which realizes translation.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

namespace ConullFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The points `x` and `y` have the same trajectory almost everywhere, for the flows `Φ` and `Ψ`. -/
private def SameOrbit (Φ Ψ : ConullFlow μ) (x y : X) : Prop :=
  ∀ᵐ v : ℝ, Φ.timeMap v x = Ψ.timeMap v y

private theorem SameOrbit.symm {Φ Ψ : ConullFlow μ} {x y : X} (h : SameOrbit Φ Ψ x y) :
    SameOrbit Ψ Φ y x :=
  h.mono fun _ ↦ Eq.symm

/-- Trajectories that agree almost everywhere still do so after a translation of time. -/
private theorem SameOrbit.timeMap {Φ Ψ : ConullFlow μ} {x y : X} (h : SameOrbit Φ Ψ x y) (t : ℝ) :
    SameOrbit Φ Ψ (Φ.timeMap t x) (Ψ.timeMap t y) := by
  filter_upwards [(measurePreserving_add_right volume t).quasiMeasurePreserving.ae h] with v hv
  rwa [← timeMap_add_apply, ← timeMap_add_apply]

/-- A trajectory determines its initial point. -/
private theorem SameOrbit.ae_eq {Φ Ψ : ConullFlow μ} {x y : X} (h : SameOrbit Φ Ψ x y) :
    ∀ᵐ v : ℝ, Ψ.timeMap (-v) (Φ.timeMap v x) = y :=
  h.mono fun v hv ↦ by rw [hv, timeMap_neg_timeMap]

private theorem SameOrbit.right_unique {Φ Ψ : ConullFlow μ} {x y y' : X}
    (h : SameOrbit Φ Ψ x y) (h' : SameOrbit Φ Ψ x y') : y = y' := by
  obtain ⟨v, hv, hv'⟩ := (h.ae_eq.and h'.ae_eq).exists
  rw [← hv, hv']

/-- The points of the carrier of `Φ` whose trajectory agrees almost everywhere with a trajectory in
the carrier of `Ψ`. -/
private def matched (Φ Ψ : ConullFlow μ) : Set X :=
  {x ∈ Φ.carrier | ∃ y ∈ Ψ.carrier, SameOrbit Φ Ψ x y}

/-- The initial point of the trajectory of `Ψ` that agrees almost everywhere with the trajectory of
`x` for `Φ`. -/
private noncomputable def matchingPoint (Φ Ψ : ConullFlow μ) (x : matched Φ Ψ) : X :=
  x.property.2.choose

private theorem matchingPoint_mem_carrier (Φ Ψ : ConullFlow μ) (x : matched Φ Ψ) :
    matchingPoint Φ Ψ x ∈ Ψ.carrier :=
  x.property.2.choose_spec.1

private theorem sameOrbit_matchingPoint (Φ Ψ : ConullFlow μ) (x : matched Φ Ψ) :
    SameOrbit Φ Ψ x (matchingPoint Φ Ψ x) :=
  x.property.2.choose_spec.2

private theorem mapsTo_timeMap_matched (Φ Ψ : ConullFlow μ) (t : ℝ) :
    MapsTo (Φ.timeMap t) (matched Φ Ψ) (matched Φ Ψ) := fun _ ⟨hx, y, hy, h⟩ ↦
  ⟨Φ.mapsTo_timeMap t hx, Ψ.timeMap t y, Ψ.mapsTo_timeMap t hy, h.timeMap t⟩

private theorem measurable_timeMap_neg_timeMap (Φ Ψ : ConullFlow μ) :
    Measurable fun p : X × ℝ ↦ Ψ.timeMap (-p.2) (Φ.timeMap p.2 p.1) :=
  Ψ.measurable_uncurry_timeMap.comp (measurable_snd.neg.prodMk
    (Φ.measurable_uncurry_timeMap.comp measurable_swap))

private theorem measurable_matchingPoint (Φ Ψ : ConullFlow μ) :
    Measurable (matchingPoint Φ Ψ) := fun A hA ↦ by
  -- `θ x ∈ A` exactly when `Ψ (-v) (Φ v x) ∈ A` for almost every `v`.
  have h : matchingPoint Φ Ψ ⁻¹' A = (↑) ⁻¹'
      {x : X | ∀ᵐ v : ℝ, Ψ.timeMap (-v) (Φ.timeMap v x) ∈ A} := by
    ext x
    have hx := (sameOrbit_matchingPoint Φ Ψ x).ae_eq
    refine ⟨fun hxA ↦ hx.mono fun v hv ↦ hv ▸ hxA, fun hxA ↦ ?_⟩
    obtain ⟨v, hv, hvA⟩ := (hx.and hxA).exists
    exact mem_preimage.2 (hv ▸ hvA)
  rw [h]
  exact measurable_subtypeVal
    (measurableSet_setOfPred_ae (measurable_timeMap_neg_timeMap Φ Ψ hA))

private theorem measurableSet_matched [MeasurableEq X] (Φ Ψ : ConullFlow μ) :
    MeasurableSet (matched Φ Ψ) := by
  -- `x` is matched when `Ψ (-u) (Φ u x)` is, for almost every `u`, a point `y` of the carrier of
  -- `Ψ` whose trajectory agrees with the trajectory of `x`.
  have h : matched Φ Ψ = Φ.carrier ∩ {x | ∀ᵐ u : ℝ, Ψ.timeMap (-u) (Φ.timeMap u x) ∈ Ψ.carrier} ∩
      {x | ∀ᵐ u : ℝ, SameOrbit Φ Ψ x (Ψ.timeMap (-u) (Φ.timeMap u x))} := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨⟨hx, hxy.ae_eq.mono fun u hu ↦ hu ▸ hy⟩, hxy.ae_eq.mono fun u hu ↦ hu ▸ hxy⟩
    · rintro ⟨⟨hx, h₁⟩, h₂⟩
      obtain ⟨u, hu₁, hu₂⟩ := (h₁.and (mem_ofPred_eq ▸ h₂)).exists
      exact ⟨hx, _, hu₁, hu₂⟩
  rw [h]
  have hm := measurable_timeMap_neg_timeMap Φ Ψ
  refine (Φ.measurableSet_carrier.inter (measurableSet_setOfPred_ae
    (hm Ψ.measurableSet_carrier))).inter (measurableSet_setOfPred_ae
      (P := fun x u ↦ SameOrbit Φ Ψ x (Ψ.timeMap (-u) (Φ.timeMap u x))) ?_)
  exact measurableSet_setOfPred_ae (α := X × ℝ) (measurableSet_eq_fun
    (Φ.measurable_uncurry_timeMap.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    (Ψ.measurable_uncurry_timeMap.comp (measurable_snd.prodMk (hm.comp measurable_fst))))

/-- The matching of trajectories, as a measurable equivalence. -/
private noncomputable def matchingEquiv (Φ Ψ : ConullFlow μ) : matched Φ Ψ ≃ᵐ matched Ψ Φ where
  toFun x := ⟨matchingPoint Φ Ψ x, matchingPoint_mem_carrier Φ Ψ x, x, x.property.1,
    (sameOrbit_matchingPoint Φ Ψ x).symm⟩
  invFun y := ⟨matchingPoint Ψ Φ y, matchingPoint_mem_carrier Ψ Φ y, y, y.property.1,
    (sameOrbit_matchingPoint Ψ Φ y).symm⟩
  left_inv x := Subtype.ext ((sameOrbit_matchingPoint Ψ Φ _).right_unique
    (sameOrbit_matchingPoint Φ Ψ x).symm)
  right_inv y := Subtype.ext ((sameOrbit_matchingPoint Φ Ψ _).right_unique
    (sameOrbit_matchingPoint Ψ Φ y).symm)
  measurable_toFun := (measurable_matchingPoint Φ Ψ).subtype_mk
  measurable_invFun := (measurable_matchingPoint Ψ Φ).subtype_mk

/-- **Uniqueness of flows defined almost everywhere.** Let `μ` be s-finite and let the diagonal of
`X × X` be measurable, for instance `X` standard Borel. If the time-`t` maps of two conull flows on
`(X, μ)` agree almost everywhere for each `t`, then the flows have invariant measurable conull sets
`s` and `s'` in their carriers, and there is a measurable equivalence `θ : s ≃ᵐ s'` which fixes
almost every point and intertwines the two flows. -/
theorem exists_measurableEquiv_of_forall_ae_eq [MeasurableEq X] [SFinite μ] {Φ Ψ : ConullFlow μ}
    (h : ∀ t, Φ.timeMap t =ᵐ[μ] Ψ.timeMap t) :
    ∃ (s s' : Set X) (θ : s ≃ᵐ s') (hs : ∀ t, MapsTo (Φ.timeMap t) s s),
      MeasurableSet s ∧ MeasurableSet s' ∧ μ sᶜ = 0 ∧ μ s'ᶜ = 0 ∧
      s ⊆ Φ.carrier ∧ s' ⊆ Ψ.carrier ∧ (∀ t, MapsTo (Ψ.timeMap t) s' s') ∧
      (∀ᵐ x ∂μ, ∀ hx : x ∈ s, (θ ⟨x, hx⟩ : X) = x) ∧
      ∀ t (x : s), (θ ⟨Φ.timeMap t x, hs t x.property⟩ : X) = Ψ.timeMap t (θ x) := by
  have hm : MeasurableSet {p : X × ℝ | Φ.timeMap p.2 p.1 = Ψ.timeMap p.2 p.1} :=
    measurableSet_eq_fun (Φ.measurable_uncurry_timeMap.comp measurable_swap)
      (Ψ.measurable_uncurry_timeMap.comp measurable_swap)
  have hself : ∀ᵐ x ∂μ, SameOrbit Φ Ψ x x := (Measure.ae_ae_comm hm).2 (ae_of_all _ h)
  refine ⟨matched Φ Ψ, matched Ψ Φ, matchingEquiv Φ Ψ, mapsTo_timeMap_matched Φ Ψ,
    measurableSet_matched Φ Ψ, measurableSet_matched Ψ Φ, mem_ae_iff.1 ?_, mem_ae_iff.1 ?_,
    fun _ hx ↦ hx.1, fun _ hx ↦ hx.1, mapsTo_timeMap_matched Ψ Φ, ?_, fun t x ↦ ?_⟩
  · filter_upwards [hself, Φ.ae_mem_carrier, Ψ.ae_mem_carrier] with x hx hΦ hΨ
      using ⟨hΦ, x, hΨ, hx⟩
  · filter_upwards [hself, Φ.ae_mem_carrier, Ψ.ae_mem_carrier] with x hx hΦ hΨ
      using ⟨hΨ, x, hΦ, hx.symm⟩
  · filter_upwards [hself] with x hx hxs
      using (sameOrbit_matchingPoint Φ Ψ ⟨x, hxs⟩).right_unique hx
  · exact (sameOrbit_matchingPoint Φ Ψ _).right_unique
      ((sameOrbit_matchingPoint Φ Ψ x).timeMap t)

end ConullFlow

end TauCeti
