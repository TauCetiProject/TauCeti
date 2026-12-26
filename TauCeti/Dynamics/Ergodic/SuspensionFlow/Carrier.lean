/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Factor
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.Dynamics.Ergodic.IsomorphicModNull
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# The suspension flow over the carrier of an almost everywhere positive roof

Let `T` be an automorphism of `(X, μ)` preserving the measure `μ` and let `r : X → ℝ` be a
measurable roof which is positive almost everywhere. The set `TauCeti.suspensionCarrier T r` of
points along whose orbit the roof is positive and at which its Birkhoff sums diverge in both time
directions is measurable and `T`-invariant. It is conull when `T` is conservative and
its inverse is nonsingular (`TauCeti.ae_mem_suspensionCarrier_of_conservative`), in particular when
`μ` is finite (`TauCeti.ae_mem_suspensionCarrier`): almost every point returns infinitely often to
one of the sets `{r ≥ 1 / (n + 1)}`, by Poincaré recurrence for `T` and for its inverse. No lower
bound on the roof is needed.

Over the carrier the suspension flow is defined at every point. This gives the *suspension flow* of
`T` under `r` in general, a measurable action of `ℝ` on `TauCeti.CarrierSuspensionSpace T hr` with
its normalised measure `TauCeti.carrierSuspensionProbability T hr μ`. If the carrier is conull,
for instance if `μ` is finite, and the roof is integrable over the nonzero s-finite measure `μ`,
then this is an invariant probability measure, ergodic if and only if `T` is ergodic for `μ`.

The flow does not depend, up to isomorphism mod null sets, on the carrier or on the values of the
roof on a null set.

## Main definitions

* `TauCeti.suspensionCarrier T r`: the invariant set where the construction applies.
* `TauCeti.suspensionCarrierEquiv T r`: the restriction of `T` to it.
* `TauCeti.CarrierSuspensionSpace T hr`, `TauCeti.carrierSuspensionProbability T hr μ`: the
  suspension of this restriction, with its normalised measure.

## Main results

* `TauCeti.ae_mem_suspensionCarrier_of_conservative`, `TauCeti.ae_mem_suspensionCarrier`: the
  carrier is conull.
* `TauCeti.isProbabilityMeasure_carrierSuspensionProbability`,
  `TauCeti.vaddInvariantMeasure_carrierSuspensionProbability`: the flow preserves a probability
  measure.
* `TauCeti.ergodicVAdd_carrierSuspensionProbability_iff`: the flow is ergodic if and only if `T` is.
* `TauCeti.ergodicVAdd_carrierSuspensionProbability_iff_of_ae_mem`: the same for an s-finite measure
  and a roof whose carrier is conull.
* `TauCeti.isIsomorphicModNullVAdd_carrierSuspensionProbability_of_ae_eq`: independence of the roof
  up to null sets.
* `TauCeti.isIsomorphicModNullVAdd_suspensionProbability_carrierSuspensionProbability`: a roof
  satisfying the hypotheses at every point, for instance one bounded below by a positive constant,
  gives the same flow over the whole base.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Definition 1.20.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {r r' : X → ℝ} {μ : Measure X}

/-- The points along whose `T`-orbit the roof `r` is positive, and at which its Birkhoff sums
diverge in both time directions. -/
def suspensionCarrier (T : X ≃ᵐ X) (r : X → ℝ) : Set X :=
  {x | (∀ n : ℤ, 0 < r ((T.toEquiv ^ n) x)) ∧
    Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atTop atTop ∧
    Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atBot atBot}

theorem mem_suspensionCarrier_iff {x : X} : x ∈ suspensionCarrier T r ↔
    (∀ n : ℤ, 0 < r ((T.toEquiv ^ n) x)) ∧
      Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atTop atTop ∧
      Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atBot atBot :=
  Iff.rfl

/-- The carrier of a suspension is measurable. -/
theorem measurableSet_suspensionCarrier (T : X ≃ᵐ X) (hr : Measurable r) :
    MeasurableSet (suspensionCarrier T r) := by
  have hS : suspensionCarrier T r = (⋂ n : ℤ, {x | 0 < r ((T.toEquiv ^ n) x)}) ∩
      ({x | Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atTop atTop} ∩
        {x | Tendsto (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) atBot atBot}) := by
    ext x
    simp only [mem_suspensionCarrier_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [hS]
  exact (MeasurableSet.iInter fun n ↦
    measurableSet_lt measurable_const (hr.comp (T.measurable_toEquiv_zpow n))).inter
      ((measurableSet_tendsto _ (measurable_birkhoffSumInt T hr)).inter
        (measurableSet_tendsto _ (measurable_birkhoffSumInt T hr)))

/-- The carrier of a suspension is invariant. -/
@[simp]
theorem apply_mem_suspensionCarrier_iff {x : X} :
    T x ∈ suspensionCarrier T r ↔ x ∈ suspensionCarrier T r := by
  have hz (n : ℤ) : (T.toEquiv ^ n) (T x) = (T.toEquiv ^ (n + 1)) x := by
    rw [Equiv.Perm.zpow_add_apply, zpow_one, MeasurableEquiv.coe_toEquiv]
  have hS : (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n (T x)) =
      OrderIso.addRight (-r x) ∘ (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) ∘
        (OrderIso.addRight (1 : ℤ)) := by
    ext n
    have := birkhoffSumInt_add_right_apply T.toEquiv r 1 n x
    rw [birkhoffSumInt_one_apply, zpow_one, MeasurableEquiv.coe_toEquiv, add_comm 1 n] at this
    simp only [comp_apply, OrderIso.addRight_apply, this]
    ring
  rw [mem_suspensionCarrier_iff, mem_suspensionCarrier_iff, hS]
  refine and_congr ⟨fun h n ↦ by simpa [hz] using h (n - 1), fun h n ↦ hz n ▸ h (n + 1)⟩
    (and_congr ?_ ?_)
  · rw [comp_def, OrderIso.tendsto_atTop_iff, ← tendsto_map'_iff, OrderIso.map_atTop]
  · rw [comp_def, OrderIso.tendsto_atBot_iff, ← tendsto_map'_iff, OrderIso.map_atBot]

/-- The carrier of a suspension is its own preimage. -/
@[simp]
theorem preimage_suspensionCarrier (T : X ≃ᵐ X) (r : X → ℝ) :
    T ⁻¹' suspensionCarrier T r = suspensionCarrier T r :=
  Set.ext fun _ ↦ apply_mem_suspensionCarrier_iff

/-- **The carrier of a suspension is conull**: if `T` is conservative, its inverse is nonsingular
and the roof is positive almost everywhere, then at almost every point the roof is positive along
the orbit and its Birkhoff sums diverge in both time directions. The measure may be infinite and
need not be invariant. -/
theorem ae_mem_suspensionCarrier_of_conservative (hc : Conservative T μ)
    (hT' : QuasiMeasurePreserving T.symm μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x) :
    ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r := by
  filter_upwards [ae_all_iff.2 fun n : ℤ ↦
      (hc.toQuasiMeasurePreserving.toEquiv_zpow hT' n).ae hpos,
    hc.ae_tendsto_birkhoffSum_atTop hr.aemeasurable hpos,
    hT'.ae ((hc.symm hT').ae_tendsto_birkhoffSum_atTop hr.aemeasurable hpos)] with x h₁ h₂ h₃
  refine mem_suspensionCarrier_iff.2 ⟨h₁, ?_, ?_⟩
  · rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
    simpa [comp_def] using h₂
  · rw [← map_neg_atTop, tendsto_map'_iff, ← Nat.map_cast_int_atTop, tendsto_map'_iff]
    have : (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r n x) ∘ Neg.neg ∘ ((↑) : ℕ → ℤ) =
        fun n ↦ -birkhoffSum T.symm r n (T.symm x) :=
      funext fun n ↦ by
        rw [comp_apply, comp_apply, birkhoffSumInt_neg_natCast_eq_inv, Equiv.Perm.inv_def,
          MeasurableEquiv.coe_toEquiv_symm]
    exact this ▸ tendsto_neg_atTop_atBot.comp h₃

/-- The carrier of a suspension is conull if `T` preserves a finite measure and the roof is positive
almost everywhere. -/
theorem ae_mem_suspensionCarrier [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x) : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r :=
  ae_mem_suspensionCarrier_of_conservative hT.conservative
    (hT.symm T).quasiMeasurePreserving hr hpos

/-- The restriction of `T` to the carrier of its suspension under `r`. -/
def suspensionCarrierEquiv (T : X ≃ᵐ X) (r : X → ℝ) :
    suspensionCarrier T r ≃ᵐ suspensionCarrier T r :=
  T.subtypePerm fun _ ↦ apply_mem_suspensionCarrier_iff

@[simp]
theorem coe_suspensionCarrierEquiv (x : suspensionCarrier T r) :
    (suspensionCarrierEquiv T r x : X) = T x :=
  T.coe_subtypePerm_apply _ x

@[simp]
theorem coe_suspensionCarrierEquiv_symm (x : suspensionCarrier T r) :
    ((suspensionCarrierEquiv T r).symm x : X) = T.symm x :=
  T.coe_subtypePerm_symm_apply _ x

/-- Over the carrier, the roof satisfies the hypotheses of the suspension construction at every
point. -/
theorem isSuspensionRoof_suspensionCarrierEquiv (T : X ≃ᵐ X) (hr : Measurable r) :
    IsSuspensionRoof (suspensionCarrierEquiv T r) (r ∘ Subtype.val) := by
  have hsemi : Semiconj Subtype.val (suspensionCarrierEquiv T r).toEquiv T.toEquiv :=
    coe_suspensionCarrierEquiv
  have hS (n : ℤ) (x : suspensionCarrier T r) :
      birkhoffSumInt (suspensionCarrierEquiv T r).toEquiv (r ∘ Subtype.val) n x =
        birkhoffSumInt T.toEquiv r n x :=
    hsemi.birkhoffSumInt_comp r n x
  have hmem (x : suspensionCarrier T r) := mem_suspensionCarrier_iff.1 x.property
  refine ⟨hr.comp measurable_subtypeVal, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [zpow_zero, Equiv.Perm.one_apply, comp_apply] using (hmem x).1 0
  · simpa only [hS] using (hmem x).2.1
  · simpa only [hS] using (hmem x).2.2

/-- The restriction of `T` to the carrier preserves the restricted measure. -/
theorem measurePreserving_suspensionCarrierEquiv (hT : MeasurePreserving T μ μ)
    (hr : Measurable r) :
    MeasurePreserving (suspensionCarrierEquiv T r) (μ.comap Subtype.val) (μ.comap Subtype.val) :=
  hT.subtypePerm (measurableSet_suspensionCarrier T hr) _

/-- If the carrier is conull, its inclusion is a factor map onto the original system. -/
theorem isFactorMap_subtypeVal_suspensionCarrier (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) :
    IsFactorMap (Subtype.val : suspensionCarrier T r → X) (suspensionCarrierEquiv T r) T
      (μ.comap Subtype.val) μ :=
  isFactorMap_subtypeVal_subtypePerm T (measurableSet_suspensionCarrier T hr) hae _

/-- If the carrier is conull, the restriction of `T` to it is ergodic if and only if `T` is. -/
theorem ergodic_suspensionCarrierEquiv_iff (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) :
    Ergodic (suspensionCarrierEquiv T r) (μ.comap Subtype.val) ↔ Ergodic T μ :=
  T.ergodic_subtypePerm_iff (measurableSet_suspensionCarrier T hr) hae _

/-! ### The suspension flow -/

/-- The suspension space of an automorphism `T` under a measurable roof `r`, built over the
invariant set `TauCeti.suspensionCarrier T r`. It carries the suspension flow as its action of
`ℝ`. -/
abbrev CarrierSuspensionSpace (T : X ≃ᵐ X) (hr : Measurable r) : Type _ :=
  SuspensionSpace (isSuspensionRoof_suspensionCarrierEquiv T hr)

/-- The normalised measure of the suspension of `T` under `r`: the restriction of `μ × Lebesgue` to
the space under the roof, divided by its total mass. -/
def carrierSuspensionProbability (T : X ≃ᵐ X) (hr : Measurable r) (μ : Measure X) :
    Measure (CarrierSuspensionSpace T hr) :=
  suspensionProbability _ (μ.comap Subtype.val)

theorem carrierSuspensionProbability_def (hr : Measurable r) :
    carrierSuspensionProbability T hr μ = suspensionProbability _ (μ.comap Subtype.val) := (rfl)

/-- For an integrable roof with conull carrier, the normalised suspension measure is `(∫ r dμ)⁻¹`
times the restriction of `μ × Lebesgue` to the space under the roof. -/
theorem carrierSuspensionProbability_eq (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hint : Integrable r μ) :
    carrierSuspensionProbability T hr μ =
      (ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ • suspensionMeasure _ (μ.comap Subtype.val) := by
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  rw [carrierSuspensionProbability_def,
    suspensionProbability_eq (hf.integrable_comp_of_integrable hint)]
  congr 3
  exact hf.integral_comp
    (.subtypeVal (measurableSet_suspensionCarrier T hr)) r

/-- For a nonzero measure and an integrable roof with conull carrier, the normalised suspension
measure is a probability measure. By `TauCeti.ae_mem_suspensionCarrier` the carrier is conull if the
measure is finite and invariant and the roof is positive almost everywhere. -/
theorem isProbabilityMeasure_carrierSuspensionProbability [NeZero μ] (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hint : Integrable r μ) :
    IsProbabilityMeasure (carrierSuspensionProbability T hr μ) := by
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  have := hf.neZero
  exact isProbabilityMeasure_suspensionProbability (hf.integrable_comp_of_integrable hint)

/-- If `T` preserves the s-finite measure `μ`, the suspension flow preserves the normalised
suspension measure. -/
theorem vaddInvariantMeasure_carrierSuspensionProbability [SFinite μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) :
    VAddInvariantMeasure ℝ (CarrierSuspensionSpace T hr) (carrierSuspensionProbability T hr μ) :=
  vaddInvariantMeasure_suspensionProbability _ (measurePreserving_suspensionCarrierEquiv hT hr)

/-- For an s-finite invariant measure and an integrable roof with conull carrier, the suspension
flow of `T` is ergodic if and only if `T` is. -/
theorem ergodicVAdd_carrierSuspensionProbability_iff_of_ae_mem [SFinite μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hint : Integrable r μ) :
    ErgodicVAdd ℝ (CarrierSuspensionSpace T hr) (carrierSuspensionProbability T hr μ) ↔
      Ergodic T μ := by
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  rw [← ergodic_suspensionCarrierEquiv_iff hr hae]
  exact ergodicVAdd_suspensionProbability_iff _ (measurePreserving_suspensionCarrierEquiv hT hr)
    (hf.integrable_comp_of_integrable hint)

/-- **The suspension flow of `T` under an integrable almost everywhere positive roof is ergodic if
and only if `T` is**, for a finite `T`-invariant measure. -/
theorem ergodicVAdd_carrierSuspensionProbability_iff [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hint : Integrable r μ) :
    ErgodicVAdd ℝ (CarrierSuspensionSpace T hr) (carrierSuspensionProbability T hr μ) ↔
      Ergodic T μ :=
  ergodicVAdd_carrierSuspensionProbability_iff_of_ae_mem hT hr (ae_mem_suspensionCarrier hT hr hpos)
    hint

/-! ### Independence of the realization -/

/-- If `T` and its inverse are nonsingular, the carrier of `r` is conull and `r' = r` almost
everywhere, then the carrier of `r'` is conull. -/
theorem ae_mem_suspensionCarrier_of_ae_eq (hT : QuasiMeasurePreserving T μ μ)
    (hT' : QuasiMeasurePreserving T.symm μ μ)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hrr' : r =ᵐ[μ] r') :
    ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r' := by
  filter_upwards [hae, ae_all_iff.2 fun n : ℤ ↦
    (hT.toEquiv_zpow hT' n).ae hrr'] with x hx hn
  have hS : (fun n : ℤ ↦ birkhoffSumInt T.toEquiv r' n x) =
      fun n ↦ birkhoffSumInt T.toEquiv r n x :=
    funext (birkhoffSumInt_congr _ _ fun n ↦ (hn n).symm)
  rw [mem_suspensionCarrier_iff] at hx ⊢
  rw [hS]
  exact ⟨fun n ↦ hn n ▸ hx.1 n, hx.2⟩

/-- **Independence of the roof up to null sets**: over a nonzero s-finite invariant measure, a roof
with conull carrier and a roof that agrees with it almost everywhere give suspension flows that are
isomorphic mod 0. -/
theorem isIsomorphicModNullVAdd_carrierSuspensionProbability_of_ae_eq [SFinite μ] [NeZero μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hr' : Measurable r')
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hrr' : r =ᵐ[μ] r') :
    IsIsomorphicModNullVAdd ℝ (carrierSuspensionProbability T hr μ)
      (carrierSuspensionProbability T hr' μ) := by
  have hf := isFactorMap_subtypeVal_suspensionCarrier hr hae
  exact isIsomorphicModNullVAdd_suspensionProbability <|
    isIsomorphicModNullVAdd_suspensionMeasure_of_measurableEmbedding (f := r') _ _
      (.subtypeVal (measurableSet_suspensionCarrier T hr))
      (.subtypeVal (measurableSet_suspensionCarrier T hr')) hf
      (isFactorMap_subtypeVal_suspensionCarrier hr'
        (ae_mem_suspensionCarrier_of_ae_eq hT.quasiMeasurePreserving
          (hT.symm T).quasiMeasurePreserving hae hrr'))
      (measurePreserving_suspensionCarrierEquiv hT hr)
      (hf.measurePreserving.quasiMeasurePreserving.ae hrr') .rfl

/-- **Comparison with the construction over the whole base**, for a nonzero s-finite invariant
measure: if the roof satisfies the hypotheses of the construction at every point, for instance if it
is bounded below by a positive constant (`TauCeti.isSuspensionRoof_of_le`), then the suspension flow
over the whole base is isomorphic mod 0 to the one over the carrier. -/
theorem isIsomorphicModNullVAdd_suspensionProbability_carrierSuspensionProbability [SFinite μ]
    [NeZero μ]
    (hT : MeasurePreserving T μ μ) (h : IsSuspensionRoof T r) :
    IsIsomorphicModNullVAdd ℝ (suspensionProbability h μ)
      (carrierSuspensionProbability T h.measurable μ) :=
  isIsomorphicModNullVAdd_suspensionProbability <|
    isIsomorphicModNullVAdd_suspensionMeasure_of_measurableEmbedding (f := r) _ _ .id
      (.subtypeVal (measurableSet_suspensionCarrier T h.measurable)) (.id T μ)
      (isFactorMap_subtypeVal_suspensionCarrier h.measurable (.of_forall fun x ↦
        mem_suspensionCarrier_iff.2 ⟨fun _ ↦ h.pos _, h.tendsto_atTop x, h.tendsto_atBot x⟩))
      hT .rfl .rfl

end TauCeti
