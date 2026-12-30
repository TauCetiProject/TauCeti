/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Return times and Kac's identity

For a map `T : X → X` and a set `A ⊆ X`, the positive return time
`TauCeti.positiveReturnTime T A x : ℕ∞` is the least `n ≥ 1` with `T^[n] x ∈ A`, and `∞` if there
is none. It is Mathlib's hitting time `Function.hittingAfter` of the orbit
`n ↦ T^[n] x` after time `1`, and it is measurable for measurable `T` and `A`.

For a measure-preserving equivalence, `TauCeti.lintegral_positiveReturnTime_eq_measure`
computes the extended integral of the return time over `A` as the measure of the set of points
whose backward orbit meets `A`. Kac's lemma itself, for ergodic maps that need not be invertible,
is `TauCeti.kac_return_time_integral` in `TauCeti.Dynamics.Ergodic.InducedMap.Kac`.

The proof of `TauCeti.lintegral_positiveReturnTime_eq_measure` works layer by layer:
`∫⁻ x in A, positiveReturnTime T A x ∂μ = ∑ k, μ (A ∩ {k < positiveReturnTime T A})`, and `T^[k]`
carries `A ∩ {k < positiveReturnTime T A}` onto the set `disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k`
of points whose last visit to `A` in backward time happened exactly `k` steps ago. These sets are
disjoint, and their union is `⋃ j, T.symm^[j] ⁻¹' A`.

## Main results

* `TauCeti.lt_positiveReturnTime_iff`: `k < positiveReturnTime T A x` iff `T^[i] x ∉ A` for
  `1 ≤ i ≤ k`.
* `TauCeti.positiveReturnTime_lt_minimalPeriod`: a periodic point outside `A` that comes to `A`
  does so in fewer steps than its minimal period.
* `Function.Semiconj.positiveReturnTime_apply`: return times under a semiconjugacy.
* `TauCeti.measurable_hittingAfter_iterate` and `TauCeti.measurable_positiveReturnTime`.
* `MeasureTheory.Conservative.ae_mem_imp_positiveReturnTime_ne_top`: Poincaré recurrence for
  return times.
* `TauCeti.lintegral_positiveReturnTime_eq_tsum`: the layer-cake formula for the return time.
* `TauCeti.lt_positiveReturnTime_inter_eq_preimage`: for `g ∘ f = id`, the set of points of `A`
  with return time under `f` greater than `k` is the preimage under `f^[k]` of the set of last
  backward visits under `g`.
* `TauCeti.lintegral_positiveReturnTime_eq_measure`: for a measure-preserving equivalence,
  `∫⁻ x in A, positiveReturnTime T A x ∂μ = μ (⋃ j, T.symm^[j] ⁻¹' A)`.

## References

* M. Hochman, *Notes on ergodic theory*, 5 July 2017, §3.3, Theorem 3.3.1 and proof, printed
  pp. 18–19.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The positive return time of `x` to `A` under `T`: the least `n ≥ 1` with `T^[n] x ∈ A`, and
`∞` if there is no such `n`. This is Mathlib's hitting time of the orbit process after time `1`
(`positiveReturnTime_eq_hittingAfter`). The type `ℕ∞` is by definition `WithTop ℕ`, the value
type of `hittingAfter`, and its order, `1`, `⊤` and casts from `ℕ` are definitionally those of
`WithTop ℕ`; the lemmas below use this to state the `hittingAfter` API in `ℕ∞`. -/
noncomputable def positiveReturnTime (T : X → X) (A : Set X) : X → ℕ∞ :=
  fun x ↦ Function.hittingAfter (fun n ↦ T^[n] x) A 1

/-- The positive return time is Mathlib's hitting time of the orbit process after time `1`. -/
theorem positiveReturnTime_eq_hittingAfter (T : X → X) (A : Set X) :
    positiveReturnTime T A = fun x ↦ Function.hittingAfter (fun n ↦ T^[n] x) A 1 :=
  (rfl)

/-- The return time is at most `k` exactly when the orbit visits `A` at some time in `[1, k]`. -/
theorem positiveReturnTime_le_iff {T : X → X} {A : Set X} {x : X} {k : ℕ} :
    positiveReturnTime T A x ≤ k ↔ ∃ i ∈ Icc 1 k, T^[i] x ∈ A := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_le_iff

/-- The return time is `≥ 1`: time `0` does not count as a return. -/
theorem one_le_positiveReturnTime (T : X → X) (A : Set X) (x : X) :
    1 ≤ positiveReturnTime T A x := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.start_le_hittingAfter _ A 1

/-- The return time is never `0`. -/
@[simp]
theorem positiveReturnTime_ne_zero (T : X → X) (A : Set X) (x : X) :
    positiveReturnTime T A x ≠ 0 :=
  (zero_lt_one.trans_le (one_le_positiveReturnTime T A x)).ne'

/-- A finite return time is positive. -/
theorem pos_of_positiveReturnTime_eq_coe {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (h : positiveReturnTime T A x = n) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 ↦ positiveReturnTime_ne_zero T A x (by rw [h, h0, Nat.cast_zero])

/-- The return time exceeds `k` exactly when the orbit avoids `A` at the times `1, …, k`. -/
theorem lt_positiveReturnTime_iff {T : X → X} {A : Set X} {x : X} {k : ℕ} :
    (k : ℕ∞) < positiveReturnTime T A x ↔ ∀ i, 0 < i → i ≤ k → T^[i] x ∉ A := by
  rw [← not_le, positiveReturnTime_le_iff]
  simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The return time is at most `n ≥ 1` when the orbit visits `A` at time `n`. -/
theorem positiveReturnTime_le_of_mem {T : X → X} {A : Set X} {x : X} {n : ℕ} (hn : 0 < n)
    (hx : T^[n] x ∈ A) : positiveReturnTime T A x ≤ n := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_le_of_mem (by omega) hx

/-- The return time is `n ≥ 1` exactly when the orbit visits `A` at time `n` and not before. -/
theorem positiveReturnTime_eq_coe_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} (hn : 0 < n) :
    positiveReturnTime T A x = n ↔ T^[n] x ∈ A ∧ ∀ i, 0 < i → i < n → T^[i] x ∉ A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [le_antisymm_iff, positiveReturnTime_le_iff, Nat.cast_succ,
    ENat.add_one_le_iff (ENat.natCast_ne_top m), lt_positiveReturnTime_iff]
  constructor
  · rintro ⟨⟨j, ⟨hj1, hjm⟩, hj⟩, h⟩
    obtain rfl | hjm := hjm.eq_or_lt
    · exact ⟨hj, fun i hi him ↦ h i hi (by omega)⟩
    · exact absurd hj (h j (by omega) (by omega))
  · rintro ⟨hA, h⟩
    exact ⟨⟨m + 1, ⟨by omega, le_rfl⟩, hA⟩, fun i hi him ↦ h i hi (by omega)⟩

/-- A periodic point outside `A` whose orbit visits `A` does so before coming back to itself: its
return time to `A`, when finite, is less than its minimal period. -/
theorem positiveReturnTime_lt_minimalPeriod {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (hx : x ∈ Function.periodicPts T) (hxA : x ∉ A) (h : positiveReturnTime T A x = n) :
    n < Function.minimalPeriod T x := by
  obtain ⟨hmem, hlt⟩ := (positiveReturnTime_eq_coe_iff (pos_of_positiveReturnTime_eq_coe h)).1 h
  rw [← Function.iterate_mod_minimalPeriod_eq] at hmem
  by_contra! hle
  have hmod := Nat.mod_lt n (Function.minimalPeriod_pos_of_mem_periodicPts hx)
  refine hlt _ (Nat.pos_of_ne_zero fun h0 ↦ hxA ?_) (hmod.trans_le hle) hmem
  rwa [h0, Function.iterate_zero_apply] at hmem

/-- The return time is `∞` exactly when the orbit never returns to `A`. -/
theorem positiveReturnTime_eq_top_iff {T : X → X} {A : Set X} {x : X} :
    positiveReturnTime T A x = ⊤ ↔ ∀ n, 0 < n → T^[n] x ∉ A := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_eq_top_iff.trans <| forall_congr' fun n ↦ by
    rw [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The return time is finite exactly when the orbit returns to `A`. -/
theorem positiveReturnTime_ne_top_iff {T : X → X} {A : Set X} {x : X} :
    positiveReturnTime T A x ≠ ⊤ ↔ ∃ n, 0 < n ∧ T^[n] x ∈ A := by
  simp [positiveReturnTime_eq_top_iff]

/-- A periodic point in `A` has a finite return time to `A`. -/
theorem positiveReturnTime_ne_top_of_mem_periodicPts {T : X → X} {A : Set X} {x : X}
    (hx : x ∈ Function.periodicPts T) (hxA : x ∈ A) : positiveReturnTime T A x ≠ ⊤ := by
  obtain ⟨n, hn, hper⟩ := Function.mem_periodicPts.1 hx
  exact positiveReturnTime_ne_top_iff.2 ⟨n, hn, hper.eq.symm ▸ hxA⟩

/-- At a finite return time, the orbit is in `A`. -/
theorem iterate_toNat_positiveReturnTime_mem {T : X → X} {A : Set X} {x : X}
    (h : positiveReturnTime T A x ≠ ⊤) : T^[(positiveReturnTime T A x).toNat] x ∈ A := by
  have hmem : T^[WithTop.untopA (positiveReturnTime T A x)] x ∈ A :=
    Function.hittingAfter_mem_of_ne_top (f := fun n ↦ T^[n] x) (A := A) (t₀ := 1) h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  simpa [← hn] using hmem

/-- **Return times under a semiconjugacy.** If `e` carries `g` to `T`, that is, `e ∘ g = T ∘ e`,
then the return time of `e x` to `A` under `T` is that of `x` to the preimage of `A` under `g`. -/
theorem _root_.Function.Semiconj.positiveReturnTime_apply {Y : Type*} {e : Y → X} {g : Y → Y}
    {T : X → X} (h : Function.Semiconj e g T) (A : Set X) (x : Y) :
    positiveReturnTime T A (e x) = positiveReturnTime g (e ⁻¹' A) x := by
  have horbit : (fun n ↦ T^[n] (e x)) = e ∘ fun n ↦ g^[n] x :=
    funext fun n ↦ ((h.iterate_right n).eq x).symm
  simp only [positiveReturnTime_eq_hittingAfter, horbit]
  exact Function.hittingAfter_comp _ _ _ _

/-- For maps `f` and `g` with `g ∘ f = id`, the set of points of `A` whose return time under `f`
exceeds `k` is the preimage under `f^[k]` of the set of points whose backward orbit under `g`
visits `A` for the last time `k` steps ago. -/
theorem lt_positiveReturnTime_inter_eq_preimage {f g : X → X} (hgf : Function.LeftInverse g f)
    (A : Set X) (k : ℕ) :
    {x | (k : ℕ∞) < positiveReturnTime f A x} ∩ A =
      f^[k] ⁻¹' {y | g^[k] y ∈ A ∧ ∀ j < k, g^[j] y ∉ A} := by
  have hsymm (j : ℕ) (hjk : j ≤ k) (x : X) : g^[j] (f^[k] x) = f^[k - j] x := by
    conv_lhs => rw [← Nat.add_sub_cancel' hjk, Function.iterate_add_apply]
    exact (hgf.iterate j) _
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, lt_positiveReturnTime_iff,
    hsymm k le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  refine ⟨fun ⟨h, hx⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨fun i hi hik ↦ ?_, hx⟩⟩
  · rw [hsymm j hj.le]
    exact h _ (Nat.sub_pos_of_lt hj) (Nat.sub_le k j)
  · have := h (k - i) (Nat.sub_lt (hi.trans_le hik) hi)
    rwa [hsymm _ (Nat.sub_le k i), Nat.sub_sub_self hik] at this

variable [MeasurableSpace X]

/-- The hitting time of a measurable set by the orbit process `k ↦ f^[k]` of a measurable map,
after any time `n`, is measurable as an `ℕ∞`-valued map. It is a stopping time for the constant
filtration. -/
theorem measurable_hittingAfter_iterate {f : X → X} (hf : Measurable f) {A : Set X}
    (hA : MeasurableSet A) (n : ℕ) :
    Measurable (β := ℕ∞) (fun x ↦ Function.hittingAfter (fun k ↦ f^[k] x) A n) :=
  -- `ℕ∞` carries the discrete measurable structure and `WithTop ℕ` the Borel one; the identity
  -- from the countable type `WithTop ℕ` to `ℕ∞` is measurable.
  (measurable_of_countable (α := WithTop ℕ) (β := ℕ∞) id).comp
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ _ le_rfl)
      (u := fun k x ↦ f^[k] x) (fun i ↦ hf.iterate i) hA (n := n)).measurable'

/-- The positive return time to a measurable set under a measurable map is measurable. -/
theorem measurable_positiveReturnTime {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) : Measurable (positiveReturnTime T A) :=
  measurable_hittingAfter_iterate hT hA 1

/-- The positive return time to a measurable set under a measurable map, as a natural number (`0`
where it is infinite), is measurable. -/
theorem measurable_toNat_positiveReturnTime {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) : Measurable fun x ↦ (positiveReturnTime T A x).toNat :=
  (measurable_from_top (f := ENat.toNat)).comp (measurable_positiveReturnTime hT hA)

/-- For measurable `T` and `A`, the set where the return time exceeds `k` is measurable. -/
theorem measurableSet_lt_positiveReturnTime {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {x | (k : ℕ∞) < positiveReturnTime T A x} :=
  measurable_positiveReturnTime hT hA (.of_discrete (s := Ioi (k : ℕ∞)))

variable {μ : Measure X}

/-- **Layer-cake formula.** For measurable `T` and `A`, the extended integral of the return time
over `A` is `∑ k, μ ({k < positiveReturnTime T A} ∩ A)`. -/
theorem lintegral_positiveReturnTime_eq_tsum {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ =
      ∑' k : ℕ, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) := by
  have hS := measurableSet_lt_positiveReturnTime hT hA
  rw [lintegral_enat_eq_tsum _ hS]
  exact tsum_congr fun k ↦ Measure.restrict_apply (hS k)

/-- **Kac's identity** for a measure-preserving measurable equivalence `T`: the extended integral
of the return time over a measurable set `A` is the measure of the set of points whose backward
orbit meets `A`. -/
theorem lintegral_positiveReturnTime_eq_measure {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ j, T.symm^[j] ⁻¹' A) := by
  -- `disjointed s k` is the set of points whose last visit to `A` in backward time was exactly
  -- `k` steps ago.
  set s : ℕ → Set X := fun j ↦ T.symm^[j] ⁻¹' A
  have hC (k : ℕ) : MeasurableSet (disjointed s k) :=
    MeasurableSet.disjointed (fun j ↦ T.symm.measurable.iterate j hA) k
  have hmeas (k : ℕ) :
      μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) = μ (disjointed s k) := by
    have hs : {y | T.symm^[k] y ∈ A ∧ ∀ j < k, T.symm^[j] y ∉ A} = disjointed s k := by
      ext y
      simp [s, disjointed_eq_inter_compl]
    rw [lt_positiveReturnTime_inter_eq_preimage T.symm_apply_apply, hs]
    exact (hT.iterate k).measure_preimage (hC k).nullMeasurableSet
  rw [lintegral_positiveReturnTime_eq_tsum T.measurable hA, tsum_congr hmeas,
    ← measure_iUnion (disjoint_disjointed s) hC, iUnion_disjointed]

end TauCeti

namespace MeasureTheory.Conservative

open TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Poincaré recurrence for return times.** For a conservative map, almost every point of a
null-measurable set `A` returns to `A`. -/
theorem ae_mem_imp_positiveReturnTime_ne_top {T : X → X} (hT : Conservative T μ) {A : Set X}
    (hA : NullMeasurableSet A μ) : ∀ᵐ x ∂μ, x ∈ A → positiveReturnTime T A x ≠ ⊤ := by
  filter_upwards [hT.ae_mem_imp_frequently_image_mem hA] with x hx hxA
  obtain ⟨n, hn, hnA⟩ := (Filter.frequently_atTop.1 (hx hxA)) 1
  exact positiveReturnTime_ne_top_iff.2 ⟨n, hn, hnA⟩

end MeasureTheory.Conservative
