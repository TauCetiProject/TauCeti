/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Pushforwards and measurable majorants

Restricting a measure before pushing it forward along an almost everywhere measurable map can only
decrease the pushforward. This complements Mathlib's
`MeasureTheory.Measure.map_mono_of_aemeasurable`. Pushing a measure forward along a measurable
embedding `f` and then along any function `g` is pushing it forward along `g ∘ f`, even for a
function `g` that is not almost everywhere measurable. In that case Mathlib's pushforward of a
nonzero measure is a fallback Dirac measure, the same for `g` and for `g ∘ f`, and for the zero
measure both pushforwards are zero.

For an ordered target, if a function `f` is bounded almost everywhere by an a.e. measurable
function `g` and pointwise by a measurable majorant `u`, then `g` has a measurable representative
that still bounds `f` everywhere.

A function whose values almost everywhere lie in a nonempty set has a measurable representative
valued in that subtype. The set need not be measurable.

An almost everywhere reciprocal `w'` of a function `w` (that is, `w' w = 1` almost everywhere)
inherits a.e. measurability and a.e. positivity from `w`.

Almost everywhere measurability of a map into a space whose σ-algebra is pulled back along `f` can
be tested after composing with `f`.

## Main results

* `TauCeti.aemeasurable_comp_iff_of_eq_comap` — if the σ-algebra of `α` is pulled back along `f`,
  then `g` is a.e. measurable exactly when `f ∘ g` is, for `f` not necessarily injective.
* `MeasureTheory.Measure.aemeasurable_of_map_eq_self` — a self-map `f` with `μ.map f = μ` on a
  `MeasurableSingletonClass` is `μ`-almost everywhere measurable.
* `MeasureTheory.Measure.aemeasurable_of_forall_map_ne_dirac` — a map `f` for which `μ.map f` is
  not a Dirac mass is `μ`-almost everywhere measurable.
* `MeasureTheory.Measure.map_restrict_le_map` — `(μ.restrict s).map f ≤ μ.map f` for an
  almost everywhere measurable `f`, with no hypothesis on `s`.
* `MeasurableEmbedding.map_map_measure` — `(μ.map f).map g = μ.map (g ∘ f)` for a measurable
  embedding `f`, with no measurability assumption on `g`.
* `MeasurableEmbedding.map_apply_image` — `μ.map f (f '' s) = μ s` for a measurable embedding `f`.
* `AEMeasurable.exists_measurable_ge_ae_eq_of_ae_le`: a measurable representative of an a.e.
  measurable a.e. majorant that still dominates pointwise.
* `AEMeasurable.eval_selector_of_countable`: evaluating a countable family along an a.e.
  measurable selector is a.e. measurable when every nonnull fibre is a.e. measurable.
* `AEMeasurable.of_ae_eventually_eq`: an almost everywhere eventual value of a sequence of almost
  everywhere measurable maps is almost everywhere measurable. No topology on the target is needed.
* `AEMeasurable.of_ae_mul_eq_one`: an a.e. reciprocal of an a.e. measurable function is a.e.
  measurable.
* `MeasureTheory.ae_pos_of_ae_mul_eq_one`: an a.e. reciprocal of an a.e. positive function is
  a.e. positive.
-/

public section

namespace TauCeti

open MeasureTheory

/-- If the σ-algebra of `α` is the pullback of that of `β` along `f`, then a map `g` into `α` is
almost everywhere measurable exactly when `f ∘ g` is. The map `f` need not be injective, unlike in
Mathlib's `aemeasurable_comap_iff`. -/
theorem aemeasurable_comp_iff_of_eq_comap {α β γ : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] [MeasurableSpace γ] {μ : Measure γ} {f : α → β}
    (hf : mα = mβ.comap f) {g : γ → α} : AEMeasurable (f ∘ g) μ ↔ AEMeasurable g μ := by
  have key (k : γ → α) : Measurable k ↔ Measurable (f ∘ k) := by
    subst hf
    exact measurable_comap_iff
  refine ⟨fun h ↦ ?_, (measurable_iff_comap_le.2 hf.ge).comp_aemeasurable⟩
  rcases isEmpty_or_nonempty γ with _ | ⟨⟨c⟩⟩
  · exact (measurable_of_empty g).aemeasurable
  classical
  -- On a measurable conull set `t`, the map `f ∘ g` agrees with a measurable map.
  obtain ⟨t, htμ, htm, ht⟩ := h.ae_eq_mk.exists_measurable_mem
  refine ⟨t.piecewise g fun _ ↦ g c, (key _).2 ?_, ?_⟩
  · have : f ∘ t.piecewise g (fun _ ↦ g c) = t.piecewise (h.mk _) fun _ ↦ f (g c) := by
      ext a
      by_cases ha : a ∈ t
      · simpa [ha] using ht a ha
      · simp [ha]
    rw [this]
    exact h.measurable_mk.piecewise htm measurable_const
  · filter_upwards [htμ] with a ha
    simp [ha]

end TauCeti

namespace AEMeasurable

open MeasureTheory

/-- An a.e. measurable function whose values almost everywhere lie in a nonempty set has a
measurable representative valued in that subtype. The set need not be measurable. -/
theorem exists_measurable_subtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) {s : Set β}
    (hs : ∀ᵐ x ∂μ, f x ∈ s) (hne : s.Nonempty) :
    ∃ g : α → s, Measurable g ∧ f =ᵐ[μ] (↑) ∘ g := by
  obtain ⟨g, hg, hgs, hfg⟩ := hf.exists_ae_eq_range_subset hs hne
  exact ⟨fun x ↦ ⟨g x, hgs (Set.mem_range_self x)⟩, hg.subtype_mk, hfg⟩

/-- Given a function `f` bounded almost everywhere by an a.e. measurable function `g` and
pointwise by a measurable majorant `u`, there is a measurable representative `g'` of `g` that
bounds `f` everywhere. -/
theorem exists_measurable_ge_ae_eq_of_ae_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [LE β] {μ : Measure α} {f g u : α → β} (hg : AEMeasurable g μ) (hfg : f ≤ᵐ[μ] g)
    (hu : Measurable u) (hfu : f ≤ u) :
    ∃ g' : α → β, Measurable g' ∧ f ≤ g' ∧ g =ᵐ[μ] g' := by
  classical
  have hfg' : ∀ᵐ x ∂μ, f x ≤ hg.mk g x :=
    (hfg.and hg.ae_eq_mk).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1
  obtain ⟨s, hs, hsm, hsμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg')
  refine ⟨s.piecewise u (hg.mk g), hu.piecewise hsm hg.measurable_mk, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · simp [hx, hfu x]
    · have hle : f x ≤ hg.mk g x := by
        by_contra h
        exact hx (hs h)
      simp [hx, hle]
  · filter_upwards [hg.ae_eq_mk, compl_mem_ae_iff.mpr hsμ] with x hx hxs
    simpa only [Set.piecewise_eq_of_notMem s _ _ hxs] using hx

/-- Evaluating a countable family along an a.e. measurable selector is a.e. measurable when
every component selected on a set of nonzero measure is a.e. measurable. -/
theorem eval_selector_of_countable {Ω I B : Type*} [MeasurableSpace Ω] [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace B] {P : Measure Ω}
    {Z : Ω → I} {Y : I → Ω → B} (hZ : AEMeasurable Z P)
    (hY : ∀ i, P (Z ⁻¹' {i}) ≠ 0 → AEMeasurable (Y i) P) :
    AEMeasurable (fun ω ↦ Y (Z ω) ω) P := by
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨i₀, hi₀⟩ : ∃ i, P (Z ⁻¹' {i}) ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    rw [← Measure.measure_univ_eq_zero]
    have huniv : (Set.univ : Set Ω) = ⋃ i, Z ⁻¹' {i} := by
      ext ω
      simp
    rw [huniv]
    exact measure_iUnion_null h
  let g : I → Ω → B := fun i ↦ if hi : P (Z ⁻¹' {i}) ≠ 0 then
    (hY i hi).mk (Y i) else (hY i₀ hi₀).mk (Y i₀)
  have hg : Measurable fun z : I × Ω ↦ g z.1 z.2 :=
    measurable_from_prod_countable_right fun i ↦ by
      simp only [g]
      split_ifs with hi
      · exact (hY i hi).measurable_mk
      · exact (hY i₀ hi₀).measurable_mk
  have hactive : ∀ᵐ i ∂P.map Z, P (Z ⁻¹' {i}) ≠ 0 :=
    ae_iff_of_countable.2 fun i hi hi' ↦ hi <| by
      rw [Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton i), hi']
  have hpos : ∀ᵐ ω ∂P, P (Z ⁻¹' {Z ω}) ≠ 0 :=
    (ae_map_iff hZ MeasurableSet.of_discrete).1 hactive
  have hYg : ∀ᵐ ω ∂P, ∀ i, P (Z ⁻¹' {i}) ≠ 0 → Y i ω = g i ω :=
    ae_all_iff.2 fun i ↦ by
      by_cases hi : P (Z ⁻¹' {i}) ≠ 0
      · filter_upwards [(hY i hi).ae_eq_mk] with ω hω
        intro
        simpa only [g, dite_eq_left hi] using hω
      · exact ae_of_all _ fun _ hi' ↦ (hi hi').elim
  exact (hg.comp_aemeasurable (hZ.prodMk aemeasurable_id)).congr <| by
    filter_upwards [hpos, hYg] with ω hω hω' using (hω' (Z ω) hω).symm

/-- If `w' w = 1` almost everywhere, then `w'` is almost everywhere measurable whenever `w` is,
since `w' = w⁻¹` almost everywhere. -/
theorem of_ae_mul_eq_one {α G : Type*} [MeasurableSpace α] [DivisionMonoid G]
    [MeasurableSpace G] [MeasurableInv G] {μ : Measure α} {w w' : α → G}
    (hwm : AEMeasurable w μ) (hww' : ∀ᵐ x ∂μ, w' x * w x = 1) : AEMeasurable w' μ :=
  hwm.inv.congr (hww'.mono fun _ hx => inv_eq_of_mul_eq_one_left hx)

/-- **An almost everywhere eventual value is almost everywhere measurable.** If each `F n` is
almost everywhere measurable and for almost every `a` the sequence `F n a` is eventually equal to
`g a`, then `g` is almost everywhere measurable. -/
theorem of_ae_eventually_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {F : ℕ → α → β} {g : α → β} (hF : ∀ n, AEMeasurable (F n) μ)
    (h : ∀ᵐ a ∂μ, ∀ᶠ n in Filter.atTop, F n a = g a) : AEMeasurable g μ := by
  classical
  have hgood : ∀ᵐ a ∂μ, ∀ᶠ n in Filter.atTop, (hF n).mk (F n) a = g a := by
    filter_upwards [h, ae_all_iff.2 fun n => (hF n).ae_eq_mk] with a ha hmk
    exact ha.mono fun n hn => (hmk n).symm.trans hn
  obtain ⟨s, hs, hsm, hsμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  -- Patch each representative and the limit with `(hF 0).mk (F 0)` on the exceptional set `s`.
  have hev : ∀ a, ∀ᶠ n in Filter.atTop,
      s.piecewise ((hF 0).mk (F 0)) ((hF n).mk (F n)) a = s.piecewise ((hF 0).mk (F 0)) g a := by
    intro a
    by_cases has : a ∈ s
    · exact Filter.Eventually.of_forall fun n => by
        simp only [Set.piecewise_eq_of_mem s _ _ has]
    · simp only [Set.piecewise_eq_of_notMem s _ _ has]
      by_contra hn
      exact has (hs hn)
  refine ⟨s.piecewise ((hF 0).mk (F 0)) g, fun A hA => ?_, ?_⟩
  · exact measurableSet_of_tendsto_indicator Filter.atTop
      (As := fun n => s.piecewise ((hF 0).mk (F 0)) ((hF n).mk (F n)) ⁻¹' A)
      (fun n => (hF 0).measurable_mk.piecewise hsm (hF n).measurable_mk hA)
      fun a => (hev a).mono fun n hn => by rw [Set.mem_preimage, Set.mem_preimage, hn]
  · filter_upwards [compl_mem_ae_iff.mpr hsμ] with a ha
    rw [Set.piecewise_eq_of_notMem s _ _ ha]

end AEMeasurable

namespace MeasureTheory

/-- If `w > 0` and `w' w = 1` almost everywhere, then also `w' > 0` almost everywhere. -/
theorem ae_pos_of_ae_mul_eq_one {α R : Type*} [MeasurableSpace α] [MulZeroOneClass R]
    [PartialOrder R] [ZeroLEOneClass R] [NeZero (1 : R)] [MulPosReflectLT R] {μ : Measure α}
    {w w' : α → R} (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hww' : ∀ᵐ x ∂μ, w' x * w x = 1) :
    ∀ᵐ x ∂μ, 0 < w' x := by
  filter_upwards [hwpos, hww'] with x hx hxx
  exact pos_of_mul_pos_left (hxx ▸ one_pos) hx.le

end MeasureTheory

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}

/-- Pushing forward the part of `μ` carried by `s` gives a measure below the pushforward of `μ`.
No hypothesis on `s` is needed. -/
theorem map_restrict_le_map (hf : AEMeasurable f μ) (s : Set α) :
    (μ.restrict s).map f ≤ μ.map f :=
  map_mono_of_aemeasurable restrict_le_self hf

/-- A self-map `f : α → α` preserving a measure `μ` (`μ.map f = μ`) on a
`MeasurableSingletonClass` is `μ`-almost everywhere measurable. -/
theorem aemeasurable_of_map_eq_self [MeasurableSingletonClass α] {f : α → α} (hf : μ.map f = μ) :
    AEMeasurable f μ := by
  by_cases hα : Nonempty α
  · by_contra h
    have hne : μ ≠ 0 := fun h0 ↦ h (h0 ▸ aemeasurable_zero_measure)
    have hdirac : μ = Measure.dirac Classical.ofNonempty := by
      rw [← hf, Measure.map_of_not_aemeasurable_of_ne_zero h hne]
    exact h (hdirac ▸ aemeasurable_dirac)
  · have : IsEmpty α := not_nonempty_iff.mp hα
    exact Subsingleton.elim μ 0 ▸ aemeasurable_zero_measure

/-- A map `f` whose pushforward `μ.map f` is not a Dirac mass is `μ`-almost everywhere
measurable. -/
theorem aemeasurable_of_forall_map_ne_dirac (hf : ∀ b, μ.map f ≠ dirac b) : AEMeasurable f μ := by
  -- Mathlib pushes a nonzero measure forward along a map that is not almost everywhere measurable
  -- to a Dirac mass, and every map is almost everywhere measurable for the zero measure.
  by_contra h
  have hμ : μ ≠ 0 := fun hμ ↦ h (hμ ▸ aemeasurable_zero_measure)
  have := nonempty_of_not_aemeasurable h
  exact hf _ (map_of_not_aemeasurable_of_ne_zero h hμ)

end MeasureTheory.Measure

namespace MeasurableEmbedding

open MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {f : α → β}

/-- Pushing a measure forward along a measurable embedding `f` and then along any function `g`
is pushing it forward along `g ∘ f`, with no measurability assumption on `g`. -/
theorem map_map_measure (hf : MeasurableEmbedding f) (μ : Measure α) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  by_cases hg : AEMeasurable g (μ.map f)
  · exact AEMeasurable.map_map_of_aemeasurable hg hf.measurable.aemeasurable
  · by_cases hμ : μ = 0
    · simp [hμ]
    · have hμ' : μ.map f ≠ 0 := fun h ↦
        hμ ((Measure.map_eq_zero_iff hf.measurable.aemeasurable).1 h)
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hg hμ',
        Measure.map_of_not_aemeasurable_of_ne_zero (hf.aemeasurable_map_iff.not.1 hg) hμ]

/-- For a measurable embedding `f`, pushing a measure forward and evaluating on `f '' s` recovers
the measure of `s`, with no measurability assumption on `s`. -/
theorem map_apply_image (hf : MeasurableEmbedding f) (μ : Measure α) (s : Set α) :
    μ.map f (f '' s) = μ s := by
  rw [hf.map_apply, Set.preimage_image_eq _ hf.injective]

end MeasurableEmbedding
