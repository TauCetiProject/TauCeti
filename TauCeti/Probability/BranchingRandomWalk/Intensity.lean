/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Probability.BranchingRandomWalk.Basic

/-!
# The offspring intensity of a branching random walk and its exponential tilt

For a family law `L` on `Family = ℕ → Option ℝ`, the *offspring intensity* `intensity L` is
the measure `λ` on `ℝ` giving the expected number of children of one family at each set of
displacements: it is the sum over slots `i` of the law of the displacement in slot `i`, restricted
to the event that the slot is occupied. Campbell's formula
`∫ g dλ = E[∑ᵢ g(Xᵢ)]` (`TauCeti.BranchingRandomWalk.lintegral_intensity`) turns sums over
the children of a family into integrals against `λ`; siblings at a common displacement are all
counted. Equivalently, `λ` is the mean of the first population measure of the branching random
walk (`TauCeti.BranchingRandomWalk.lintegral_lintegral_population_one`).

Integrating `e^{-tx}` against `λ` gives the Laplace transform
`m(t) = E[∑ᵢ e^{-tXᵢ}] ∈ [0, ∞]` of the intensity, in the convention adapted to the leftmost
particle. At an *admissible* parameter, `0 < m(t) < ∞`, we set `ψ(t) = log m(t)`, the weight
`wₙ(x) = e^{-tx} / m(t)ⁿ = e^{-tx - nψ(t)}` of a particle at position `x` in generation `n`, and
the *tilted step law* `νₜ(dx) = w₁(x) λ(dx)`, which is a probability measure. These are the
normalisations of the additive martingale `∑_{|u| = n} wₙ(V(u))` and of the many-to-one formula,
in which `νₜ` is the law of the increments of the random walk along a typical line of descent.
The weights are multiplicative: `w_{n+k}(x + y) = wₙ(x) w_k(y)`.

Campbell's formula also holds for integrable functions with values in a Banach space: if `g` is
`λ`-integrable, then almost every family has absolutely summable `∑ᵢ g(Xᵢ)`
(`TauCeti.BranchingRandomWalk.ae_summable_norm_elim`, in any normed space), this sum is
integrable (`TauCeti.BranchingRandomWalk.integrable_tsum_elim`, which needs completeness), and its
mean is `∫ g dλ` (`TauCeti.BranchingRandomWalk.integral_intensity`). The same holds for the tilted
law, with `g` replaced by `w₁ g`. The integral identities are stated for every normed space, but
they only have this meaning for complete ones: for an incomplete codomain the Bochner integral is
zero by convention, so both sides vanish.

## Main definitions

* `TauCeti.BranchingRandomWalk.intensity L`: the offspring intensity of the family law `L`.
* `TauCeti.BranchingRandomWalk.laplace L t`: its Laplace transform `m(t) = ∫ e^{-tx} dλ(x)`.
* `TauCeti.BranchingRandomWalk.Admissible L t`: the condition `0 < m(t) < ∞`.
* `TauCeti.BranchingRandomWalk.logLaplace L t`: `ψ(t) = log m(t)`.
* `TauCeti.BranchingRandomWalk.weight L t n x`: the weight `e^{-tx} / m(t)ⁿ`.
* `TauCeti.BranchingRandomWalk.stepLaw L t`: the tilted step law `νₜ = w₁ λ`.

## Main statements

* `TauCeti.BranchingRandomWalk.lintegral_intensity`: Campbell's formula.
* `TauCeti.BranchingRandomWalk.intensity_univ`: the total mass of the intensity is the mean
  number of children.
* `TauCeti.BranchingRandomWalk.integral_intensity`: Campbell's formula for integrable functions.
* `TauCeti.BranchingRandomWalk.weight_add`: multiplicativity of the weights.
* `TauCeti.BranchingRandomWalk.isProbabilityMeasure_stepLaw`: at an admissible parameter the
  tilted step law is a probability measure.
* `TauCeti.BranchingRandomWalk.lintegral_stepLaw`,
  `TauCeti.BranchingRandomWalk.integral_stepLaw`: integrals against the tilted step law as
  weighted sums over the children of a family.

## References

* Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer, 2015, §1.3.
* B. Mallein, *Extrêmes des processus branchants spatiaux*, habilitation (2023), §1.3.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable (L : Measure Family)

/-! ### Campbell's formula -/

/-- The event that slot `i` of a family is occupied. -/
private theorem measurableSet_slot (i : ℕ) : MeasurableSet {f : Family | f i ≠ none} := by
  have h : MeasurableSet ((fun f : Family ↦ f i) ⁻¹' {none}) :=
    measurable_pi_apply i Option.measurableSet_none
  exact h.compl

private theorem measurable_getD_slot (i : ℕ) : Measurable fun f : Family ↦ (f i).getD 0 := by
  have hg : Measurable fun o : Option ℝ ↦ o.getD 0 :=
    Option.measurable_iff.2 (by simpa using measurable_id')
  exact hg.comp (measurable_pi_apply i)

/-- A function of the occupant of slot `i`, zero on an empty slot, is the indicator of the
occupation event. -/
private theorem elim_slot_eq_indicator {β : Type*} [Zero β] (g : ℝ → β) (i : ℕ) :
    (fun f : Family ↦ (f i).elim 0 g) =
      {f : Family | f i ≠ none}.indicator fun f ↦ g ((f i).getD 0) := by
  ext f
  cases h : f i <;> simp [h]

private theorem measurable_elim_slot {g : ℝ → ℝ≥0∞} (hg : Measurable g) (i : ℕ) :
    Measurable fun f : Family ↦ (f i).elim 0 g :=
  (Option.measurable_elim 0 hg).comp (measurable_pi_apply i)

/-- The offspring intensity of a family law: the sum over slots of the law of the displacement in
the slot, restricted to the event that the slot is occupied. Its value at a measurable set is the
expected number of children whose displacement lies in the set (`intensity_apply`). -/
noncomputable def intensity : Measure ℝ :=
  Measure.sum fun i : ℕ ↦ (L.restrict {f | f i ≠ none}).map fun f ↦ (f i).getD 0

theorem intensity_def :
    intensity L = Measure.sum fun i : ℕ ↦ (L.restrict {f | f i ≠ none}).map fun f ↦ (f i).getD 0 :=
  (rfl)

variable {L}

private theorem slot_le_intensity (i : ℕ) :
    (L.restrict {f | f i ≠ none}).map (fun f ↦ (f i).getD 0) ≤ intensity L :=
  Measure.le_sum (fun i : ℕ ↦ (L.restrict {f | f i ≠ none}).map fun f ↦ (f i).getD 0) i

/-- **Campbell's formula**: integrating against the offspring intensity is taking the expected
sum over the children of a family. Siblings at a common displacement are all counted. -/
theorem lintegral_intensity {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂intensity L = ∫⁻ f, ∑' i, (f i).elim 0 g ∂L := by
  rw [intensity, lintegral_sum_measure, lintegral_tsum fun i ↦
    (measurable_elim_slot hg i).aemeasurable]
  congr 1 with i
  rw [lintegral_map hg (measurable_getD_slot i), ← lintegral_indicator (measurableSet_slot i),
    elim_slot_eq_indicator]

/-- The intensity of a measurable set is the expected number of children with displacement in
the set. -/
theorem intensity_apply {s : Set ℝ} (hs : MeasurableSet s) :
    intensity L s = ∫⁻ f, ({i | ∃ x ∈ s, f i = some x}.encard : ℝ≥0∞) ∂L := by
  rw [← lintegral_indicator_one hs, lintegral_intensity (measurable_one.indicator hs)]
  congr 1 with f
  have h : ∀ i, (f i).elim 0 (s.indicator 1) =
      {i | ∃ x ∈ s, f i = some x}.indicator (1 : ℕ → ℝ≥0∞) i := by
    intro i
    cases h : f i with
    | none => simp [h]
    | some v => by_cases hv : v ∈ s <;> simp [h, hv]
  refine (tsum_congr h).trans ?_
  rw [← tsum_subtype, ← ENNReal.tsum_set_one]
  rfl

/-- The total mass of the offspring intensity is the mean number of children. -/
theorem intensity_univ : intensity L univ = ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L := by
  simp [intensity_apply, numChildren_def, Option.ne_none_iff_exists']

/-- The offspring intensity is the mean of the first population measure of the branching random
walk. -/
theorem lintegral_lintegral_population_one [IsProbabilityMeasure L] {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂population 1 ω ∂fieldLaw L = ∫⁻ x, g x ∂intensity L := by
  have hF : Measurable fun f : Family ↦ ∑' i, (f i).elim 0 g :=
    Measurable.tsum fun i ↦ measurable_elim_slot hg i
  have h (ω : Environment) : ∫⁻ x, g x ∂population 1 ω = ∑' i, (ω [] i).elim 0 g := by
    rw [population_one, lintegral_sum_measure]
    congr 1 with i
    cases ω [] i <;> simp [lintegral_dirac]
  simp_rw [h]
  have hmap := lintegral_map hF (measurable_pi_apply (X := fun _ : Address ↦ Family) [])
    (μ := fieldLaw L)
  rw [fieldLaw_map_eval] at hmap
  rw [lintegral_intensity hg, hmap]

/-- A property that holds at almost every point of the offspring intensity holds, for almost
every family, at the displacements of all its children. -/
theorem ae_forall_of_ae_intensity {p : ℝ → Prop} (h : ∀ᵐ x ∂intensity L, p x) :
    ∀ᵐ f ∂L, ∀ i x, f i = some x → p x := by
  set s := toMeasurable (intensity L) {x | ¬p x}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hg : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  have h0 : ∫⁻ f, ∑' i, (f i).elim 0 (s.indicator 1) ∂L = 0 := by
    rw [← lintegral_intensity hg, lintegral_indicator_one hs, measure_toMeasurable]
    exact ae_iff.1 h
  filter_upwards [(lintegral_eq_zero_iff (Measurable.tsum fun i ↦
    measurable_elim_slot hg i)).1 h0] with f hf i x hx
  by_contra hp
  have hi := tsum_eq_zero_iff.1 hf i
  have hxs : x ∈ s := subset_toMeasurable _ _ (show x ∈ {x | ¬p x} from hp)
  simp [hx, Set.indicator_of_mem hxs] at hi

/-! ### Campbell's formula for integrable functions -/

section Integrable

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}

/-- Campbell's formula for the norm of a function. -/
private theorem lintegral_tsum_enorm_elim (hg : AEStronglyMeasurable g (intensity L)) :
    ∫⁻ f, ∑' i, ‖(f i).elim 0 g‖ₑ ∂L = ∫⁻ x, ‖g x‖ₑ ∂intensity L := by
  set G := hg.mk g
  have hG : Measurable fun x ↦ ‖G x‖ₑ := hg.stronglyMeasurable_mk.eNorm
  have hae : ∀ᵐ f ∂L, ∀ i, (f i).elim 0 g = (f i).elim 0 G := by
    filter_upwards [ae_forall_of_ae_intensity hg.ae_eq_mk] with f hf i
    cases h : f i with
    | none => rfl
    | some x => exact hf i x h
  have hgG : ∫⁻ x, ‖g x‖ₑ ∂intensity L = ∫⁻ x, ‖G x‖ₑ ∂intensity L :=
    lintegral_congr_ae (hg.ae_eq_mk.fun_comp _)
  rw [hgG, lintegral_intensity hG]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with f hf
  congr 1 with i
  rw [hf i]
  cases f i <;> simp

private theorem aestronglyMeasurable_elim_slot (hg : AEStronglyMeasurable g (intensity L))
    (i : ℕ) : AEStronglyMeasurable (fun f : Family ↦ (f i).elim 0 g) L := by
  have hm : AEStronglyMeasurable (fun f : Family ↦ g ((f i).getD 0)) (L.restrict {f | f i ≠ none})
      := (hg.mono_measure (slot_le_intensity i)).comp_measurable (measurable_getD_slot i)
  rw [elim_slot_eq_indicator]
  exact (aestronglyMeasurable_indicator_iff (measurableSet_slot i)).2 hm

/-- If `g` is integrable against the offspring intensity, then almost every family has absolutely
summable `∑ᵢ g(Xᵢ)`. -/
theorem ae_summable_norm_elim (hg : Integrable g (intensity L)) :
    ∀ᵐ f ∂L, Summable fun i ↦ ‖(f i).elim 0 g‖ := by
  have hlt : ∫⁻ f, ∑' i, ‖(f i).elim 0 g‖ₑ ∂L ≠ ∞ := by
    rw [lintegral_tsum_enorm_elim hg.1]
    exact hg.2.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i ↦
    (aestronglyMeasurable_elim_slot hg.1 i).eNorm) hlt] with f hf
  exact tsum_eNorm_ne_top_iff_summable_norm.1 hf.ne

/-- If `g` is integrable against the offspring intensity, then the sum of `g` over the children of
a family is integrable. -/
theorem integrable_tsum_elim [CompleteSpace E] (hg : Integrable g (intensity L)) :
    Integrable (fun f : Family ↦ ∑' i, (f i).elim 0 g) L := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n f ↦ ∑ i ∈ Finset.range n, (f i).elim 0 g) (fun n ↦
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ aestronglyMeasurable_elim_slot hg.1 i) ?_, ?_⟩
  · filter_upwards [ae_summable_norm_elim hg] with f hf
    exact (hf.of_norm).hasSum.tendsto_sum_nat
  · refine (lintegral_mono fun f ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
    rw [lintegral_tsum_enorm_elim hg.1]
    exact hg.2

variable [NormedSpace ℝ E]

/-- **Campbell's formula for integrable functions**: the integral of an integrable function
against the offspring intensity is the mean of its sum over the children of a family. This is the
genuine formula when `E` is complete (then the sum is integrable, by `integrable_tsum_elim`); for
an incomplete `E` both Bochner integrals are zero by convention. -/
theorem integral_intensity (hg : Integrable g (intensity L)) :
    ∫ x, g x ∂intensity L = ∫ f, ∑' i, (f i).elim 0 g ∂L := by
  have hslot (i : ℕ) : ∫ x, g x ∂(L.restrict {f | f i ≠ none}).map (fun f ↦ (f i).getD 0) =
      ∫ f, (f i).elim 0 g ∂L := by
    rw [integral_map (measurable_getD_slot i).aemeasurable
        (hg.1.mono_measure (slot_le_intensity i)), ← integral_indicator (measurableSet_slot i),
      elim_slot_eq_indicator]
  rw [intensity, integral_sum_measure hg, integral_tsum
    (aestronglyMeasurable_elim_slot hg.1)]
  · simp_rw [hslot]
  · rw [← lintegral_tsum fun i ↦ (aestronglyMeasurable_elim_slot hg.1 i).eNorm,
      lintegral_tsum_enorm_elim hg.1]
    exact hg.2.ne

end Integrable

/-! ### The Laplace transform and the exponential tilt -/

variable (L)

/-- The Laplace transform `m(t) = ∫ e^{-tx} dλ(x)` of the offspring intensity, in `[0, ∞]`.
By Campbell's formula it is the expected sum of `e^{-tXᵢ}` over the children of a family
(`laplace_eq_lintegral`). -/
noncomputable def laplace (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂intensity L

/-- A parameter `t` is admissible when the Laplace transform `m(t)` is positive and finite, so
that the exponential tilt at `t` can be normalised. -/
def Admissible (t : ℝ) : Prop := laplace L t ≠ 0 ∧ laplace L t ≠ ∞

/-- The logarithm `ψ(t) = log m(t)` of the Laplace transform, meaningful at admissible `t`. -/
noncomputable def logLaplace (t : ℝ) : ℝ := Real.log (laplace L t).toReal

/-- The weight `wₙ(x) = e^{-tx} / m(t)ⁿ` of a particle at position `x` in generation `n`. -/
noncomputable def weight (t : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * x)) / laplace L t ^ n

/-- The tilted step law `νₜ(dx) = w₁(x) λ(dx)`; at admissible `t` it is a probability measure
(`isProbabilityMeasure_stepLaw`). -/
noncomputable def stepLaw (t : ℝ) : Measure ℝ := (intensity L).withDensity (weight L t 1)

theorem laplace_def (t : ℝ) :
    laplace L t = ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂intensity L := (rfl)

theorem logLaplace_def (t : ℝ) : logLaplace L t = Real.log (laplace L t).toReal := (rfl)

theorem weight_def (t : ℝ) (n : ℕ) (x : ℝ) :
    weight L t n x = ENNReal.ofReal (Real.exp (-t * x)) / laplace L t ^ n := (rfl)

theorem stepLaw_def (t : ℝ) : stepLaw L t = (intensity L).withDensity (weight L t 1) := (rfl)

variable {L}

private theorem measurable_ofReal_exp (t : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-t * x)) := by
  fun_prop

/-- The Laplace transform is the expected sum of `e^{-tXᵢ}` over the children of a family. -/
theorem laplace_eq_lintegral (t : ℝ) :
    laplace L t = ∫⁻ f, ∑' i, (f i).elim 0 (fun x ↦ ENNReal.ofReal (Real.exp (-t * x))) ∂L :=
  lintegral_intensity (measurable_ofReal_exp t)

/-- At zero the Laplace transform is the mean number of children. -/
theorem laplace_zero : laplace L 0 = ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L := by
  simp [laplace_def, ← intensity_univ]

theorem Admissible.laplace_ne_zero {t : ℝ} (ht : Admissible L t) : laplace L t ≠ 0 := ht.1

theorem Admissible.laplace_ne_top {t : ℝ} (ht : Admissible L t) : laplace L t ≠ ∞ := ht.2

/-- The Laplace transform vanishes only for the zero intensity, that is, for families that have
almost surely no children. -/
theorem laplace_eq_zero_iff {t : ℝ} : laplace L t = 0 ↔ intensity L = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [laplace_def, h]⟩
  rw [laplace_def, lintegral_eq_zero_iff (measurable_ofReal_exp t)] at h
  have : ∀ᵐ _ ∂intensity L, False := by
    filter_upwards [h] with x hx
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    exact (Real.exp_pos _).not_ge hx
  exact ae_eq_bot.1 (eventually_false_iff_eq_bot.1 this)

theorem exp_logLaplace {t : ℝ} (ht : Admissible L t) :
    Real.exp (logLaplace L t) = (laplace L t).toReal :=
  Real.exp_log (ENNReal.toReal_pos ht.1 ht.2)

theorem ofReal_exp_logLaplace {t : ℝ} (ht : Admissible L t) :
    ENNReal.ofReal (Real.exp (logLaplace L t)) = laplace L t := by
  rw [exp_logLaplace ht, ENNReal.ofReal_toReal ht.2]

@[simp] theorem weight_zero (t x : ℝ) : weight L t 0 x = ENNReal.ofReal (Real.exp (-t * x)) := by
  simp [weight_def]

/-- The weights are multiplicative along a path: `w_{n+k}(x + y) = wₙ(x) w_k(y)`. -/
theorem weight_add (t : ℝ) (n k : ℕ) (x y : ℝ) :
    weight L t (n + k) (x + y) = weight L t n x * weight L t k y := by
  simp only [weight_def, div_eq_mul_inv, ENNReal.inv_pow]
  rw [pow_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

@[fun_prop]
theorem measurable_weight (t : ℝ) (n : ℕ) : Measurable (weight L t n) :=
  (measurable_ofReal_exp t).div_const _

/-- At an admissible parameter, `wₙ(x) = e^{-tx - nψ(t)}`. -/
theorem weight_eq_ofReal_exp {t : ℝ} (ht : Admissible L t) (n : ℕ) (x : ℝ) :
    weight L t n x = ENNReal.ofReal (Real.exp (-t * x - n * logLaplace L t)) := by
  rw [Real.exp_sub, Real.exp_natCast_mul, ENNReal.ofReal_div_of_pos (pow_pos (Real.exp_pos _) n),
    ENNReal.ofReal_pow (Real.exp_pos _).le, ofReal_exp_logLaplace ht, weight_def]

theorem toReal_weight (t : ℝ) (n : ℕ) (x : ℝ) :
    (weight L t n x).toReal = Real.exp (-t * x) / (laplace L t).toReal ^ n := by
  simp [weight_def, (Real.exp_pos _).le]

theorem weight_ne_top {t : ℝ} (ht : laplace L t ≠ 0) (n : ℕ) (x : ℝ) : weight L t n x ≠ ∞ :=
  ENNReal.div_ne_top ENNReal.ofReal_ne_top (pow_ne_zero n ht)

theorem weight_pos {t : ℝ} (ht : laplace L t ≠ ∞) (n : ℕ) (x : ℝ) : 0 < weight L t n x :=
  ENNReal.div_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.pow_ne_top ht)

/-- The weights are finite almost everywhere for the offspring intensity, whatever the parameter:
if `m(t) = 0`, the intensity vanishes. -/
theorem ae_weight_lt_top (t : ℝ) (n : ℕ) : ∀ᵐ x ∂intensity L, weight L t n x < ∞ := by
  by_cases h : laplace L t = 0
  · simp [laplace_eq_zero_iff.1 h]
  · exact ae_of_all _ fun x ↦ (weight_ne_top h n x).lt_top

/-- Integration against the tilted step law is the expected weighted sum over the children of a
family. -/
theorem lintegral_stepLaw (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂stepLaw L t = ∫⁻ f, ∑' i, (f i).elim 0 (fun x ↦ weight L t 1 x * g x) ∂L := by
  rw [stepLaw_def, lintegral_withDensity_eq_lintegral_mul _ (measurable_weight t 1) hg]
  exact lintegral_intensity ((measurable_weight t 1).mul hg)

/-- At an admissible parameter, the tilted step law is a probability measure. -/
theorem isProbabilityMeasure_stepLaw {t : ℝ} (ht : Admissible L t) :
    IsProbabilityMeasure (stepLaw L t) := by
  refine ⟨?_⟩
  rw [stepLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [weight_def, pow_one, div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_ofReal_exp t), ← laplace_def,
    ENNReal.mul_inv_cancel ht.1 ht.2]

/-- A function is integrable against the tilted step law exactly when its product with the weight
is integrable against the offspring intensity. -/
theorem integrable_stepLaw_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    {g : ℝ → E} :
    Integrable g (stepLaw L t) ↔
      Integrable (fun x ↦ (weight L t 1 x).toReal • g x) (intensity L) :=
  integrable_withDensity_iff_integrable_smul' (measurable_weight t 1) (ae_weight_lt_top t 1)

/-- **Campbell's formula for the tilted step law**: the integral of an integrable function against
`νₜ` is the mean of its weighted sum over the children of a family. As for `integral_intensity`,
this is the genuine formula when `E` is complete; for an incomplete `E` both Bochner integrals are
zero by convention. -/
theorem integral_stepLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    {g : ℝ → E} (hg : Integrable g (stepLaw L t)) :
    ∫ x, g x ∂stepLaw L t =
      ∫ f, ∑' i, (f i).elim 0 (fun x ↦ (weight L t 1 x).toReal • g x) ∂L := by
  rw [stepLaw_def, integral_withDensity_eq_integral_toReal_smul (measurable_weight t 1)
    (ae_weight_lt_top t 1)]
  exact integral_intensity (integrable_stepLaw_iff.1 hg)

end TauCeti.BranchingRandomWalk
