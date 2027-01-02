/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Decomposition.WithDensity
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.Restrict.Singleton
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional measures and the law of total probability

Let `f` have countable codomain and null-measurable fibres of finite mass. Then `μ` is the sum
of its conditional measures on the fibres weighted by their masses,

```text
μ = Measure.sum fun b => μ (f ⁻¹' {b}) • μ[|f ⁻¹' {b}].
```

This extends Mathlib's `ProbabilityTheory.sum_meas_smul_cond_fiber` from finite measures and
finite value spaces. The fibre condition on measurability holds, for example, if `f` is
almost-everywhere measurable and singletons in its codomain are measurable. Fibres of mass
zero contribute nothing. The weight cancels the normalization on any event of finite mass,
even if the event is not measurable (`ProbabilityTheory.measure_smul_cond`).

The real conditional mass of `t` given a null-measurable event `s` is `μ.real (s ∩ t) / μ.real s`
for every measure (`ProbabilityTheory.cond_real_apply`), and for any subset `t ⊆ s` the
conditional mass is `(μ s)⁻¹ * μ t` without any measurability assumption
(`ProbabilityTheory.cond_apply_of_subset`, `ProbabilityTheory.cond_real_of_subset`). For a finite
measure and a null-measurable event `s`, the law of total probability holds for real masses,
`μ[|s].real t * μ.real s + μ[|sᶜ].real t * μ.real sᶜ = μ.real t`
(`ProbabilityTheory.cond_real_add_cond_compl_real_eq`). With measurable singletons, the
conditional mass of a point `y` given any event `s` is `(μ s)⁻¹ * μ {y}` when `y ∈ s` and `0`
otherwise (`ProbabilityTheory.cond_apply_singleton`), and conditioning on the fibre of any map
satisfies detailed balance for singleton masses
(`MeasureTheory.Measure.mul_cond_apply_singleton_fiber`,
specialized to coordinate boxes in `MeasureTheory.Measure.mul_cond_apply_singleton_pi`).

Conditioning on almost-everywhere equal events gives equal conditional measures. Rescaling a
measure by a positive finite factor leaves its conditional measures unchanged
(`ProbabilityTheory.cond_smul`). A function bounded on an event and almost everywhere strongly
measurable for the conditional measure is integrable for that measure.
The product of two conditional measures is the product of the restrictions, rescaled by the
inverse masses of the conditioning events. Conditioning a measure
on any set on which its restriction has null singletons preserves null singletons. A measurable
embedding transports conditional measures on preimages of events, as well as on arbitrary events
via their images, without measurability assumptions, and any almost-everywhere measurable map
carries `μ[|f ⁻¹' t]` to `(μ.map f)[|t]` for every `(μ.map f)`-null-measurable event `t`
(`ProbabilityTheory.map_cond_preimage`).

Conditional measures also depend measurably on a measurable family of finite measures and a
jointly measurable family of conditioning events. In particular, conditioning between measurable
moving endpoints in a second-countable preorder with measurable open sets and closed order
graph is measurable for all four endpoint conventions.

Conditioning a probability measure on the complement of an event of mass different from one
gives a probability measure, even if the event is nonmeasurable.
Conditioning a probability measure away from a measurable singleton `{a}` removes the atom
there and rescales the remaining measure by `1 / (1 - μ {a})`. If the singleton is not
measurable, restriction to its complement leaves the measure unchanged. For finite measures,
integrability is preserved under this restriction and normalization when the value at `a`
has finite extended norm. Conditional measures on intervals agree across endpoint conventions
whenever the relevant endpoint atoms vanish.

For any probability law, conditioning on a positive-mass event `A` has total variation distance
`2 * (1 - μ.real A)` from the original law. The excluded mass is the mass of the complement
of the measurable hull `toMeasurable μ A`. Conditioning on events whose masses tend to one
therefore recovers the law in total variation and hence weakly.

Passing from conditioning on `s` to conditioning on `s ∩ E` changes the mass of any event by at
most the mass of `Eᶜ` under conditioning on `s`, in either direction; for a decrease this needs no
hypothesis at all, for an increase only that `μ s` is finite. These are the two halves of the
elementary coupling bound between a law and its conditioning.

## Main results

* `MeasureTheory.Measure.sum_meas_smul_cond_fiber_of_countable`
* `ProbabilityTheory.cond_congr_ae`
* `ProbabilityTheory.cond_smul` — invariance under positive finite rescaling
* `ProbabilityTheory.measure_smul_cond` — recovering the restriction from the conditional measure
* `MeasureTheory.Measure.withDensity_inv_rnDeriv_cond` — recovering the restriction from the
  conditional measure and its density
* `ProbabilityTheory.cond_prod_cond` and `ProbabilityTheory.cond_prod_cond_real_apply` — products
  of conditional measures
* `ProbabilityTheory.cond_apply₀` and `ProbabilityTheory.cond_real_apply`
* `ProbabilityTheory.cond_apply_of_subset` and `ProbabilityTheory.cond_real_of_subset`
* `ProbabilityTheory.cond_apply_singleton` — the conditional mass of a point
* `ProbabilityTheory.cond_real_singleton` — the real conditional mass of a point
* `MeasureTheory.Measure.mul_cond_apply_singleton_fiber` and
  `MeasureTheory.Measure.mul_cond_apply_singleton_pi` — detailed balance for conditioning on fibres
* `ProbabilityTheory.cond_real_add_cond_compl_real_eq` — the law of total probability for real
  masses
* `ProbabilityTheory.instNullSingletonClass_cond`
* `ProbabilityTheory.integral_cond_eq_setAverage` — integrals under conditioning are set averages
* `MeasureTheory.Measure.toNNReal_smul_integral_cond_eq_setIntegral`
* `Measurable.cond`, `Measurable.cond_const`, and `Measurable.cond_preimage_Ioc` (with the
  corresponding `Icc`, `Ioo`, and `Ico` forms)
* `ProbabilityTheory.integrable_cond_iff` and `ProbabilityTheory.integrable_cond_of_norm_le`
* `ProbabilityTheory.isProbabilityMeasure_cond_compl_of_ne_one`
* `MeasurableEmbedding.map_cond_preimage` and `MeasurableEmbedding.map_cond`
* `ProbabilityTheory.map_cond_preimage`
* `ProbabilityTheory.cond_univ_restrict`
* `MeasureTheory.Measure.support_cond`
* `MeasureTheory.Measure.cond_inter_le_add_compl`,
  `MeasureTheory.Measure.cond_le_inter_add_compl` — comparing conditioning on `s` and on `s ∩ E`
* `ProbabilityTheory.lintegral_cond_compl_singleton_of_eq_zero` and
  `MeasureTheory.Measure.lintegral_div_cond_compl_zero` — integrals away from a point
* `ProbabilityTheory.cond_compl_singleton_real`,
  `ProbabilityTheory.cond_compl_singleton_real_singleton`,
  `ProbabilityTheory.integrable_cond_compl_singleton_iff`,
  `ProbabilityTheory.integral_cond_compl_singleton`
* `MeasureTheory.Measure.cond_Icc_eq_cond_Ioc`, `MeasureTheory.Measure.cond_Ioo_eq_cond_Ioc`,
  `MeasureTheory.Measure.cond_Ico_eq_cond_Ioc`
* `MeasureTheory.Measure.tvDist_cond_self`, `MeasureTheory.Measure.tendsto_tvDist_cond`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_coe_eq_cond` — the distance to a conditioned law
  and convergence as the retained mass tends to one
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- Conditioning a measure whose restriction to `s` has null singletons preserves null singletons,
including when `s` has zero or infinite mass or `μ` has atoms outside `s`. -/
instance instNullSingletonClass_cond {μ : Measure Ω} {s : Set Ω}
    [NullSingletonClass (μ.restrict s)] : NullSingletonClass (μ[|s]) := by
  rw [cond]
  infer_instance

/-- Conditioning on almost-everywhere equal events gives equal conditional measures. -/
theorem cond_congr_ae {μ : Measure Ω} {s t : Set Ω} (h : s =ᵐ[μ] t) :
    μ[|s] = μ[|t] := by
  rw [cond, cond, measure_congr h, Measure.restrict_congr_set h]

/-- Rescaling a measure by a positive finite factor does not change its conditional measures. -/
@[simp]
theorem cond_smul {k : ℝ≥0∞} (hk₀ : k ≠ 0) (hk : k ≠ ⊤) (μ : Measure Ω) (s : Set Ω) :
    (k • μ)[|s] = μ[|s] := by
  simp only [cond, Measure.restrict_smul, smul_apply, smul_eq_mul, smul_smul]
  rw [ENNReal.mul_inv (.inl hk₀) (.inl hk), mul_right_comm k⁻¹ _ k,
    ENNReal.inv_mul_cancel hk₀ hk, one_mul]

/-- Weighting a conditional measure by the mass of the event recovers the restriction.
The event need not be measurable and may have mass zero. -/
@[simp]
theorem measure_smul_cond {μ : Measure Ω} {s : Set Ω} (hs : μ s ≠ ∞) :
    μ s • μ[|s] = μ.restrict s := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.2 h0]
  · rw [cond, smul_smul, ENNReal.mul_inv_cancel h0 hs, one_smul]

/-- For an event of finite mass, weighting the conditional measure by the inverse of its density
with respect to the original measure recovers the restriction to the event. The event need not be
measurable and may have mass zero. -/
theorem _root_.MeasureTheory.Measure.withDensity_inv_rnDeriv_cond (μ : Measure Ω) {s : Set Ω}
    (hμs : μ s ≠ ∞) :
    μ[|s].withDensity (μ[|s].rnDeriv μ)⁻¹ = μ.restrict s := by
  -- Replacing `s` by its measurable hull changes neither side.
  wlog hs : MeasurableSet s generalizing s
  · have hres := Measure.restrict_toMeasurable hμs
    have hcond : μ[|toMeasurable μ s] = μ[|s] := by rw [cond, cond, measure_toMeasurable, hres]
    rw [← hcond, ← hres]
    exact this (by rwa [measure_toMeasurable]) (measurableSet_toMeasurable _ _)
  have hf : Measurable (s.indicator fun _ ↦ (μ s)⁻¹) := measurable_const.indicator hs
  have hdens : μ[|s] = μ.withDensity (s.indicator fun _ ↦ (μ s)⁻¹) := by
    rw [withDensity_indicator hs, withDensity_const, cond]
  have : μ[|s].HaveLebesgueDecomposition μ := by
    rw [hdens]
    exact Measure.haveLebesgueDecomposition_withDensity μ hf
  have hrn := Measure.withDensity_rnDeriv_eq μ[|s] μ cond_absolutelyContinuous
  have : SigmaFinite (μ.withDensity (μ[|s].rnDeriv μ)) := by
    rw [hrn]
    infer_instance
  rw [Measure.withDensity_inv_rnDeriv cond_absolutelyContinuous]
  refine Measure.restrict_congr_set ?_
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite_withDensity
    (Measure.measurable_rnDeriv _ _).aemeasurable hf.aemeasurable).1 (hrn.trans hdens)] with x hx
  simp [hx, hμs]

/-- The product of two conditional measures is the product of the restrictions, rescaled by the
inverse masses of the conditioning events. No measurability, finiteness or s-finiteness is needed:
when the restriction of `ν` to `t` is not s-finite, `ν t = ∞`, so the inverse mass `(ν t)⁻¹` is
zero and both sides vanish. -/
theorem cond_prod_cond (μ : Measure Ω) (ν : Measure β) (s : Set Ω) (t : Set β) :
    (μ[|s]).prod (ν[|t]) = (μ s)⁻¹ • (ν t)⁻¹ • (μ.restrict s).prod (ν.restrict t) := by
  by_cases hν : SFinite (ν.restrict t)
  · rw [cond, cond, Measure.prod_smul_left, Measure.prod_smul_right]
  -- A restriction to a set of finite mass is finite, hence s-finite.
  have htop : ν t = ∞ := by
    by_contra h
    have := isFiniteMeasure_restrict.mpr h
    exact hν inferInstance
  simp [cond, htop]

/-- The conditional mass of any set given a null-measurable event. -/
theorem cond_apply₀ {μ : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s μ) (t : Set Ω) :
    μ[t | s] = (μ s)⁻¹ * μ (s ∩ t) := by
  rw [cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hs, inter_comm]

/-- Given a null-measurable event `s`, the real conditional mass of `t` is the real mass of
`s ∩ t` divided by the real mass of `s`, for every measure. -/
theorem cond_real_apply {μ : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s μ) (t : Set Ω) :
    (cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  simp [measureReal_def, cond_apply₀ hs, div_eq_mul_inv, mul_comm]

/-- Given null-measurable events `s` and `t`, the real mass of `u` for the product of the two
conditional measures is the real mass of `s ×ˢ t ∩ u` divided by the product of the real masses of
`s` and `t`. The set `u` need not be measurable. -/
theorem cond_prod_cond_real_apply {μ : Measure Ω} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set Ω} {t : Set β} (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t ν)
    (u : Set (Ω × β)) :
    (μ[|s].prod ν[|t]).real u = (μ.prod ν).real (s ×ˢ t ∩ u) / (μ.real s * ν.real t) := by
  simp [cond_prod_cond, Measure.prod_restrict, measureReal_def,
    Measure.restrict_apply₀' (hs.prod ht), inter_comm u, div_eq_inv_mul, mul_assoc, mul_left_comm]

/-- On a subset of the conditioning event, the conditional mass is the original mass scaled by the
inverse mass of the conditioning event. Neither set needs to be measurable. -/
theorem cond_apply_of_subset {μ : Measure Ω} {s t : Set Ω} (hsub : t ⊆ s) :
    μ[t | s] = (μ s)⁻¹ * μ t := by
  rw [cond, smul_apply, smul_eq_mul, Measure.restrict_eq_self μ hsub]

/-- On a subset of the conditioning event, the real conditional mass is the original real mass
divided by the real mass of the conditioning event. Neither set needs to be measurable. -/
theorem cond_real_of_subset {μ : Measure Ω} {s t : Set Ω} (hsub : t ⊆ s) :
    (cond μ s).real t = μ.real t / μ.real s := by
  simp [measureReal_def, cond_apply_of_subset hsub, div_eq_mul_inv, mul_comm]

/-- **The law of total probability** for real masses: for a finite measure and a null-measurable
event `s`, the real mass of any `t` is the average of its real conditional masses given `s` and
given `sᶜ`, weighted by the real masses of `s` and `sᶜ`. -/
theorem cond_real_add_cond_compl_real_eq {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω}
    (hs : NullMeasurableSet s μ) (t : Set Ω) :
    μ[|s].real t * μ.real s + μ[|sᶜ].real t * μ.real sᶜ = μ.real t := by
  have h := hs.toMeasurable_ae_eq
  rw [← cond_congr_ae h, ← cond_congr_ae h.compl, ← measureReal_congr h,
    ← measureReal_congr h.compl]
  simp [measureReal_def, ← cond_add_cond_compl_eq (measurableSet_toMeasurable μ s) μ (t := t),
    ENNReal.toReal_add, ENNReal.mul_eq_top]

/-- With measurable singletons, the conditional mass of a point `y` given an event `s` is the
mass of `y` divided by the mass of `s` when `y ∈ s`, and `0` otherwise. The event `s` need not
be measurable. -/
theorem cond_apply_singleton [MeasurableSingletonClass Ω] (μ : Measure Ω) (s : Set Ω) (y : Ω)
    [Decidable (y ∈ s)] : μ[{y} | s] = if y ∈ s then (μ s)⁻¹ * μ {y} else 0 := by
  split_ifs with hy <;> simp [cond_apply' (measurableSet_singleton y), hy]

/-- With measurable singletons, the real conditional mass of a point `y` given an event `s` is
the real mass of `y` divided by the real mass of `s` when `y ∈ s`, and `0` otherwise. The event
`s` need not be measurable. -/
theorem cond_real_singleton [MeasurableSingletonClass Ω] (μ : Measure Ω) (s : Set Ω) (y : Ω)
    [Decidable (y ∈ s)] : μ[|s].real {y} = if y ∈ s then μ.real {y} / μ.real s else 0 := by
  simp [measureReal_def, cond_apply_singleton, apply_ite ENNReal.toReal, div_eq_mul_inv, mul_comm]

/-- Conditioning on the fibre of any map satisfies detailed balance for singleton masses. Neither
measurability of `f` nor finiteness of the fibre is needed. -/
theorem _root_.MeasureTheory.Measure.mul_cond_apply_singleton_fiber
    [MeasurableSingletonClass Ω] {γ : Type*}
    (μ : Measure Ω) (f : Ω → γ) (x y : Ω) :
    μ {x} * μ[{y} | f ⁻¹' {f x}] = μ {y} * μ[{x} | f ⁻¹' {f y}] := by
  classical
  by_cases h : f y = f x
  · simp only [cond_apply_singleton, mem_preimage, mem_singleton_iff, h, ite_true]
    ring
  · simp [cond_apply_singleton, h, Ne.symm h]

/-- Conditioning on agreement on a set of coordinates satisfies detailed balance for singleton
masses. This holds for every measure, including boxes of zero or infinite mass. -/
theorem _root_.MeasureTheory.Measure.mul_cond_apply_singleton_pi {ι : Type*} {α : ι → Type*}
    [MeasurableSpace (∀ i, α i)] [MeasurableSingletonClass (∀ i, α i)]
    (μ : Measure (∀ i, α i)) (s : Set ι) (x y : ∀ i, α i) :
    μ {x} * μ[{y} | s.pi fun i ↦ {x i}] =
      μ {y} * μ[{x} | s.pi fun i ↦ {y i}] := by
  have hpi (z : ∀ i, α i) : (s.pi fun i ↦ {z i}) = s.domRestrict ⁻¹' {s.domRestrict z} := by
    ext w
    simp [Set.mem_pi, funext_iff, Set.domRestrict]
  simpa only [hpi] using μ.mul_cond_apply_singleton_fiber s.domRestrict x y

/-- The integral of a function against the conditional measure `μ[|s]` is its average over `s`
with respect to `μ`. No measurability or finiteness assumption on `s` is needed. -/
theorem integral_cond_eq_setAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (s : Set Ω) (f : Ω → E) :
    ∫ x, f x ∂μ[|s] = ⨍ x in s, f x ∂μ := by
  rw [setAverage_eq', cond]

/-- Scaling an integral under a conditional measure by the finite mass of the conditioning
event recovers the corresponding set integral. -/
theorem _root_.MeasureTheory.Measure.toNNReal_smul_integral_cond_eq_setIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (s : Set Ω) (f : Ω → E)
    (h : μ s ≠ ⊤) :
    (μ s).toNNReal • ∫ x, f x ∂cond μ s = ∫ x in s, f x ∂μ := by
  rw [← measure_smul_cond h, integral_smul_measure, NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal]

/-! ### Measurability in a law and a conditioning event -/

/-- Conditioning a measurable family of finite measures on a jointly measurable family of
events gives a measurable family of measures. The event at `a` is the section
`{x | (a, x) ∈ s}`. This statement includes the zero-mass totalization of `cond`. -/
theorem _root_.Measurable.cond {α : Type*} [MeasurableSpace α] {μ : α → Measure Ω}
    (hμ : Measurable μ) (hfinite : ∀ a, IsFiniteMeasure (μ a))
    {s : Set (α × Ω)} (hs : MeasurableSet s) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) (Prod.mk a ⁻¹' s) := by
  let κ : Kernel α Ω := ⟨μ, hμ⟩
  have hfinite' (a : α) : IsFiniteMeasure (κ a) := hfinite a
  have hsection (a : α) : MeasurableSet (Prod.mk a ⁻¹' s) :=
    hs.preimage measurable_prodMk_left
  rw [Measure.measurable_measure]
  intro t ht
  have hmass : Measurable fun a ↦ μ a (Prod.mk a ⁻¹' s) := by
    simpa only [κ, Kernel.coe_mk] using
      Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs hfinite'
  have hinter : Measurable fun a ↦ μ a ((Prod.mk a ⁻¹' s) ∩ t) := by
    have hst : MeasurableSet (s ∩ (Set.univ ×ˢ t)) := hs.inter (MeasurableSet.univ.prod ht)
    have h : Measurable fun a ↦ μ a (Prod.mk a ⁻¹' (s ∩ (Set.univ ×ˢ t))) := by
      simpa only [κ, Kernel.coe_mk] using
        Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hst hfinite'
    simpa only [Set.preimage_inter, Set.mk_preimage_prod_right_eq_if, Set.mem_univ, ite_true]
      using h
  simp_rw [ProbabilityTheory.cond_apply (hsection _)]
  exact hmass.inv.mul hinter

/-- Conditioning a measurable family of measures on a fixed measurable event is measurable. -/
theorem _root_.Measurable.cond_const {α : Type*} [MeasurableSpace α] {μ : α → Measure Ω}
    (hμ : Measurable μ) {s : Set Ω} (hs : MeasurableSet s) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) s := by
  refine Measure.measurable_measure.2 fun t ht ↦ ?_
  simp_rw [ProbabilityTheory.cond_apply hs]
  exact ((Measure.measurable_coe hs).comp hμ).inv.mul
    ((Measure.measurable_coe (hs.inter ht)).comp hμ)

section MovingIntervals

variable {α δ : Type*} [MeasurableSpace α] [Preorder δ] [TopologicalSpace δ] [MeasurableSpace δ]
  [OpensMeasurableSpace δ] [SecondCountableTopology δ] [OrderClosedTopology δ]
  {μ : α → Measure Ω} {g : Ω → δ} {l r : α → δ}

open TauCeti (measurableSet_le_of_preorder measurableSet_lt_of_preorder)

-- In each proof the section of the joint event at `a` is the desired preimage by `rfl`.
-- Splitting interval membership gives two measurable comparisons on the product.

/-- Conditioning on the inverse image of a moving closed interval `[l, r]` is measurable. -/
theorem _root_.Measurable.cond_preimage_Icc (hμ : Measurable μ)
    (hfinite : ∀ a, IsFiniteMeasure (μ a)) (hg : Measurable g)
    (hl : Measurable l) (hr : Measurable r) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) (g ⁻¹' Set.Icc (l a) (r a)) := by
  refine hμ.cond hfinite (s := {p : α × Ω | g p.2 ∈ Set.Icc (l p.1) (r p.1)}) ?_
  simpa only [Function.comp_apply, Set.mem_Icc, Set.ofPred_and] using
    (measurableSet_le_of_preorder (hl.comp measurable_fst) (hg.comp measurable_snd)).inter
      (measurableSet_le_of_preorder (hg.comp measurable_snd) (hr.comp measurable_fst))

/-- Conditioning on the inverse image of a moving half-open interval `(l, r]` is measurable. -/
theorem _root_.Measurable.cond_preimage_Ioc (hμ : Measurable μ)
    (hfinite : ∀ a, IsFiniteMeasure (μ a)) (hg : Measurable g)
    (hl : Measurable l) (hr : Measurable r) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) (g ⁻¹' Set.Ioc (l a) (r a)) := by
  refine hμ.cond hfinite (s := {p : α × Ω | g p.2 ∈ Set.Ioc (l p.1) (r p.1)}) ?_
  simpa only [Function.comp_apply, Set.mem_Ioc, Set.ofPred_and] using
    (measurableSet_lt_of_preorder (hl.comp measurable_fst) (hg.comp measurable_snd)).inter
      (measurableSet_le_of_preorder (hg.comp measurable_snd) (hr.comp measurable_fst))

/-- Conditioning on the inverse image of a moving open interval `(l, r)` is measurable. -/
theorem _root_.Measurable.cond_preimage_Ioo (hμ : Measurable μ)
    (hfinite : ∀ a, IsFiniteMeasure (μ a)) (hg : Measurable g)
    (hl : Measurable l) (hr : Measurable r) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) (g ⁻¹' Set.Ioo (l a) (r a)) := by
  refine hμ.cond hfinite (s := {p : α × Ω | g p.2 ∈ Set.Ioo (l p.1) (r p.1)}) ?_
  simpa only [Function.comp_apply, Set.mem_Ioo, Set.ofPred_and] using
    (measurableSet_lt_of_preorder (hl.comp measurable_fst) (hg.comp measurable_snd)).inter
      (measurableSet_lt_of_preorder (hg.comp measurable_snd) (hr.comp measurable_fst))

/-- Conditioning on the inverse image of a moving half-open interval `[l, r)` is measurable. -/
theorem _root_.Measurable.cond_preimage_Ico (hμ : Measurable μ)
    (hfinite : ∀ a, IsFiniteMeasure (μ a)) (hg : Measurable g)
    (hl : Measurable l) (hr : Measurable r) :
    Measurable fun a ↦ ProbabilityTheory.cond (μ a) (g ⁻¹' Set.Ico (l a) (r a)) := by
  refine hμ.cond hfinite (s := {p : α × Ω | g p.2 ∈ Set.Ico (l p.1) (r p.1)}) ?_
  simpa only [Function.comp_apply, Set.mem_Ico, Set.ofPred_and] using
    (measurableSet_le_of_preorder (hl.comp measurable_fst) (hg.comp measurable_snd)).inter
      (measurableSet_lt_of_preorder (hg.comp measurable_snd) (hr.comp measurable_fst))

end MovingIntervals

/-- For an event of finite mass, integrability after conditioning is integrability on the
event. This also holds for events of mass zero. -/
theorem integrable_cond_iff {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {μ : Measure Ω} {s : Set Ω} {f : Ω → E} (hs : μ s ≠ ∞) :
    Integrable f μ[|s] ↔ IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs
  rw [cond, ← Measure.restrict_apply_univ, integrable_average, IntegrableOn]

/-- A function bounded on an event `s` and almost everywhere strongly measurable for the
conditional measure `μ[|s]` is integrable for that measure. The event need not be measurable. -/
theorem integrable_cond_of_norm_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    {s : Set Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ[|s]) {C : ℝ}
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : Integrable f μ[|s] := by
  by_cases hμ : μ s = ∞
  · simp [cond, hμ]
  refine Integrable.of_bound hf C ?_
  have hg := hf.stronglyMeasurable_mk.norm.measurable
  have hN : MeasurableSet {x | C < ‖hf.mk f x‖} := measurableSet_lt measurable_const hg
  obtain ⟨T, hTsub, hT, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.ae_eq_mk)
  have hsT : μ (s ∩ T) = 0 := by
    have := hT0
    rwa [cond_apply' hT, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.2 hμ)] at this
  have hsN : μ (s ∩ {x | C < ‖hf.mk f x‖}) = 0 :=
    measure_mono_null (t := s ∩ T)
      (fun x hx ↦ ⟨hx.1, hTsub fun h ↦ (hC x hx.1).not_gt (h ▸ hx.2)⟩) hsT
  have hNnull : μ[|s] {x | C < ‖hf.mk f x‖} = 0 := by
    rw [cond_apply' hN, hsN, mul_zero]
  filter_upwards [hf.ae_eq_mk, measure_eq_zero_iff_ae_notMem.1 hNnull] with x hx hx'
  rw [hx]
  exact not_lt.1 hx'

/-- A measurable embedding transports a measure conditioned on the preimage of an event to the
pushforward measure conditioned on that event, without requiring the event to be
measurable. -/
theorem _root_.MeasurableEmbedding.map_cond_preimage {μ : Measure Ω} {f : Ω → β}
    (hf : MeasurableEmbedding f) (s : Set β) :
    (μ[|f ⁻¹' s]).map f = (μ.map f)[|s] := by
  rw [cond, Measure.map_smul _ hf.measurable.aemeasurable, ← hf.restrict_map, ← hf.map_apply,
    cond]

/-- A measurable embedding carries a conditional measure to the image measure conditioned on the
image of the event. The event need not be measurable. -/
theorem _root_.MeasurableEmbedding.map_cond {μ : Measure Ω} {f : Ω → β}
    (hf : MeasurableEmbedding f) (s : Set Ω) :
    (μ[|s]).map f = (μ.map f)[|f '' s] := by
  simpa only [preimage_image_eq s hf.injective] using hf.map_cond_preimage (μ := μ) (f '' s)

/-- Pushing forward a measure conditioned on the preimage of a `(μ.map f)`-null-measurable set
gives the pushforward measure conditioned on that set. -/
theorem map_cond_preimage {μ : Measure Ω} {f : Ω → β} (hf : AEMeasurable f μ)
    {t : Set β} (ht : NullMeasurableSet t (μ.map f)) :
    (μ[|f ⁻¹' t]).map f = (μ.map f)[|t] := by
  have key {u : Set β} (hu : MeasurableSet u) : (μ[|f ⁻¹' u]).map f = (μ.map f)[|u] := by
    rw [cond, cond, Measure.map_smul _ hf.restrict, Measure.restrict_map_of_aemeasurable hf hu,
      Measure.map_apply_of_aemeasurable hf hu]
  rw [cond_congr_ae (hf.quasiMeasurePreserving.preimage_ae_eq ht.toMeasurable_ae_eq.symm),
    key (measurableSet_toMeasurable _ t), cond_toMeasurable_eq]

/-- **The law of total probability** for a map to a countable type with null-measurable
fibres of finite mass. No measurable structure is needed on the codomain. -/
theorem _root_.MeasureTheory.Measure.sum_meas_smul_cond_fiber_of_countable
    {γ : Type*} [Countable γ] {f : Ω → γ} (μ : Measure Ω)
    (hfib : ∀ b, NullMeasurableSet (f ⁻¹' {b}) μ) (hμ : ∀ b, μ (f ⁻¹' {b}) ≠ ∞) :
    Measure.sum (fun b => μ (f ⁻¹' {b}) • μ[|f ⁻¹' {b}]) = μ := by
  simp_rw [fun b ↦ measure_smul_cond (hμ b)]
  rw [← Measure.restrict_iUnion_ae (pairwise_disjoint_fiber f).aedisjoint hfib,
    ← preimage_iUnion, iUnion_of_singleton, preimage_univ, Measure.restrict_univ]

/-- Conditioning a probability measure outside an event of mass different from one
gives a probability measure. The event need not be measurable. -/
theorem isProbabilityMeasure_cond_compl_of_ne_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} (h : μ s ≠ 1) : IsProbabilityMeasure μ[|sᶜ] :=
  cond_isProbabilityMeasure fun h' ↦ h ((measure_of_measure_compl_eq_zero h').trans measure_univ)

/-! ### Conditioning away from a point -/

section ComplSingleton

variable {μ : Measure Ω} {a : Ω}

/-- Integrability is unchanged by conditioning a finite measure away from a point where
the function has finite extended norm. Restriction removes a measurable singleton before
normalization. For a nonmeasurable singleton the restriction already equals the measure. -/
@[simp]
theorem integrable_cond_compl_singleton_iff [IsFiniteMeasure μ] {E : Type*}
    [TopologicalSpace E] [ESeminormedAddMonoid E] {f : Ω → E}
    (hfa : ‖f a‖ₑ ≠ ∞ := by finiteness) : Integrable f μ[|{a}ᶜ] ↔ Integrable f μ := by
  rw [integrable_cond_iff (measure_ne_top μ _)]
  by_cases ha : MeasurableSet ({a} : Set Ω)
  · classical
    have hatom : IntegrableOn f {a} μ :=
      (integrableOn_const (measure_ne_top μ {a}) hfa).congr_fun (by simp [Set.EqOn]) ha
    refine ⟨fun h ↦ ?_, fun h ↦ h.integrableOn⟩
    simpa using Integrable.piecewise ha.nullMeasurableSet hatom h
  · rw [IntegrableOn, μ.restrict_compl_singleton_of_not_measurableSet ha]

/-- Conditioning away from a point rescales the nonnegative integral of a function vanishing
there by the reciprocal retained mass. This identity includes infinite integrals and arbitrary
measures. -/
theorem lintegral_cond_compl_singleton_of_eq_zero {f : Ω → ℝ≥0∞} (hf : f a = 0) :
    ∫⁻ x, f x ∂μ[|{a}ᶜ] = (μ {a}ᶜ)⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [cond, lintegral_smul_measure,
    setLIntegral_eq_of_support_subset (fun x hx => by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      exact hx (h ▸ hf)), smul_eq_mul]

/-- For a measure on `ℝ≥0`, the integral of `t ↦ t / a` conditional on `t ≠ 0` is the first
moment of `μ` divided by `a * μ {0}ᶜ`. The measure and its first moment may be infinite. -/
theorem _root_.MeasureTheory.Measure.lintegral_div_cond_compl_zero
    (μ : Measure ℝ≥0) {a : ℝ≥0} (ha : a ≠ 0) :
    ∫⁻ t, (t / a : ℝ≥0) ∂μ[|{0}ᶜ] =
      (∫⁻ t, (t : ℝ≥0∞) ∂μ) / ((a : ℝ≥0∞) * μ {0}ᶜ) := by
  simp_rw [ENNReal.coe_div ha]
  rw [lintegral_cond_compl_singleton_of_eq_zero
    (f := fun t : ℝ≥0 ↦ (t : ℝ≥0∞) / a) (by simp)]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ measurable_coe_nnreal_ennreal]
  rw [ENNReal.mul_inv (.inl (by exact_mod_cast ha)) (.inl ENNReal.coe_ne_top)]
  simp only [mul_comm, mul_left_comm, mul_assoc]

variable [MeasurableSingletonClass Ω]

/-- Conditioning away from a point leaves no mass at that point. -/
@[simp]
theorem cond_compl_singleton_apply_self : μ[|{a}ᶜ] {a} = 0 := by
  simp [cond_apply (measurableSet_singleton a).compl]

variable [IsProbabilityMeasure μ]

/-- Conditioning a probability measure away from a point removes all mass exactly when the measure
is the point mass there. -/
theorem cond_compl_singleton_eq_zero_iff : μ[|{a}ᶜ] = 0 ↔ μ {a} = 1 := by
  rw [cond_eq_zero, prob_compl_eq_one_sub (measurableSet_singleton a)]
  constructor
  · rintro (h | h)
    · exact absurd h (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    · exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.1 h)
  · intro h
    simp [h]

/-- Conditioning a probability measure away from a point rescales the other singleton masses by
`1 / (1 - μ {a})`. -/
theorem cond_compl_singleton_apply_singleton {x : Ω} (hx : x ≠ a) :
    μ[|{a}ᶜ] {x} = (1 - μ {a})⁻¹ * μ {x} := by
  rw [cond_apply (measurableSet_singleton a).compl,
    prob_compl_eq_one_sub (measurableSet_singleton a),
    inter_eq_right.2 (singleton_subset_iff.2 hx)]

/-- Conditioning a probability measure away from a point removes that point from every set and
rescales the remaining real mass by `1 / (1 - μ.real {a})`. -/
theorem cond_compl_singleton_real (s : Set Ω) :
    (μ[|{a}ᶜ]).real s = μ.real (s \ {a}) / (1 - μ.real {a}) := by
  rw [measureReal_def, cond_apply (measurableSet_singleton a).compl,
    prob_compl_eq_one_sub (measurableSet_singleton a)]
  simp [measureReal_def, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    sdiff_eq_compl_inter, div_eq_inv_mul]

/-- Conditioning a probability measure away from a point rescales the other real singleton masses
by `1 / (1 - μ.real {a})`. -/
theorem cond_compl_singleton_real_singleton {x : Ω} (hx : x ≠ a) :
    (μ[|{a}ᶜ]).real {x} = μ.real {x} / (1 - μ.real {a}) := by
  rw [cond_compl_singleton_real, sdiff_singleton_eq_self fun h => hx (mem_singleton_iff.1 h).symm]

/-- Integration against a probability measure conditioned away from a point removes the
contribution of the atom there and rescales by `1 / (1 - μ.real {a})`. -/
theorem integral_cond_compl_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} (hf : Integrable f μ) :
    ∫ x, f x ∂μ[|{a}ᶜ] = (1 - μ.real {a})⁻¹ • (∫ x, f x ∂μ - μ.real {a} • f a) := by
  rw [cond, integral_smul_measure, setIntegral_compl (measurableSet_singleton a) hf,
    integral_singleton, ENNReal.toReal_inv, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_singleton a)]

/-- For a function vanishing at `a`, integration against a probability measure conditioned away
from `a` is integration against the measure itself, rescaled by `1 / (1 - μ.real {a})`. No
integrability is needed: both sides vanish together when the function is not integrable. -/
theorem integral_cond_compl_singleton_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Ω → E} (hf : f a = 0) :
    ∫ x, f x ∂μ[|{a}ᶜ] = (1 - μ.real {a})⁻¹ • ∫ x, f x ∂μ := by
  rw [cond, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [notMem_compl_iff, mem_singleton_iff] at hx
      rw [hx, hf],
    ENNReal.toReal_inv, ← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton a)]

end ComplSingleton

/-- Conditioning the restriction of a measure to `s` on the whole space is conditioning on `s`. -/
@[simp]
theorem cond_univ_restrict (μ : Measure Ω) (s : Set Ω) : (μ.restrict s)[|univ] = μ[|s] := by
  rw [cond, cond, Measure.restrict_apply_univ, Measure.restrict_univ]

end ProbabilityTheory

namespace MeasureTheory.Measure

open Filter ProbabilityTheory
open scoped ENNReal Topology

/-- On a discrete space, conditioning on a finite-mass event retains precisely the original
support points in that event. A null event gives empty support. -/
theorem support_cond {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (s : Set X) (hμs : μ s ≠ ⊤) :
    (ProbabilityTheory.cond μ s).support = μ.support ∩ s := by
  rw [ProbabilityTheory.cond,
    Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hμs)]
  ext x
  simp only [Measure.mem_support_iff_measure_singleton_pos, isOpen_discrete, Set.mem_inter_iff,
    Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ s <;> simp [hx]

section ConditioningOnSmallerEvent

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Conditioning on a smaller event -/

/-- For every event `A`, conditioning `μ` on `s ∩ E` gives `A` at most the mass that conditioning
on `s` gives `A`, plus the mass it gives `Eᶜ`, provided `μ s ≠ ∞`. That hypothesis cannot be
dropped, since otherwise `μ[|s]` is the zero measure while `μ[|s ∩ E]` need not be: for the
counting measure on `ℕ` with `s = univ` and `E = A = {0}`, the left side is `1` and the right side
`0`. When `μ (s ∩ E) = 0`, Mathlib's `μ[|s ∩ E]` is the zero measure and the inequality remains
valid under that convention.

When `s` and `E` are measurable, `μ[|s ∩ E]` is `μ[|s]` conditioned on `E`
(`cond_cond_eq_cond_inter'`), so conditioning on `E` can increase the probability of `A` by at
most the probability of `Eᶜ`: the upper half of the elementary coupling bound between a law and
its conditioning. Otherwise the inequality still holds for Mathlib's `cond`, in which a
non-measurable set has its outer measure, but need not have this reading. -/
theorem cond_inter_le_add_compl (μ : Measure Ω) (s E A : Set Ω) (hs : μ s ≠ ∞) :
    μ[A|s ∩ E] ≤ μ[A|s] + μ[Eᶜ|s] := by
  have happly (t B : Set Ω) : μ[B|t] = (μ t)⁻¹ * μ.restrict t B := by
    rw [ProbabilityTheory.cond, _root_.smul_apply, smul_eq_mul]
  rcases eq_or_ne (μ (s ∩ E)) 0 with h0 | h0
  · simp [cond_eq_zero_of_meas_eq_zero h0]
  have hs0 : μ s ≠ 0 := fun h ↦ h0 (measure_mono_null Set.inter_subset_left h)
  have hsE : μ (s ∩ E) ≠ ∞ := ne_top_of_le_ne_top hs (measure_mono Set.inter_subset_left)
  -- `s` is covered by `s ∩ E` and by its part outside `E`.
  have hcover : μ s ≤ μ (s ∩ E) + μ.restrict s Eᶜ := by
    simpa only [Measure.restrict_apply_univ] using
      restrict_apply_le_restrict_inter_add_compl μ s E univ
  have hmul : μ[A|s ∩ E] * μ (s ∩ E) = μ.restrict (s ∩ E) A := by
    rw [← measure_smul_cond hsE, _root_.smul_apply, smul_eq_mul, mul_comm (μ (s ∩ E))]
  calc μ[A|s ∩ E]
      = μ[A|s ∩ E] * ((μ s)⁻¹ * μ s) := by rw [ENNReal.inv_mul_cancel hs0 hs, mul_one]
    _ ≤ μ[A|s ∩ E] * ((μ s)⁻¹ * (μ (s ∩ E) + μ.restrict s Eᶜ)) := by gcongr
    _ = (μ s)⁻¹ * (μ[A|s ∩ E] * μ (s ∩ E)) + μ[A|s ∩ E] * ((μ s)⁻¹ * μ.restrict s Eᶜ) := by
        ring
    _ ≤ (μ s)⁻¹ * μ.restrict s A + 1 * ((μ s)⁻¹ * μ.restrict s Eᶜ) := by
        rw [hmul]
        gcongr
        · exact Set.inter_subset_left
        · exact prob_le_one
    _ = μ[A|s] + μ[Eᶜ|s] := by rw [one_mul, happly, happly]

/-- For every event `A`, conditioning `μ` on `s` gives `A` at most the mass that conditioning on
`s ∩ E` gives `A`, plus the mass that conditioning on `s` gives `Eᶜ`. This holds for every
measure, every set `s` and all events, measurable or not; in the degenerate cases, where Mathlib's
`μ[|s]` or `μ[|s ∩ E]` is the zero measure (the conditioning event has measure zero or infinity),
it holds under that convention.

When `s` and `E` are measurable and `μ s ≠ ∞`, `μ[|s ∩ E]` is `μ[|s]` conditioned on `E`
(`cond_cond_eq_cond_inter'`), so conditioning on `E` can decrease the probability of `A` by at
most the probability of `Eᶜ`: the lower half of the elementary coupling bound between a law and
its conditioning. -/
theorem cond_le_inter_add_compl (μ : Measure Ω) (s E A : Set Ω) :
    μ[A|s] ≤ μ[A|s ∩ E] + μ[Eᶜ|s] := by
  simp only [ProbabilityTheory.cond, _root_.smul_apply, smul_eq_mul]
  have hsplit := restrict_apply_le_restrict_inter_add_compl μ s E A
  calc (μ s)⁻¹ * μ.restrict s A
      ≤ (μ s)⁻¹ * (μ.restrict (s ∩ E) A + μ.restrict s Eᶜ) := by gcongr
    _ ≤ (μ (s ∩ E))⁻¹ * μ.restrict (s ∩ E) A + (μ s)⁻¹ * μ.restrict s Eᶜ := by
      rw [mul_add]
      gcongr
      exact Set.inter_subset_left

end ConditioningOnSmallerEvent

/-- Mathlib's total variation distance from a probability law conditioned on a positive-mass
event `A` to the original law is `2 * (1 - μ.real A)`. The event need not be measurable: `μ A` is
then the outer measure, and `1 - μ.real A` is the mass of the complement of a measurable hull
`toMeasurable μ A`, so the distance is twice the excluded mass of that hull (for measurable `A`,
just twice the mass of `Aᶜ`). -/
theorem tvDist_cond_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hμA : μ A ≠ 0) :
    tvDist (cond μ A) μ = 2 * (1 - μ.real A) := by
  have key : ∀ {A : Set Ω}, MeasurableSet A → μ A ≠ 0 →
      tvDist (cond μ A) μ = 2 * (1 - μ.real A) := by
    intro A hA hμA
    let _ := cond_isProbabilityMeasure hμA
    have hH : IsHahnDecomposition μ (cond μ A) A := by
      refine ⟨hA, ?_, ?_⟩
      · rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hA,
          inter_self]
        apply Measure.le_iff.mpr
        intro B _
        rw [_root_.smul_apply, smul_eq_mul]
        have hi : 1 ≤ (μ A)⁻¹ := by
          simpa using ENNReal.inv_le_inv.mpr (prob_le_one (μ := μ) (s := A))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hi
          (bot_le : (0 : ℝ≥0∞) ≤ μ.restrict A B)
      · rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hA.compl]
        simp only [compl_inter_self, Measure.restrict_empty, smul_zero]
        exact bot_le
    have hfull : (cond μ A).real A = 1 := by
      simp only [measureReal_def, cond_apply_self hμA (measure_ne_top μ A), ENNReal.toReal_one]
    have hzero : (cond μ A).real Aᶜ = 0 := by
      simp [measureReal_def, cond_apply hA]
    rw [tvDist_comm, hH.tvDist_eq, hfull, hzero, probReal_compl_eq_one_sub hA]
    ring
  rw [← cond_toMeasurable_eq]
  have := key (measurableSet_toMeasurable μ A) (by rwa [measure_toMeasurable])
  rwa [measureReal_def, measure_toMeasurable, ← measureReal_def] at this

/-- Conditioning a probability law on events whose masses tend to one converges to that law in
total variation. -/
theorem tendsto_tvDist_cond {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {l : Filter ι} {A : ι → Set Ω}
    (hmass : Tendsto (fun i ↦ μ.real (A i)) l (𝓝 1)) :
    Tendsto (fun i ↦ tvDist (cond μ (A i)) μ) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ 2 * (1 - μ.real (A i))) l (𝓝 (2 * (1 - 1 : ℝ))) :=
    (tendsto_const_nhds.sub hmass).const_mul 2
  simp only [sub_self, mul_zero] at h
  apply h.congr'
  filter_upwards [hmass.eventually (eventually_gt_nhds zero_lt_one)] with i hpos
  exact (μ.tvDist_cond_self
    ((measureReal_ne_zero_iff (measure_ne_top μ _)).mp hpos.ne')).symm

/-- Conditioning a probability measure on events whose masses tend to one converges weakly to the
measure: probability measures `ν i` eventually equal to the conditionings `μ[|s i]` tend to `μ`. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.tendsto_of_coe_eq_cond {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {l : Filter ι} {ν : ι → ProbabilityMeasure Ω} {s : ι → Set Ω}
    (hν : ∀ᶠ i in l, (ν i : Measure Ω) = μ.toMeasure[|s i])
    (hmass : Tendsto (fun i ↦ (μ : Measure Ω).real (s i)) l (𝓝 1)) :
    Tendsto ν l (𝓝 μ) :=
  ProbabilityMeasure.tendsto_of_tendsto_tvDist <|
    (tendsto_tvDist_cond (μ : Measure Ω) hmass).congr' (hν.mono fun _ h ↦ by dsimp only; rw [h])

variable {α : Type*} [PartialOrder α] [MeasurableSpace α] (μ : Measure α)

/-- Including the lower endpoint does not change the conditional law when its atom vanishes. -/
@[simp]
theorem cond_Icc_eq_cond_Ioc {l r : α} (hl : μ {l} = 0) :
    ProbabilityTheory.cond μ (Icc l r) = ProbabilityTheory.cond μ (Ioc l r) :=
  ProbabilityTheory.cond_congr_ae (Ioc_ae_eq_Icc' hl).symm

/-- Excluding the upper endpoint does not change the conditional law when its atom vanishes. -/
@[simp]
theorem cond_Ioo_eq_cond_Ioc {l r : α} (hr : μ {r} = 0) :
    ProbabilityTheory.cond μ (Ioo l r) = ProbabilityTheory.cond μ (Ioc l r) :=
  ProbabilityTheory.cond_congr_ae (Ioo_ae_eq_Ioc' hr)

/-- The two half-open conditional laws agree when both endpoint atoms vanish. -/
@[simp]
theorem cond_Ico_eq_cond_Ioc {l r : α} (hl : μ {l} = 0) (hr : μ {r} = 0) :
    ProbabilityTheory.cond μ (Ico l r) = ProbabilityTheory.cond μ (Ioc l r) :=
  ProbabilityTheory.cond_congr_ae (Ico_ae_eq_Ioc' hl hr)

end MeasureTheory.Measure
