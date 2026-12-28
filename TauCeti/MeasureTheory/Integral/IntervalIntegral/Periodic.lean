/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Topology.Instances.AddCircle.Lift

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Order.IntermediateValue

/-!
# Pushforwards of volume and Haar measure along circle maps

Let `p, q > 0` and let `φ : AddCircle p → AddCircle q` have a differentiable lift `F : ℝ → ℝ`
with `F (x + p) = F x + q` and `φ x = F x` for every real `x`. A lower bound `0 < c ≤ F'` gives
an upper bound on the pushforward of source volume by `c⁻¹` times target volume. An upper bound
`F' ≤ M` bounds target volume by `M` times this pushforward. Consequently any left inverse of `φ`
pushes target volume forward to at most `M` times source volume.

When `p = q = T`, the same constants work for normalized Haar measure. These bounds make
precomposition with a circle diffeomorphism whose lift satisfies `0 < c ≤ F' ≤ M` a bounded
isomorphism of `L²` of the circle (`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`).

Both volume bounds use the fundamental interval `(0, p]`. For the lower derivative bound, the
lift maps this interval bijectively onto `(F 0, F 0 + q]`, so change of variables applies.
The reverse bound needs only `F' ≤ M`. Even when `F` changes direction, each value strictly
between `F 0` and `F 0 + q` has a last preimage in the interval. There the derivative is
nonnegative, so the Jacobian estimate on the part of the preimage where `0 ≤ F'` suffices.

The same reading on a fundamental domain shows that maps of `AddCircle T × Y` lifted from
measure-preserving maps `f` of `ℝ × Y` commuting with `(s, y) ↦ (s + T, y)` preserve
`volume.prod ν`: both `(0, T] × Y` and its preimage under `f` are fundamental domains of these
translations, and an invariant set has the same measure in both.

The file also collects facts about interval integrals of periodic functions on `ℝ`, among them
the integrals of an almost-everywhere even `T`-periodic function `f` over whole periods; pointwise
evenness gives the hypothesis via `Filter.Eventually.of_forall`. Such a function is determined
almost everywhere by its values on `[0, T/2]`: the reflection `x ↦ T - x` carries `[0, T/2]` to
`[T/2, T]` and preserves `f` almost everywhere, so integrability on `[0, T/2]` gives
integrability over a period; and the integral over `[-T/2, T/2]`, which is the integral over a
period, is twice the integral over `[0, T/2]` (`intervalIntegral.integral_eq_two_smul_of_even`).
If `T ≠ 0` and `f` is not integrable on `[0, T/2]`, then `f` is not integrable from `t` to
`t + n T` for any integer `n ≠ 0`, and both sides of these identities are `0`.

The file also records the lattice `θℤ ⊂ ℝ`: for `θ > 0` the interval `[t, t + θ)` is a fundamental
domain for `θℤ`, so `θℤ` has covolume `θ`, and unfolding over `[t, t + θ)` gives Weil's formula
`∫_ℝ f = ∫_t^(t + θ) ∑_n f(x + n θ) dx` for `θℤ ⊂ ℝ`.

## Main declarations

* `AddCircle.map_volume_le_of_lift`: if `0 < c ≤ F'`, the pushforward of source volume is at
  most `c⁻¹` times target volume.
* `AddCircle.volume_le_smul_map_volume_of_lift`: if `F' ≤ M`, target volume is at most `M`
  times the pushforward of source volume.
* `AddCircle.map_volume_le_of_lift_of_leftInverse`: if `F' ≤ M`, a left inverse pushes target
  volume forward to at most `M` times source volume.
* `AddCircle.map_haarAddCircle_le_of_lift` and
  `AddCircle.map_haarAddCircle_le_of_lift_of_leftInverse` give the corresponding estimates
  for normalized Haar measure when the periods agree.
* `AddCircle.integral_deriv_smul_comp_of_lift` and
  `AddCircle.integral_haarAddCircle_deriv_smul_comp_of_lift`: the change of variables formula
  `∫ F' x • g (φ x) dx = ∫ g x dx` over the circle, for a lift with nonnegative derivative.
* `AddCircle.measurable_of_lift`: a map of `AddCircle T × Y` lifted from a measurable map of
  `ℝ × Y` is measurable.
* `AddCircle.measurePreserving_of_lift`: a measure-preserving map of `ℝ × Y` commuting with the
  translation by `T` of the first coordinate descends to a measure-preserving map of
  `AddCircle T × Y`.
* `TauCeti.isAddFundamentalDomain_Ico_op_zmultiples`: `[t, t + θ)` is a fundamental domain for
  the right translation action of `θℤ` on `ℝ`, the `Ico` companion of Mathlib's
  `isAddFundamentalDomain_Ioc'`.
* `TauCeti.isAddFundamentalDomain_Icc`: for a measure that vanishes on points, `[t, t + T]` is a
  fundamental domain for the action of `Tℤ` on `ℝ` by translation.
* `TauCeti.addCovolume_op_zmultiples`: the covolume of `θℤ` in `ℝ` is `θ`.
* `TauCeti.lintegral_eq_setLIntegral_Ico_tsum_add_zsmul`: Weil's formula
  `∫_ℝ f = ∫_t^(t + θ) ∑_n f(x + n θ) dx` for `θℤ ⊂ ℝ` and measurable `f : ℝ → [0, ∞]`.
* `Function.Periodic.eqOn_zero_of_intervalIntegral_eq_zero`: a continuous periodic function which
  is nonnegative over a period and has integral zero over a period vanishes inside that period.
* `Function.Periodic.eq_zero_of_tendsto_average_zero`: a continuous nonnegative periodic function
  whose averages over `[0, S]` tend to `0` as `S → ∞` vanishes.
* `Function.Periodic.eq_zero_of_integrableOn_Ioi`: a continuous periodic function which is
  integrable on a right half-line vanishes.
* `TauCeti.eq_zero_and_eq_zero_of_integrableOn_Ioi_norm_exp_smul_add_exp_smul_rpow`: if a power
  of the norm of `e^{irx} A + e^{isx} B`, `r ≠ s`, is integrable on a right half-line, then
  `A = 0` and `B = 0`.
* `Function.Periodic.intervalIntegral_deriv_eq_zero`: the derivative of a periodic function
  integrates to zero over one period if the function is continuous on the closed interval,
  differentiable in its interior, and its derivative is interval integrable.
* `Function.Periodic.intervalIntegral_neg_div_two_eq`: the integral of a `T`-periodic function
  over `[-T/2, T/2]` is its integral over `[0, T]`.
* `Function.Periodic.setLIntegral_Ioc_comp_int_mul`: for a nonzero integer `n`, the lower integral
  of `x ↦ f (n x)` over a period of a `T`-periodic function `f` is the lower integral of `f`.
* `Function.Periodic.intervalIntegral_comp_neg`: a `T`-periodic function and its reflection
  `x ↦ f (-x)` have the same integral over `[0, T]`.
* `Function.Periodic.intervalIntegral_smul_comp_two_mul`: if `f` has period `T` and
  `w x + w (x + T / 2) = 1`, then `∫₀ᵀ w(x) f(2x) dx = ½ ∫₀ᵀ f`.
* `Function.Periodic.intervalIntegrable_of_even`: an almost-everywhere even `T`-periodic function
  (`T ≠ 0`) which is interval integrable on `[0, T/2]` is interval integrable on every interval.
* `Function.Periodic.intervalIntegrable_comp_sub_left`: if a `T`-periodic function `f` (`T ≠ 0`) is
  interval integrable from `t` to `t + T`, then `x ↦ f (c - x)` is interval integrable on every
  interval, for every real `c`.
* `Function.Periodic.intervalIntegral_add_zsmul_eq'`: Mathlib's
  `Function.Periodic.intervalIntegral_add_zsmul_eq` without its integrability hypothesis.
* `Function.Periodic.intervalIntegral_eq_two_smul_of_even` and
  `Function.Periodic.intervalIntegral_add_int_mul_eq_of_even`: an almost-everywhere even
  `T`-periodic function integrates from `0` to `T` to twice, and from `t` to `t + n T` to `2 n`
  times, its integral from `0` to `T / 2`, with no integrability hypothesis.
* `Function.Periodic.intervalIntegral_add_int_mul_eq_add_of_even`: quasi-periodicity of the
  integral of an almost-everywhere even `T`-periodic function which is interval integrable on
  `[0, T/2]`.
* `intervalIntegral.integral_comp_fract`: reading a function modulo `1` does not change its
  integral over `[0, 1]`.
* `intervalIntegral.integral_add_nsmul_eq_geom_sum_smul`: if `f (x + T) = c • f x`, the integral
  of `f` over `m` periods is `1 + c + ⋯ + c ^ (m - 1)` times its integral over one period.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)] {F F' : ℝ → ℝ}

/-- Haar measure on the circle is the measure of the circle divided by its length `T`. -/
theorem haarAddCircle_eq_smul_volume :
    (haarAddCircle : Measure (AddCircle T)) = (ENNReal.ofReal T)⁻¹ • volume := by
  rw [volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.2 hT.out).ne' ENNReal.ofReal_ne_top, one_smul]

section Volume

variable {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)] {φ : AddCircle p → AddCircle q}

variable (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + p) = F x + q)
  (hφ : ∀ x : ℝ, φ x = F x)
include hF hper hφ

/-- **Pushforward bound for a circle map with derivative bounded below.** If the lift `F` of `φ`
satisfies `F (x + p) = F x + q` and `0 < c ≤ F'`, then `φ` pushes source volume forward to at
most `c⁻¹` times target volume. -/
theorem map_volume_le_of_lift {c : ℝ} (hc : 0 < c) (hcF : ∀ x, c ≤ F' x) :
    (volume : Measure (AddCircle p)).map φ ≤ (ENNReal.ofReal c)⁻¹ • volume := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hF fun x ↦ hc.trans_le (hcF x)
  rw [map_volume_eq_of_lift hFc.measurable hφ 0, zero_add,
    ← (AddCircle.measurePreserving_mk q (F 0)).map_eq,
    ← Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable]
  refine Measure.map_mono ?_ AddCircle.measurable_mk'
  refine (map_restrict_le_smul_restrict_image volume measurableSet_Ioc.nullMeasurableSet
    (fun x _ ↦ (hF x).hasFDerivAt.hasFDerivWithinAt) hmono.injective.injOn hc
    (fun x _ ↦ by simpa using (hcF x).trans (le_abs_self _))).trans ?_
  gcongr
  have hFp : F p = F 0 + q := by simpa using hper 0
  simpa only [hFp] using (hmono.strictMonoOn (Icc 0 p)).image_Ioc_subset

/-- **Reverse pushforward bound for a circle map with derivative bounded above.** If the
lift `F` satisfies `F (x + p) = F x + q` and `F' ≤ M`, target volume is at most `M` times
the pushforward of source volume along `φ`, even when `F` changes direction. -/
theorem volume_le_smul_map_volume_of_lift {M : ℝ} (hMF : ∀ x, F' x ≤ M) :
    (volume : Measure (AddCircle q)) ≤
      ENNReal.ofReal M • (volume : Measure (AddCircle p)).map φ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hFp : F p = F 0 + q := by simpa using hper 0
  rw [map_volume_eq_of_lift hFc.measurable hφ 0, zero_add,
    ← Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    ← (AddCircle.measurePreserving_mk q (F 0)).map_eq, ← hFp, ← restrict_Ioo_eq_restrict_Ioc]
  refine Measure.map_mono (Measure.le_iff.2 fun s hs ↦ ?_) AddCircle.measurable_mk'
  rw [Measure.restrict_apply hs, _root_.smul_apply, Measure.map_apply hFc.measurable hs,
    Measure.restrict_apply (hFc.measurable hs), smul_eq_mul]
  let A := (F ⁻¹' s ∩ Ioc 0 p) ∩ {x | 0 ≤ F' x}
  have hderiv : deriv F = F' := funext fun x ↦ (hF x).deriv
  have hm : Measurable F' := hderiv ▸ measurable_deriv F
  have hA : MeasurableSet A := ((hFc.measurable hs).inter measurableSet_Ioc).inter
    (measurableSet_le measurable_const hm)
  -- At the last crossing the lift has a local minimum on the right.
  have hsub : s ∩ Ioo (F 0) (F p) ⊆ F '' A := by
    rintro y ⟨hy, h₀, hp'⟩
    obtain ⟨x, hx, hxy, hlast⟩ :=
      hFc.continuousOn.exists_last_eq_of_le_of_le hp.out.le h₀.le hp'.le
    have hx₀ := hx.1.lt_of_ne (by rintro rfl; exact h₀.ne hxy)
    have hxp := hx.2.lt_of_ne (by rintro rfl; exact hp'.ne hxy.symm)
    refine ⟨x, ⟨⟨by rwa [mem_preimage, hxy], hx₀, hx.2⟩, ?_⟩, hxy⟩
    have hmin : IsLocalMinOn F (Ici x) x := by
      filter_upwards [Icc_mem_nhdsGE hxp] with z hz
      rw [hxy]
      exact hlast z hz
    exact hmin.hasDerivWithinAt_Ici_nonneg (hF x).hasDerivWithinAt
  calc
    _ ≤ volume (F '' A) := measure_mono hsub
    _ ≤ ∫⁻ x in A, ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (F' x)).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hA
        fun x _ ↦ (hF x).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal M :=
      setLIntegral_mono' hA fun x hx ↦ by
        have hnonneg : 0 ≤ F' x := hx.2
        apply ENNReal.ofReal_le_ofReal
        simpa [abs_of_nonneg hnonneg] using hMF x
    _ = ENNReal.ofReal M * volume A := setLIntegral_const A _
    _ ≤ _ := by gcongr; exact inter_subset_left

omit hF hp hq in
/-- For a nonzero target period, a continuous degree-one lift makes `φ` a quotient map,
so any left inverse is measurable. -/
private theorem measurable_of_lift_of_leftInverse (hq₀ : q ≠ 0) (hFc : Continuous F)
    {ψ : AddCircle q → AddCircle p} (hψφ : Function.LeftInverse ψ φ) : Measurable ψ := by
  have hquot := isQuotientMap_of_lift hq₀ hFc hper hφ
  exact (hquot.continuous_iff.2 (by rw [hψφ.comp_eq_id]; exact continuous_id)).measurable

/-- If the lift `F` of `φ` satisfies `F (x + p) = F x + q` and `F' ≤ M`, any left inverse `ψ` of
`φ` pushes target volume forward to at most `M` times source volume. -/
theorem map_volume_le_of_lift_of_leftInverse {M : ℝ}
    (hMF : ∀ x, F' x ≤ M) {ψ : AddCircle q → AddCircle p}
    (hψφ : Function.LeftInverse ψ φ) :
    (volume : Measure (AddCircle q)).map ψ ≤ ENNReal.ofReal M • volume := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hψ := measurable_of_lift_of_leftInverse hper hφ hq.out.ne' hFc hψφ
  calc (volume : Measure (AddCircle q)).map ψ
      ≤ (ENNReal.ofReal M • (volume : Measure (AddCircle p)).map φ).map ψ :=
        Measure.map_mono (volume_le_smul_map_volume_of_lift hF hper hφ hMF) hψ
    _ = ENNReal.ofReal M • volume := by
        rw [Measure.map_smul _ hψ.aemeasurable,
          Measure.map_map hψ (continuous_of_lift hFc hφ).measurable, hψφ.comp_eq_id,
          Measure.map_id]

end Volume

section Pushforward

variable {φ : AddCircle T → AddCircle T}
variable (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + T) = F x + T)
  (hφ : ∀ x : ℝ, φ x = F x)
include hF hper hφ

/-- The `haarAddCircle` form of `AddCircle.map_volume_le_of_lift`. -/
theorem map_haarAddCircle_le_of_lift {c : ℝ} (hc : 0 < c) (hcF : ∀ x, c ≤ F' x) :
    (haarAddCircle : Measure (AddCircle T)).map φ ≤ (ENNReal.ofReal c)⁻¹ • haarAddCircle := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  rw [haarAddCircle_eq_smul_volume, Measure.map_smul _
    (continuous_of_lift hFc hφ).measurable.aemeasurable, smul_comm]
  gcongr
  exact map_volume_le_of_lift hF hper hφ hc hcF

/-- The `haarAddCircle` form of `AddCircle.map_volume_le_of_lift_of_leftInverse`. -/
theorem map_haarAddCircle_le_of_lift_of_leftInverse {M : ℝ}
    (hMF : ∀ x, F' x ≤ M) {ψ : AddCircle T → AddCircle T}
    (hψφ : Function.LeftInverse ψ φ) :
    (haarAddCircle : Measure (AddCircle T)).map ψ ≤ ENNReal.ofReal M • haarAddCircle := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hψ := measurable_of_lift_of_leftInverse hper hφ hT.out.ne' hFc hψφ
  rw [haarAddCircle_eq_smul_volume,
    Measure.map_smul _ hψ.aemeasurable,
    smul_comm]
  gcongr
  exact map_volume_le_of_lift_of_leftInverse hF hper hφ hMF hψφ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Change of variables along a circle map.** If the lift `F` of `φ` has nonnegative derivative
`F'`, read on the circle as `f'`, then `∫ f' x • g (φ x) dx = ∫ g x dx` over the circle, for every
function `g`. -/
theorem integral_deriv_smul_comp_of_lift (hpos : ∀ x, 0 ≤ F' x) {f' : AddCircle T → ℝ}
    (hf' : ∀ x : ℝ, f' x = F' x) (g : AddCircle T → E) :
    ∫ x, f' x • g (φ x) = ∫ x, g x := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  rw [← AddCircle.intervalIntegral_preimage T 0, ← AddCircle.intervalIntegral_preimage T (F 0),
    ← hper, zero_add]
  simp only [hf', hφ]
  exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := fun y : ℝ ↦ g y)
    hFc.continuousOn (fun x _ ↦ hF x) fun x _ ↦ hpos x

/-- The `haarAddCircle` form of `AddCircle.integral_deriv_smul_comp_of_lift`. -/
theorem integral_haarAddCircle_deriv_smul_comp_of_lift (hpos : ∀ x, 0 ≤ F' x)
    {f' : AddCircle T → ℝ} (hf' : ∀ x : ℝ, f' x = F' x) (g : AddCircle T → E) :
    ∫ x, f' x • g (φ x) ∂haarAddCircle = ∫ x, g x ∂haarAddCircle := by
  rw [haarAddCircle_eq_smul_volume, integral_smul_measure, integral_smul_measure,
    integral_deriv_smul_comp_of_lift hF hper hφ hpos hf' g]

end Pushforward

section Descent

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- The action of `ℤ` on `ℝ × Y` by translating the first coordinate by multiples of `T`. -/
private abbrev translateAction (T : ℝ) (Y : Type*) : AddAction ℤ (ℝ × Y) where
  vadd n x := (x.1 + n • T, x.2)
  zero_vadd x := by simp [HVAdd.hVAdd]
  add_vadd m n x := by
    simp only [HVAdd.hVAdd, Prod.mk.injEq, and_true]
    rw [add_zsmul]
    ring

/-- A map of `AddCircle T × Y` lifted from a measurable map of `ℝ × Y` is measurable. -/
theorem measurable_of_lift {f : ℝ × Y → ℝ × Y} (hf : Measurable f)
    {g : AddCircle T × Y → AddCircle T × Y}
    (hg : ∀ x : ℝ × Y, g ((x.1 : AddCircle T), x.2) = (((f x).1 : AddCircle T), (f x).2)) :
    Measurable g := by
  -- `g = π ∘ f ∘ σ` for the measurable section `σ` of the projection `π` with values in
  -- `(0, T] × Y`.
  have hσ : Measurable fun z : AddCircle T × Y ↦ ((equivIoc T 0 z.1 : ℝ), z.2) :=
    ((measurable_subtypeVal.comp (measurableEquivIoc T 0).measurable).comp
      measurable_fst).prodMk measurable_snd
  convert (AddCircle.measurable_mk'.prodMap measurable_id).comp (hf.comp hσ) using 1
  funext ⟨θ, y⟩
  simpa [Prod.map] using hg ((equivIoc T 0 θ : ℝ), y)

/-- **Descent of measure-preserving maps to `AddCircle T × Y`.** Let `f` be a map of `ℝ × Y`
preserving `volume.prod ν` and commuting with the translation `(s, y) ↦ (s + T, y)`. Then the map
`g` it induces on `AddCircle T × Y`, characterized by `g ([s], y) = [f (s, y)]`, preserves
`volume.prod ν`. -/
theorem measurePreserving_of_lift [SFinite ν] {f : ℝ × Y → ℝ × Y}
    (hf : MeasurePreserving f (volume.prod ν) (volume.prod ν))
    (hfT : ∀ x : ℝ × Y, f (x.1 + T, x.2) = ((f x).1 + T, (f x).2))
    {g : AddCircle T × Y → AddCircle T × Y}
    (hg : ∀ x : ℝ × Y, g ((x.1 : AddCircle T), x.2) = (((f x).1 : AddCircle T), (f x).2)) :
    MeasurePreserving g (volume.prod ν) (volume.prod ν) := by
  -- Read the measure of a set of `AddCircle T × Y` on the fundamental domain `F = (0, T] × Y` of
  -- the translations, and compare `F` with the second fundamental domain `f ⁻¹' F`.
  set π : ℝ × Y → AddCircle T × Y := Prod.map (↑) id
  have hπm : Measurable π := AddCircle.measurable_mk'.prodMap measurable_id
  have hgπ (x : ℝ × Y) : g (π x) = π (f x) := hg x
  set F : Set (ℝ × Y) := Ioc 0 T ×ˢ univ
  have hFm : MeasurableSet F := measurableSet_Ioc.prod MeasurableSet.univ
  have hπ : MeasurePreserving π ((volume.prod ν).restrict F) (volume.prod ν) := by
    have := (AddCircle.measurePreserving_mk T 0).prod (MeasurePreserving.id ν)
    rwa [zero_add, Measure.restrict_prod_eq_prod_univ] at this
  have hgm := measurable_of_lift hf.measurable hg
  refine ⟨hgm, Measure.ext fun E hE ↦ ?_⟩
  let := translateAction T Y
  have hvadd (n : ℤ) (x : ℝ × Y) : n +ᵥ x = (x.1 + n • T, x.2) := rfl
  have : MeasurableConstVAdd ℤ (ℝ × Y) :=
    ⟨fun n ↦ (measurable_fst.add_const _).prodMk measurable_snd⟩
  have : VAddInvariantMeasure ℤ (ℝ × Y) (volume.prod ν) := ⟨fun n s hs ↦
    ((measurePreserving_add_right volume (n • T)).prod (MeasurePreserving.id ν)).measure_preimage
      hs.nullMeasurableSet⟩
  have hFdom : IsAddFundamentalDomain ℤ F (volume.prod ν) := by
    refine .mk' hFm.nullMeasurableSet fun x ↦ ?_
    simpa [hvadd, F, zero_add] using existsUnique_add_zsmul_mem_Ioc hT.out x.1 0
  have hfF : IsAddFundamentalDomain ℤ (f ⁻¹' F) (volume.prod ν) := by
    refine .mk' (hf.measurable hFm).nullMeasurableSet fun x ↦ ?_
    simp only [mem_preimage, hvadd, zsmul_eq_mul, TauCeti.apply_add_int_mul_of_apply_add hfT]
    simpa [F] using existsUnique_add_zsmul_mem_Ioc hT.out (f x).1 0
  have hπv (n : ℤ) (x : ℝ × Y) : π (n +ᵥ x) = π x := by
    obtain ⟨s, y⟩ := x
    simp [hvadd, π]
  have hinv (S : Set (AddCircle T × Y)) (n : ℤ) :
      (fun x ↦ n +ᵥ x) ⁻¹' (π ⁻¹' S) = π ⁻¹' S := by
    ext x
    simp only [mem_preimage, hπv]
  have hEm : MeasurableSet (π ⁻¹' E) := hπm hE
  rw [Measure.map_apply hgm hE, ← hπ.measure_preimage (hgm hE).nullMeasurableSet,
    ← hπ.measure_preimage hE.nullMeasurableSet, Measure.restrict_apply (hπm (hgm hE)),
    Measure.restrict_apply hEm, hFdom.measure_set_eq hfF (hπm (hgm hE)) (hinv _)]
  have : π ⁻¹' (g ⁻¹' E) ∩ f ⁻¹' F = f ⁻¹' (π ⁻¹' E ∩ F) := by
    ext x
    simp [hgπ]
  rw [this, hf.measure_preimage (hEm.inter hFm).nullMeasurableSet]

end Descent

end AddCircle

/-! ### The lattice `θℤ ⊂ ℝ` -/

namespace TauCeti

/-- **`[t, t + θ)` is a fundamental domain for `θℤ` acting on `ℝ` by right translation.**

Adapted from Mathlib's `isAddFundamentalDomain_Ioc'`
(`Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean`), with `Ioc` replaced by `Ico`. -/
theorem isAddFundamentalDomain_Ico_op_zmultiples {θ : ℝ} (hθ : 0 < θ) (t : ℝ)
    (μ : Measure ℝ := by volume_tac) :
    IsAddFundamentalDomain (AddSubgroup.op <| .zmultiples θ) (Ico t (t + θ)) μ := by
  refine IsAddFundamentalDomain.mk' nullMeasurableSet_Ico fun x => ?_
  refine (intEquivOpZMultiples (not_isOfFinAddOrder_of_isAddTorsionFree hθ.ne')).bijective
    |>.existsUnique_iff.2 ?_
  simpa using existsUnique_add_zsmul_mem_Ico hθ x t

/-- For a measure that vanishes on points, the closed interval `[t, t + T]` is a fundamental
domain for `Tℤ` acting on `ℝ` by translation: its translates overlap only in endpoints. This is the
compact companion of Mathlib's `isAddFundamentalDomain_Ioc`. -/
theorem isAddFundamentalDomain_Icc {T : ℝ} (hT : 0 < T) (t : ℝ)
    (μ : Measure ℝ := by volume_tac) [NullSingletonClass μ] :
    IsAddFundamentalDomain (AddSubgroup.zmultiples T) (Icc t (t + T)) μ := by
  refine .of_disjoint_vadd_sdiff (t := {t}) nullMeasurableSet_Icc
    ((isAddFundamentalDomain_Ioc hT t μ).ae_covers.mono fun x ⟨g, hg⟩ ↦
      ⟨g, Ioc_subset_Icc_self hg⟩) (fun g ↦ by simp) ?_
  rintro ⟨-, n, rfl⟩ hn
  rw [Icc_sdiff_left, disjoint_left]
  rintro - ⟨x, hx, rfl⟩ hx'
  have h := (existsUnique_add_zsmul_mem_Ioc hT x t).unique (y₁ := n) (y₂ := 0)
    (by simpa [AddSubgroup.vadd_def, add_comm] using hx') (by simpa using hx)
  exact hn (by simp [h])

/-- **The covolume of `θℤ` in `ℝ` is `θ`** for Lebesgue measure. -/
@[simp]
theorem addCovolume_op_zmultiples {θ : ℝ} (hθ : 0 < θ) :
    addCovolume (AddSubgroup.op <| .zmultiples θ) ℝ volume = ENNReal.ofReal θ := by
  rw [(isAddFundamentalDomain_Ico_op_zmultiples hθ 0 volume).covolume_eq_volume volume,
    Real.volume_Ico]
  simp

/-- **Weil's formula for `θℤ ⊂ ℝ`**: `∫_ℝ f = ∫_t^(t + θ) ∑_n f(x + n θ) dx` for `θ > 0` and
measurable `f : ℝ → [0, ∞]`. -/
theorem lintegral_eq_setLIntegral_Ico_tsum_add_zsmul {θ : ℝ} (hθ : 0 < θ) (t : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ x in Ico t (t + θ), ∑' n : ℤ, f (x + n • θ) := by
  have : Fact (0 < θ) := ⟨hθ⟩
  rw [(isAddFundamentalDomain_Ico_op_zmultiples hθ t volume).lintegral_eq_tsum'',
    ← lintegral_tsum (f := fun g x => f (g +ᵥ x)) fun g =>
      (hf.comp (measurable_const_vadd _)).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_
  rw [← QuotientAddGroup.automorphize_mk, AddCircle.automorphize_coe]

end TauCeti

/-- A continuous `T`-periodic function which is nonnegative on `[a, a + T]` and whose integral over
a period vanishes, vanishes on `(a, a + T)`. -/
theorem Function.Periodic.eqOn_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic f T) (hf : Continuous f) {a : ℝ}
    (hnn : ∀ t ∈ Icc a (a + T), 0 ≤ f t) (hint : ∫ t in 0..T, f t = 0) :
    EqOn f 0 (Ioo a (a + T)) := by
  intro t ht
  have hab : a ≤ a + T := (ht.1.trans ht.2).le
  have hint' : ∫ t in a..a + T, f t = 0 := by
    rw [hper.intervalIntegral_add_eq a 0, zero_add]
    exact hint
  have hzero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_Ioc.union measurableSet_Ioc) fun t ht ↦ by
      rcases ht with ht | ht
      · exact hnn t (Ioc_subset_Icc_self ht)
      · exact absurd (ht.1.trans_le ht.2) (not_lt.mpr hab))
    (hf.intervalIntegrable _ _)).mp hint'
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
    (fun t ht ↦ Or.inl (Ioo_subset_Ioc_self ht)) hzero) isOpen_Ioo hf.continuousOn
    continuousOn_const ht

/-- By periodicity, the integral of a `T`-periodic function over `[-T/2, T/2]` is its integral
over the period `[0, T]`. -/
theorem Function.Periodic.intervalIntegral_neg_div_two_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T) :
    ∫ t in -T / 2..T / 2, f t = ∫ t in 0..T, f t := by
  have h := hf.intervalIntegral_add_eq (-T / 2) 0
  rwa [zero_add, show -T / 2 + T = T / 2 by ring] at h

/-- **Integer dilations preserve integrals over a period.** For a `T`-periodic function
`f : ℝ → [0, ∞]`, measurable or not, and a nonzero integer `n`, the function `x ↦ f (n x)` has the
same integral over any period `(t, t + T]` as `f`. -/
theorem Function.Periodic.setLIntegral_Ioc_comp_int_mul {f : ℝ → ℝ≥0∞} {T : ℝ}
    (hf : Periodic f T) {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    ∫⁻ x in Ioc t (t + T), f (n * x) = ∫⁻ x in Ioc t (t + T), f x := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty (show ¬t < t + T by linarith)]
  -- The dilation `x ↦ n x` descends to the map `y ↦ n • y` of the circle `ℝ / Tℤ`, which
  -- preserves its Haar measure.
  have : Fact (0 < T) := ⟨hT⟩
  have h₁ : ∀ x : ℝ, f (n * x) = hf.lift (n • (x : AddCircle T)) := fun x ↦ by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Periodic.lift_coe]
  calc ∫⁻ x in Ioc t (t + T), f (n * x)
      = ∫⁻ x in Ioc t (t + T), hf.lift (n • (x : AddCircle T)) := by simp_rw [h₁]
    _ = ∫⁻ y : AddCircle T, hf.lift (n • y) :=
      AddCircle.lintegral_preimage T t (fun y ↦ hf.lift (n • y))
    _ = ∫⁻ y : AddCircle T, hf.lift y := AddCircle.lintegral_comp_zsmul hf.lift hn
    _ = ∫⁻ x in Ioc t (t + T), f x := by
      rw [← AddCircle.lintegral_preimage T t]
      simp only [Periodic.lift_coe]

namespace Function.Periodic

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {T : ℝ}

/-- An almost-everywhere even `T`-periodic function (`T ≠ 0`) that is interval integrable from
`0` to `T / 2` is interval integrable over every interval. -/
theorem intervalIntegrable_of_even (hper : Periodic f T) (heven : ∀ᵐ x, f (-x) = f x)
    (hT : T ≠ 0) (hf : IntervalIntegrable f volume 0 (T / 2)) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hfun : (fun x ↦ f (T - x)) =ᵐ[volume] f :=
    heven.mono fun x hx ↦ by simp only [sub_eq_neg_add, hper (-x), hx]
  have h2 : IntervalIntegrable f volume (T / 2) T := by
    have h := (hf.comp_sub_left T).congr_ae (ae_restrict_of_ae hfun)
    rw [sub_half, sub_zero] at h
    exact h.symm
  exact hper.intervalIntegrable₀ hT (hf.trans h2) a b

/-- If a `T`-periodic function `f` (`T ≠ 0`) is interval integrable from `t` to `t + T`, then for
every real `c` the function `x ↦ f (c - x)` is interval integrable over every interval. -/
theorem intervalIntegrable_comp_sub_left {t : ℝ} (hper : Periodic f T) (hT : T ≠ 0)
    (hf : IntervalIntegrable f volume t (t + T)) (c a b : ℝ) :
    IntervalIntegrable (fun x ↦ f (c - x)) volume a b := by
  simpa only [sub_sub_cancel] using
    (hper.intervalIntegrable hT hf (c - a) (c - b)).comp_sub_left c

variable [NormedSpace ℝ E]

/-- The integral of the derivative of a periodic function over one period vanishes if the
function is continuous on the closed integration interval, differentiable in its interior,
and its derivative is interval integrable. -/
theorem intervalIntegral_deriv_eq_zero [CompleteSpace E]
    (hper : Periodic f T) {a : ℝ} (hcont : ContinuousOn f (uIcc a (a + T)))
    (hderiv : ∀ x ∈ uIoo a (a + T), DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a (a + T)) :
    (∫ x in a..a + T, deriv f x) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub_uIoo hcont hderiv hint]
  exact sub_eq_zero.mpr (hper a)

/-- A `T`-periodic function and its reflection `x ↦ f (-x)` have the same integral over the period
`[0, T]`. -/
theorem intervalIntegral_comp_neg (hper : Periodic f T) :
    ∫ x in (0 : ℝ)..T, f (-x) = ∫ x in (0 : ℝ)..T, f x := by
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  simpa using hper.intervalIntegral_add_eq (-T) 0

/-- If `f` has period `T`, the weight `w` satisfies `w x + w (x + T / 2) = 1`, and
`w x • f (2 * x)` is interval integrable on `[0, T]`, then the integral of `w x • f (2 * x)` over
`[0, T]` is half the integral of `f` over `[0, T]`. -/
theorem intervalIntegral_smul_comp_two_mul {R : Type*} [Semiring R] [Module R E] {w : ℝ → R}
    (hper : Periodic f T) (hw : ∀ x, w x + w (x + T / 2) = 1)
    (hint : IntervalIntegrable (fun x ↦ w x • f (2 * x)) volume 0 T) :
    ∫ x in (0 : ℝ)..T, w x • f (2 * x) = (2 : ℝ)⁻¹ • ∫ x in (0 : ℝ)..T, f x := by
  -- The two halves of the interval carry the same values of `f (2 * x)`, with weights that add up
  -- to `1`.
  have hmem : T / 2 ∈ uIcc 0 T := by
    rcases le_total 0 T with h | h
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
  have h₁ := hint.mono_set (uIcc_subset_uIcc_left hmem)
  have h₂ := hint.mono_set (uIcc_subset_uIcc_right hmem)
  have hshift (x : ℝ) : w (x + T / 2) • f (2 * (x + T / 2)) = w (x + T / 2) • f (2 * x) := by
    rw [mul_add, mul_div_cancel₀ T two_ne_zero, hper (2 * x)]
  have h₂' := h₂.comp_add_right (T / 2)
  have h₃ := intervalIntegral.integral_comp_add_right (a := 0) (b := T / 2)
    (fun x ↦ w x • f (2 * x)) (T / 2)
  simp only [hshift, sub_self, sub_half, zero_add, add_halves] at h₂' h₃
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← h₃,
    ← intervalIntegral.integral_add h₁ h₂']
  simp only [← add_smul, hw, one_smul]
  rw [intervalIntegral.integral_comp_mul_left f two_ne_zero, mul_zero,
    mul_div_cancel₀ T two_ne_zero]

/-- Version of `Function.Periodic.intervalIntegral_add_zsmul_eq` without the integrability
hypothesis: if `f` is not interval integrable over one period, it is not interval integrable over
`n` periods for `n ≠ 0`, and both sides are `0`. -/
theorem intervalIntegral_add_zsmul_eq' (hper : Periodic f T) (n : ℤ) (t : ℝ) :
    ∫ x in t..t + n • T, f x = n • ∫ x in t..t + T, f x := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases h : IntervalIntegrable f volume t (t + T)
  · exact hper.intervalIntegral_add_zsmul_eq n t (hper.intervalIntegrable hT h)
  · rw [intervalIntegral.integral_undef h, smul_zero]
    exact intervalIntegral.integral_undef fun hI ↦
      h ((hper.zsmul n).intervalIntegrable (smul_ne_zero hn hT) hI _ _)

/-- An almost-everywhere even `T`-periodic function integrates from `0` to `T` to twice its
integral from `0` to `T / 2`; no integrability hypothesis is needed. -/
theorem intervalIntegral_eq_two_smul_of_even (hper : Periodic f T)
    (heven : ∀ᵐ x, f (-x) = f x) :
    ∫ x in (0 : ℝ)..T, f x = (2 : ℝ) • ∫ x in (0 : ℝ)..T / 2, f x := by
  rw [← hper.intervalIntegral_neg_div_two_eq, neg_div,
    intervalIntegral.integral_eq_two_smul_of_even heven]

/-- An almost-everywhere even `T`-periodic function integrates over `n` periods, from `t` to
`t + n T`, to `2 n` times its integral from `0` to `T / 2`; no integrability hypothesis is
needed. -/
theorem intervalIntegral_add_int_mul_eq_of_even (hper : Periodic f T)
    (heven : ∀ᵐ x, f (-x) = f x) (t : ℝ) (n : ℤ) :
    ∫ x in t..t + n * T, f x = (2 * (n : ℝ)) • ∫ x in (0 : ℝ)..T / 2, f x := by
  rw [← zsmul_eq_mul, hper.intervalIntegral_add_zsmul_eq' n t, hper.intervalIntegral_add_eq t 0,
    zero_add, hper.intervalIntegral_eq_two_smul_of_even heven, ← Int.cast_smul_eq_zsmul ℝ n,
    smul_smul, mul_comm (n : ℝ) 2]

/-- **Quasi-periodicity** of the integral of an almost-everywhere even `T`-periodic function that
is interval integrable from `0` to `T / 2`: adding `n` periods to the upper limit adds `2 n` times
the integral over `[0, T / 2]`. -/
theorem intervalIntegral_add_int_mul_eq_add_of_even (hper : Periodic f T)
    (heven : ∀ᵐ x, f (-x) = f x) (hf : IntervalIntegrable f volume 0 (T / 2)) (a x : ℝ) (n : ℤ) :
    ∫ θ in a..x + n * T, f θ =
      (∫ θ in a..x, f θ) + (2 * (n : ℝ)) • ∫ θ in (0 : ℝ)..T / 2, f θ := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hint := hper.intervalIntegrable_of_even heven hT hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a x) (hint x _),
    hper.intervalIntegral_add_int_mul_eq_of_even heven x n]

/-- A continuous nonnegative periodic function whose averages over `[0, S]` tend to `0` as `S → ∞`
vanishes. -/
theorem eq_zero_of_tendsto_average_zero {g : ℝ → ℝ} (hper : Periodic g T) (hT : T ≠ 0)
    (hg : Continuous g) (hnn : ∀ s, 0 ≤ g s)
    (hlim : Tendsto (fun S : ℝ ↦ S⁻¹ * ∫ s in 0..S, g s) atTop (𝓝 0)) : g = 0 := by
  wlog hpos : 0 < T generalizing T
  · exact this hper.neg (neg_ne_zero.2 hT) (neg_pos.2 (hT.lt_or_gt.resolve_right hpos))
  -- The average over `n` periods is the average over one period.
  have hint : T⁻¹ * ∫ s in 0..T, g s = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (hlim.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos))
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h := hper.intervalIntegral_add_zsmul_eq' n 0
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Function.comp_apply, h]
    field_simp
  funext s
  exact hper.eqOn_zero_of_intervalIntegral_eq_zero hg (a := s - T / 2) (fun t _ ↦ hnn t)
    ((mul_eq_zero.1 hint).resolve_left (inv_ne_zero hT)) ⟨by linarith, by linarith⟩

omit [NormedSpace ℝ E] in
/-- A continuous periodic function that is integrable on a right half-line vanishes. -/
theorem eq_zero_of_integrableOn_Ioi (hper : Periodic f T) (hT : T ≠ 0) (hf : Continuous f) {a : ℝ}
    (hint : IntegrableOn f (Ioi a)) : f = 0 := by
  have h : (fun s ↦ ‖f s‖) = 0 := by
    refine eq_zero_of_tendsto_average_zero (hper.comp norm) hT hf.norm (fun s ↦ norm_nonneg _) ?_
    have hi (b c : ℝ) : IntervalIntegrable (fun s ↦ ‖f s‖) volume b c :=
      hf.norm.intervalIntegrable b c
    have hlim := (intervalIntegral_tendsto_integral_Ioi a hint.norm tendsto_id).const_add
      (∫ s in 0..a, ‖f s‖)
    simpa using tendsto_inv_atTop_zero.mul (hlim.congr fun S ↦
      intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a S))
  exact funext fun s ↦ norm_eq_zero.mp (congrFun h s)

end Function.Periodic

/-- **Reading a function modulo `1` keeps its integral over `[0, 1]`.** The functions
`t ↦ g (Int.fract t)` and `g` agree on `[0, 1)`, hence almost everywhere on `[0, 1]`. -/
theorem intervalIntegral.integral_comp_fract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ t in (0 : ℝ)..1, g (Int.fract t) = ∫ t in (0 : ℝ)..1, g t := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ico_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by rw [Int.fract_eq_self.2 ht]

/-- **A combination of two distinct oscillating exponentials with an integrable power of its norm on
a right half-line vanishes**: if `‖e^{irx} A + e^{isx} B‖ ^ p` is integrable on `(a, ∞)` for some
`p ≥ 0`, and `r ≠ s`, then `A = 0` and `B = 0`. -/
theorem TauCeti.eq_zero_and_eq_zero_of_integrableOn_Ioi_norm_exp_smul_add_exp_smul_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A B : E} {a p r s : ℝ} (hp : 0 ≤ p) (hrs : r ≠ s)
    (hint : IntegrableOn (fun x : ℝ ↦ ‖Complex.exp (r * x * Complex.I) • A +
      Complex.exp (s * x * Complex.I) • B‖ ^ p) (Ioi a)) : A = 0 ∧ B = 0 := by
  have hd : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  -- dividing by `e^{irx}` leaves a function of period `2π / (s - r)`
  have hnorm (x : ℝ) : ‖Complex.exp (r * x * Complex.I) • A + Complex.exp (s * x * Complex.I) • B‖ =
      ‖A + Complex.exp ((s - r : ℝ) * x * Complex.I) • B‖ := by
    rw [show (s : ℂ) * x * Complex.I = r * x * Complex.I + (s - r : ℝ) * x * Complex.I by
      push_cast; ring, Complex.exp_add, mul_smul, ← smul_add, norm_smul, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [hnorm] at hint
  have hper : Function.Periodic
      (fun x : ℝ ↦ ‖A + Complex.exp ((s - r : ℝ) * x * Complex.I) • B‖ ^ p)
      (2 * Real.pi / (s - r)) := fun x ↦ by
    have hx : ((s - r : ℝ) : ℂ) * ((x + 2 * Real.pi / (s - r) : ℝ) : ℂ) * Complex.I =
        (s - r : ℝ) * x * Complex.I + 2 * Real.pi * Complex.I := by
      rw [← Complex.ofReal_mul, mul_add, mul_div_cancel₀ _ hd]
      push_cast
      ring
    simp only [hx, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hzero (x : ℝ) : A + Complex.exp ((s - r : ℝ) * x * Complex.I) • B = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp (congrFun
      (hper.eq_zero_of_integrableOn_Ioi (div_ne_zero Real.two_pi_pos.ne' hd)
        (Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hp) hint) x)).1
  -- at `x = 0` this is `A + B`, and at `x = π / (s - r)` it is `A - B`
  have h0 : A + B = 0 := by simpa using hzero 0
  have h1 : A - B = 0 := by
    have h := hzero (Real.pi / (s - r))
    rwa [← Complex.ofReal_mul, mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I, neg_one_smul,
      ← sub_eq_add_neg] at h
  have hA : A = 0 := by
    have h : (2 : ℂ) • A = (A + B) + (A - B) := by rw [two_smul]; abel
    rw [h0, h1, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  exact ⟨hA, by simpa [hA] using h0⟩

/-- **Integrals of a function with a multiplier over several periods.** If `f (x + T) = c • f x`
for every `x`, then the integral of `f` over the `m` periods `[t, t + m T]` is
`1 + c + ⋯ + c ^ (m - 1)` times its integral over `[t, t + T]`. No integrability hypothesis is
needed: if `f` is not interval integrable on `[t, t + T]`, then for `m ≥ 1` it is not interval
integrable on `[t, t + m T]`, and both sides are `0`. -/
theorem intervalIntegral.integral_add_nsmul_eq_geom_sum_smul {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {f : ℝ → E} {T : ℝ} {c : 𝕜} (hf : ∀ x, f (x + T) = c • f x)
    (t : ℝ) (m : ℕ) :
    ∫ x in t..t + m • T, f x = (∑ j ∈ Finset.range m, c ^ j) • ∫ x in t..t + T, f x := by
  have hpow (j : ℕ) (x : ℝ) : f (x + j • T) = c ^ j • f x := by
    induction j generalizing x with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ← add_assoc, hf, ih, ← mul_smul, ← pow_succ']
  have hpiece (j : ℕ) :
      ∫ x in t + j • T..t + (j + 1) • T, f x = c ^ j • ∫ x in t..t + T, f x := by
    rw [← intervalIntegral.integral_smul, succ_nsmul, ← add_assoc, add_right_comm t,
      ← intervalIntegral.integral_comp_add_right f (j • T)]
    exact intervalIntegral.integral_congr fun x _ ↦ hpow j x
  rw [Finset.sum_smul]
  by_cases hint : IntervalIntegrable f volume t (t + T)
  · have hint' (j : ℕ) : IntervalIntegrable f volume (t + j • T) (t + (j + 1) • T) := by
      have h := (hint.smul (c ^ j)).comp_sub_right (j • T)
      rw [succ_nsmul, ← add_assoc, add_right_comm t]
      refine h.congr fun x _ ↦ ?_
      simp only [Pi.smul_apply]
      rw [← hpow, sub_add_cancel]
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j ↦ t + j • T) (n := m) fun j _ ↦ hint' j
    simp only [zero_nsmul, add_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ hpiece j
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [intervalIntegral.integral_undef hint]
    simp only [smul_zero, Finset.sum_const_zero]
    refine intervalIntegral.integral_undef fun h ↦ hint (h.mono_set ?_)
    have hT : t + T ∈ Set.uIcc t (t + m • T) := by
      rw [nsmul_eq_mul, Set.mem_uIcc]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rcases le_total 0 T with hT | hT
      · exact Or.inl ⟨by linarith, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, by linarith⟩
    exact Set.uIcc_subset_uIcc Set.left_mem_uIcc hT
