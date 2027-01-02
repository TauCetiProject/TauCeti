/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# `Lᵖ` membership at an intermediate exponent

A function lying in both `L^{p₀}` and `L^{p₁}` lies in `Lᵖ` for every `0 < p₀ ≤ p ≤ p₁`, on an
arbitrary measure space (`MeasureTheory.MemLp.of_le_of_le`).

This inclusion `L^{p₀} ∩ L^{p₁} ⊆ Lᵖ` for `0 < p₀ ≤ p ≤ p₁` is what lets an operator bounded
into two `Lᵖ` spaces be compared with its values in the intermediate space, as in the Riesz–Thorin
theorem.

Quantitatively, the `Lᵖ` norms are logarithmically convex in `1 / p`: if
`1 / p = (1 - θ) / p₀ + θ / p₁` with `0 ≤ θ ≤ 1`, then

`‖f‖_p ≤ ‖f‖_{p₀} ^ (1 - θ) ‖f‖_{p₁} ^ θ`

(`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`), and upper bounds `A` and `B` for the
two endpoint norms give the bound `A ^ (1 - θ) B ^ θ`
(`MeasureTheory.eLpNorm_le_ofReal_rpow_mul_rpow`). This is the case `g = g₀ = g₁` of
Hölder's inequality for a pointwise geometric mean: if `‖g‖ ≤ ‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ` almost
everywhere, then `‖g‖_p ≤ ‖g₀‖_{p₀} ^ (1 - θ) ‖g₁‖_{p₁} ^ θ`
(`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le`, and
`MeasureTheory.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le` with a constant factor), for
all exponents. The same
bounds for elements of `Lᵖ` spaces are `MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq`
(for elements representing one function) and
`MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_le` (for a pointwise geometric mean). Both
pass from extended `Lᵖ` norms to norms of `Lᵖ` elements by
`MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le`. Since the exponent `1 - θ` is
positive for `θ < 1`, smallness in `L^{p₀}` and boundedness in `L^{p₁}` give smallness in `Lᵖ`;
this is how compactness into `L^{p₀}` passes to the intermediate exponents. In particular,
a family bounded in one endpoint space and converging to zero in the other converges
to zero at every interior interpolation exponent
(`MeasureTheory.tendsto_eLpNorm_of_eventually_le_of_tendsto_eLpNorm`).

For ordered exponents `0 < p₀ ≤ p ≤ p₁` the parameter is explicit,
`θ = (1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁)`
(`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le`). In particular, if
`‖f‖ ≤ C` almost everywhere, then `‖f‖_q ≤ C ^ (1 - p / q) ‖f‖_p ^ (p / q)` for
`0 < p ≤ q ≤ ∞` (`MeasureTheory.eLpNorm_le_rpow_one_sub_mul_rpow_of_ae_le`). Logarithmic convexity
also turns a single reverse inequality `‖f‖_r ≤ K ‖f‖_s`, with `s < r` and `‖f‖_r` finite, into
`‖f‖_q ≤ K ^ ((1 / p - 1 / q) / (1 / s - 1 / r)) ‖f‖_p` for all `0 < p ≤ s` and `p ≤ q ≤ r`
(`MeasureTheory.eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul`): interpolating `‖f‖_s` between
`‖f‖_p` and `‖f‖_r` and absorbing the power of `‖f‖_r` bounds `‖f‖_r` by `‖f‖_p`, and a second
interpolation gives `‖f‖_q`. This is how Khintchine–Kahane comparisons are extended to small
exponents. A reverse inequality with an additional term, `‖f‖_r ≤ A + K ‖f‖_s`, gives
`‖f‖_r ≤ 2 A + (2 K) ^ ((1 / p - 1 / r) / (1 / s - 1 / r)) ‖f‖_p`
(`MeasureTheory.eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul`, and
`MeasureTheory.toReal_eLpNorm_le_two_mul_add_of_le_add_mul` for real-valued norms): a lower-order
term is absorbed whatever the size of `K`.

Conversely, a bound `‖f‖_r ≤ K ‖f‖_p` gives
`‖f‖_q ≤ K ^ ((1 / p - 1 / q) / (1 / p - 1 / r)) ‖f‖_p` for all `0 < p ≤ q ≤ r`, with no
finiteness assumption (`MeasureTheory.eLpNorm_le_rpow_mul_eLpNorm_of_le_of_le`).

Logarithmic convexity gives `L^{p₀} ∩ L^{p₁} ⊆ Lᵖ` at the interpolated exponent for endpoint
exponents in either order, `0` included (`MeasureTheory.MemLp.of_inv_eq`).

A cruder bound needs no interpolation parameter: `‖f‖_p ≤ max (‖f‖_{p₀}, ‖f‖_{p₁})`
(`MeasureTheory.eLpNorm_le_max_of_le_of_le`), from logarithmic convexity since
`‖f‖_{p₀} ^ (1 - θ) ‖f‖_{p₁} ^ θ` is at most the maximum. The inclusion
`L^{p₀} ∩ L^{p₁} ⊆ Lᵖ` follows from it.

Dually, `Lᵖ ⊆ L^{p₀} + L^{p₁}` for `0 < p₀ ≤ p ≤ p₁`: every `f ∈ Lᵖ` is almost everywhere a sum
`g + h` with `‖g‖_{p₀} ≤ ‖f‖_p` and `‖h‖_{p₁} ≤ ‖f‖_p`
(`MeasureTheory.MemLp.exists_add_ae_eq_of_le_of_le`, and
`MeasureTheory.Lp.exists_add_ae_eq_of_le_of_le` for elements of `Lᵖ`, or
`MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc` for `p` between `p₀` and `p₁` in either order).
The part of `f` where `‖f‖` exceeds `‖f‖_p` and the part where it does not are such a pair
(`MeasureTheory.eLpNorm_indicator_eLpNorm_lt_enorm_le`,
`MeasureTheory.eLpNorm_indicator_enorm_le_eLpNorm_le`). Together the two inclusions make `Lᵖ` an
intermediate space of the couple `(L^{p₀}, L^{p₁})`. Without the norm bounds, every `f ∈ Lᵖ`, with
values in any `ESeminormedAddMonoid`, is also everywhere a sum of a function in `L^{p₀}` and one
in `L^{p₁}`, for `p` between any `p₀` and `p₁` (`MeasureTheory.MemLp.exists_add_eq_of_mem_uIcc`),
and `Lᵖ ≤ L^{p₀} ⊔ L^{p₁}` as submodules of the almost everywhere classes
(`MeasureTheory.Lp.LpSubmodule_le_sup_of_mem_uIcc`). For a split at an arbitrary height `h`,
`∫_{‖f‖ > h} ‖f‖ ^ s` and `∫_{‖f‖ ≤ h} ‖f‖ ^ s` are bounded by `h ^ (s - r) ∫ ‖f‖ ^ r` for
`s ≤ r` and `s ≥ r` respectively (`MeasureTheory.setLIntegral_lt_enorm_rpow_le`,
`MeasureTheory.setLIntegral_enorm_le_rpow_le`), and the part of `f` on a null-measurable set `S` has
`Lˢ` norm `(∫_S ‖f‖ ^ s) ^ (1 / s)` (`MeasureTheory.eLpNorm_indicator_eq_setLIntegral_rpow`), so it
lies in `Lˢ` when that integral is finite
(`MeasureTheory.memLp_indicator_of_setLIntegral_rpow_ne_top`).

## References

* G. B. Folland, *Real Analysis*, 2nd ed., Proposition 6.10.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α ε : Type*} {mα : MeasurableSpace α} {μ : Measure α} [TopologicalSpace ε]
  [ContinuousENorm ε]

section Split

variable {E : Type*} [NormedAddCommGroup E]

/-- For `p₀ ≤ p`, the part of `f` where `‖f‖` exceeds `‖f‖_p` has `L^{p₀}` norm at most
`‖f‖_p`. For `p = ∞` this part vanishes almost everywhere. -/
theorem eLpNorm_indicator_eLpNorm_lt_enorm_le {f : α → E} {p₀ p : ℝ≥0∞}
    (h₀ : p₀ ≤ p) :
    eLpNorm ({x | eLpNorm f p μ < ‖f x‖ₑ}.indicator f) p₀ μ ≤ eLpNorm f p μ := by
  rcases eq_or_ne (eLpNorm f p μ) ∞ with ht | ht
  · exact le_top.trans_eq ht.symm
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top ht
  rcases eq_or_ne p ∞ with rfl | hp
  · -- `‖f‖ ≤ ‖f‖_∞` almost everywhere, so the restriction vanishes almost everywhere.
    have h0 : {x | eLpNorm f ∞ μ < ‖f x‖ₑ}.indicator f =ᵐ[μ] 0 := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
      rw [← eLpNorm_exponent_top hf] at hx
      exact Set.indicator_of_notMem (not_lt.2 hx) f
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  set t := eLpNorm f p μ
  set s := {x | t < ‖f x‖ₑ}
  have hs₀ : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hf.eNorm
  have hs : AEStronglyMeasurable (s.indicator f) μ := hf.indicator₀ hs₀
  rcases eq_or_ne p₀ 0 with rfl | hp₀0
  · rw [eLpNorm_exponent_zero hs]
    exact zero_le
  have hp0 : p ≠ 0 := (hp₀0.bot_lt.trans_le h₀).ne'
  rcases eq_or_ne t 0 with ht0 | ht0
  · -- `f` vanishes almost everywhere, hence so does its restriction.
    refine (eLpNorm_indicator_le f hs₀).trans_eq ?_
    rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hp0).1 ht0), eLpNorm_zero, ht0]
  have hp₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 (ne_top_of_le_ne_top hp h₀)
  refine eLpNorm_le_of_rpow_le_rpow_mul hp0 hp hp₀0 (ne_top_of_le_ne_top hp h₀) hf hs ht0 ht
    fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact ENNReal.rpow_le_rpow_sub_mul_rpow hp₀ eNorm_ne_top
      (ENNReal.rpow_le_rpow_of_nonpos (le_of_lt hx) (sub_nonpos.2 (ENNReal.toReal_mono hp h₀)))
  · rw [Set.indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hp₀]
    exact zero_le

/-- For `p ≤ p₁`, the part of `f` where `‖f‖` is at most `‖f‖_p` has `L^{p₁}` norm at most
`‖f‖_p`. -/
theorem eLpNorm_indicator_enorm_le_eLpNorm_le {f : α → E} {p p₁ : ℝ≥0∞}
    (h₁ : p ≤ p₁) :
    eLpNorm ({x | ‖f x‖ₑ ≤ eLpNorm f p μ}.indicator f) p₁ μ ≤ eLpNorm f p μ := by
  set t := eLpNorm f p μ
  set s := {x | ‖f x‖ₑ ≤ t}
  rcases eq_or_ne t ∞ with ht | ht
  · exact ht ▸ le_top
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top ht
  have hs₀ : NullMeasurableSet s μ := nullMeasurableSet_le hf.eNorm aemeasurable_const
  have hst (x : α) : ‖s.indicator f x‖ₑ ≤ t := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact hx
    · rw [Set.indicator_of_notMem hx, eNorm_zero]
      exact zero_le
  rcases eq_or_ne t 0 with ht0 | ht0
  · -- `s.indicator f` vanishes identically.
    have h0 : s.indicator f = 0 :=
      funext fun x => eNorm_eq_zero.1 (le_antisymm (ht0 ▸ hst x) bot_le)
    rw [h0, eLpNorm_zero, ht0]
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact ht0 (eLpNorm_exponent_zero hf)
  -- `s.indicator f` is bounded by `t` both in `Lᵖ` and pointwise.
  exact eLpNorm_le_of_exponent_le hp0.bot_lt h₁ (eLpNorm_indicator_le f hs₀)
    (Filter.Eventually.of_forall hst)

/-- Above a height `h`, the power `‖f‖ ^ s` with `0 < s ≤ r` is at most `h ^ (s - r) ‖f‖ ^ r`, so
`∫_{‖f‖ > h} ‖f‖ ^ s ≤ h ^ (s - r) ∫ ‖f‖ ^ r`. -/
theorem setLIntegral_lt_enorm_rpow_le {f : α → E} (hf : AEStronglyMeasurable f μ) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (h : ℝ≥0∞) :
    ∫⁻ x in {x | h < ‖f x‖ₑ}, ‖f x‖ₑ ^ s ∂μ ≤ h ^ (s - r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [← lintegral_const_mul'' _ (hf.eNorm.pow_const _)]
  refine (lintegral_mono_ae ((ae_restrict_mem₀ (nullMeasurableSet_lt aemeasurable_const
    hf.eNorm)).mono fun x hx => ?_)).trans (setLIntegral_le_lintegral _ _)
  exact ENNReal.rpow_le_rpow_sub_mul_rpow hs eNorm_ne_top
    (ENNReal.rpow_le_rpow_of_nonpos (le_of_lt hx) (sub_nonpos.2 hsr))

/-- Up to a height `h`, the power `‖f‖ ^ s` with `r ≤ s` is at most `h ^ (s - r) ‖f‖ ^ r`, so
`∫_{‖f‖ ≤ h} ‖f‖ ^ s ≤ h ^ (s - r) ∫ ‖f‖ ^ r`. -/
theorem setLIntegral_enorm_le_rpow_le {f : α → E} (hf : AEStronglyMeasurable f μ) {s r : ℝ}
    (hs : 0 < s) (hrs : r ≤ s) (h : ℝ≥0∞) :
    ∫⁻ x in {x | ‖f x‖ₑ ≤ h}, ‖f x‖ₑ ^ s ∂μ ≤ h ^ (s - r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [← lintegral_const_mul'' _ (hf.eNorm.pow_const _)]
  refine (lintegral_mono_ae ((ae_restrict_mem₀ (nullMeasurableSet_le hf.eNorm
    aemeasurable_const)).mono fun x hx => ?_)).trans (setLIntegral_le_lintegral _ _)
  exact ENNReal.rpow_le_rpow_sub_mul_rpow hs eNorm_ne_top
    (ENNReal.rpow_le_rpow hx (sub_nonneg.2 hrs))

/-- The part of `f` on a null-measurable set `S` has `Lˢ` norm `(∫_S ‖f‖ ^ s) ^ (1 / s)` for
`0 < s < ∞`. -/
theorem eLpNorm_indicator_eq_setLIntegral_rpow {f : α → E} (hf : AEStronglyMeasurable f μ)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ∞) {S : Set α} (hS : NullMeasurableSet S μ) :
    eLpNorm (S.indicator f) s μ = (∫⁻ x in S, ‖f x‖ₑ ^ s.toReal ∂μ) ^ (1 / s.toReal) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs hf.restrict]

/-- The part of `f` on a null-measurable set `S` lies in `Lˢ` for `0 < s < ∞` when `∫_S ‖f‖ ^ s` is
finite. -/
theorem memLp_indicator_of_setLIntegral_rpow_ne_top {f : α → E} (hf : AEStronglyMeasurable f μ)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ∞) {S : Set α} (hS : NullMeasurableSet S μ)
    (hfin : ∫⁻ x in S, ‖f x‖ₑ ^ s.toReal ∂μ ≠ ∞) : MemLp (S.indicator f) s μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hs0, eLpNorm_indicator_eq_setLIntegral_rpow hf hs0 hs hS]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin

/-- A function in `Lᵖ` is the sum of a function in `L^{p₀}` and a function in `L^{p₁}` for every
`0 < p₀ ≤ p ≤ p₁`, each of norm at most `‖f‖_p`. This is the inclusion `Lᵖ ⊆ L^{p₀} + L^{p₁}`. -/
theorem MemLp.exists_add_ae_eq_of_le_of_le {f : α → E} {p₀ p p₁ : ℝ≥0∞} (hf : MemLp f p μ)
    (hp₀ : p₀ ≠ 0) (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    ∃ g h : α → E, MemLp g p₀ μ ∧ eLpNorm g p₀ μ ≤ eLpNorm f p μ ∧
      MemLp h p₁ μ ∧ eLpNorm h p₁ μ ≤ eLpNorm f p μ ∧ g + h =ᵐ[μ] f := by
  -- Split `f` at the level `‖f‖_p`.
  have hg := eLpNorm_indicator_eLpNorm_lt_enorm_le (f := f) (μ := μ) h₀
  have hh := eLpNorm_indicator_enorm_le_eLpNorm_le (f := f) (μ := μ) h₁
  have hp₁ : p₁ ≠ 0 := (hp₀.bot_lt.trans_le (h₀.trans h₁)).ne'
  refine ⟨_, _, (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hg.trans_lt hf.eLpNorm_lt_top), hg,
    (memLp_iff_eLpNorm_of_ne_zero hp₁).2 (hh.trans_lt hf.eLpNorm_lt_top), hh,
    Filter.Eventually.of_forall fun x => ?_⟩
  by_cases hx : eLpNorm f p μ < ‖f x‖ₑ
  · simp [hx, not_le.2 hx]
  · simp [hx, not_lt.1 hx]

/-- An element of `Lᵖ` is the sum of an element of `L^{p₀}` and an element of `L^{p₁}` for every
`0 < p₀ ≤ p ≤ p₁`, each of norm at most `‖f‖_p`. -/
theorem Lp.exists_add_ae_eq_of_le_of_le {p₀ p p₁ : ℝ≥0∞} (f : Lp E p μ) (hp₀ : p₀ ≠ 0)
    (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    ∃ (g : Lp E p₀ μ) (h : Lp E p₁ μ), ⇑g + ⇑h =ᵐ[μ] f ∧ ‖g‖ ≤ ‖f‖ ∧ ‖h‖ ≤ ‖f‖ := by
  obtain ⟨g, h, hg, hgf, hh, hhf, hgh⟩ := (Lp.memLp f).exists_add_ae_eq_of_le_of_le hp₀ h₀ h₁
  refine ⟨hg.toLp g, hh.toLp h, ?_, ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, hgh] with a ha hb hab
    rw [Pi.add_apply, ha, hb]
    exact hab
  · rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hgf
  · rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hhf

/-- An element of `Lᵖ` is the sum of an element of `L^{p₀}` and an element of `L^{p₁}` whenever
`p` lies between nonzero `p₀` and `p₁`, in either order, each of norm at most `‖f‖_p`. -/
theorem Lp.exists_add_ae_eq_of_mem_uIcc {p₀ p p₁ : ℝ≥0∞} (f : Lp E p μ) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hp : p ∈ Set.uIcc p₀ p₁) :
    ∃ (g : Lp E p₀ μ) (h : Lp E p₁ μ), ⇑g + ⇑h =ᵐ[μ] f ∧ ‖g‖ ≤ ‖f‖ ∧ ‖h‖ ≤ ‖f‖ := by
  rcases Set.mem_uIcc.1 hp with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact Lp.exists_add_ae_eq_of_le_of_le f hp₀ h₀ h₁
  · obtain ⟨h, g, hhg, hh, hg⟩ := Lp.exists_add_ae_eq_of_le_of_le f hp₁ h₁ h₀
    exact ⟨g, h, by rwa [add_comm], hg, hh⟩

end Split

/-- **Hölder's inequality for a pointwise geometric mean.** If `0 ≤ θ ≤ 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `‖g‖ ≤ ‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ` almost everywhere, then
`‖g‖_p ≤ ‖g₀‖_{p₀} ^ (1 - θ) ‖g₁‖_{p₁} ^ θ`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le {ε₀ ε₁ : Type*} [TopologicalSpace ε₀]
    [ContinuousENorm ε₀] [TopologicalSpace ε₁] [ContinuousENorm ε₁] {g : α → ε} {g₀ : α → ε₀}
    {g₁ : α → ε₁} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hg : AEStronglyMeasurable g μ) (hg₀ : AEStronglyMeasurable g₀ μ)
    (hg₁ : AEStronglyMeasurable g₁ μ) (h : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ ‖g₀ x‖ₑ ^ (1 - θ) * ‖g₁ x‖ₑ ^ θ) :
    eLpNorm g p μ ≤ eLpNorm g₀ p₀ μ ^ (1 - θ) * eLpNorm g₁ p₁ μ ^ θ := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · rw [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hp
    simp only [sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one, hp] at h ⊢
    exact eLpNorm_mono_eNorm_ae hg h
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · rw [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul,
      inv_inj] at hp
    simp only [sub_self, ENNReal.rpow_one, ENNReal.rpow_zero, one_mul, hp] at h ⊢
    exact eLpNorm_mono_eNorm_ae hg h
  have ha : 0 < 1 - θ := sub_pos.2 hθ₁
  -- Hölder's inequality for `‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ` with the exponents
  -- `p₀ / (1 - θ)` and `p₁ / θ`.
  have hr₀ : p₀ / ENNReal.ofReal (1 - θ) * ENNReal.ofReal (1 - θ) = p₀ :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
  have hr₁ : p₁ / ENNReal.ofReal θ * ENNReal.ofReal θ = p₁ :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hθ₀).ne' ENNReal.ofReal_ne_top
  have : ENNReal.HolderTriple (p₀ / ENNReal.ofReal (1 - θ)) (p₁ / ENNReal.ofReal θ) p := by
    refine ⟨?_⟩
    rw [hp, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.2 ha).ne'), ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.2 hθ₀).ne'), div_eq_mul_inv, div_eq_mul_inv]
  calc eLpNorm g p μ ≤ eLpNorm ((‖g₀ ·‖ₑ ^ (1 - θ)) * (‖g₁ ·‖ₑ ^ θ)) p μ :=
        eLpNorm_mono_eNorm_ae hg (h.mono fun x hx ↦ by rwa [Pi.mul_apply, eNorm_eq_self])
    _ ≤ eLpNorm (‖g₀ ·‖ₑ ^ (1 - θ)) (p₀ / ENNReal.ofReal (1 - θ)) μ *
          eLpNorm (‖g₁ ·‖ₑ ^ θ) (p₁ / ENNReal.ofReal θ) μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (hg₀.eNorm.pow_const _).aestronglyMeasurable
          (hg₁.eNorm.pow_const _).aestronglyMeasurable
    _ = eLpNorm g₀ p₀ μ ^ (1 - θ) * eLpNorm g₁ p₁ μ ^ θ := by
        rw [eLpNorm_eNorm_rpow g₀ hg₀ ha, eLpNorm_eNorm_rpow g₁ hg₁ hθ₀, hr₀, hr₁]

/-- **Hölder's inequality for a pointwise geometric mean, with a constant.** If `0 ≤ θ ≤ 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `‖g‖ ≤ C ‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ` almost everywhere, then
`‖g‖_p ≤ C ‖g₀‖_{p₀} ^ (1 - θ) ‖g₁‖_{p₁} ^ θ`. With `p₀ = ∞` and `p₁ = 2` this is the step from an
interpolation inequality in space to a parabolic interpolation inequality. -/
theorem eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le {ε₀ ε₁ : Type*}
    [TopologicalSpace ε₀] [ContinuousENorm ε₀] [TopologicalSpace ε₁] [ContinuousENorm ε₁]
    {g : α → ε} {g₀ : α → ε₀} {g₁ : α → ε₁} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C : ℝ≥0}
    (hg : AEStronglyMeasurable g μ) (hg₀ : AEStronglyMeasurable g₀ μ)
    (hg₁ : AEStronglyMeasurable g₁ μ)
    (h : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ C * ‖g₀ x‖ₑ ^ (1 - θ) * ‖g₁ x‖ₑ ^ θ) :
    eLpNorm g p μ ≤ C * eLpNorm g₀ p₀ μ ^ (1 - θ) * eLpNorm g₁ p₁ μ ^ θ := by
  have hmul (a b : ℝ≥0∞) : (C * a) ^ (1 - θ) * (C * b) ^ θ = C * a ^ (1 - θ) * b ^ θ := by
    rw [mul_comm (C : ℝ≥0∞) a, mul_comm (C : ℝ≥0∞) b,
      ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1 hθ.2, mul_comm, mul_assoc]
  -- Apply Hölder's inequality to the scaled norms `C ‖g₀‖` and `C ‖g₁‖`.
  have hC₀ := (hg₀.eNorm.const_mul (C : ℝ≥0∞)).aestronglyMeasurable
  have hC₁ := (hg₁.eNorm.const_mul (C : ℝ≥0∞)).aestronglyMeasurable
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le hθ hp hg hC₀ hC₁
    (h.mono fun x hx ↦ by rwa [eNorm_eq_self, eNorm_eq_self, hmul])).trans ?_
  rw [← hmul]
  gcongr
  · exact sub_nonneg.2 hθ.2
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hC₀ (.of_forall fun x ↦ (eNorm_eq_self _).le) _
  · exact hθ.1
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hC₁ (.of_forall fun x ↦ (eNorm_eq_self _).le) _

/-- **Logarithmic convexity of the `Lᵖ` norms.** If `0 ≤ θ ≤ 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, then `‖f‖_p ≤ ‖f‖_{p₀} ^ (1 - θ) ‖f‖_{p₁} ^ θ`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow {f : α → ε} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    eLpNorm f p μ ≤ eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · -- Every `eLpNorm` of `f` is infinite, and so is the right side.
    simp only [eLpNorm_of_not_aestronglyMeasurable hf]
    rcases hθ.1.eq_or_lt with rfl | hθ₀
    · simp
    · rw [ENNReal.top_rpow_of_pos hθ₀, ENNReal.mul_top]
      intro h
      rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact ENNReal.top_ne_zero h₁
      · linarith [hθ.2]
  -- Apply Hölder's inequality to `‖f‖ = ‖f‖ ^ (1 - θ) ‖f‖ ^ θ`.
  refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le hθ hp hf hf hf
    (ae_of_all _ fun x ↦ ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ.2) hθ.1, sub_add_cancel, ENNReal.rpow_one]

/-- **Interpolation of upper bounds.** If `0 ≤ θ ≤ 1`, `1 / p = (1 - θ) / p₀ + θ / p₁`,
`‖f‖_{p₀} ≤ A` and `‖f‖_{p₁} ≤ B`, then `‖f‖_p ≤ A ^ (1 - θ) B ^ θ`. -/
theorem eLpNorm_le_ofReal_rpow_mul_rpow {f : α → ε} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h₀ : eLpNorm f p₀ μ ≤ ENNReal.ofReal A)
    (h₁ : eLpNorm f p₁ μ ≤ ENNReal.ofReal B) :
    eLpNorm f p μ ≤ ENNReal.ofReal (A ^ (1 - θ) * B ^ θ) := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hA _), ← ENNReal.ofReal_rpow_of_nonneg hA hθ',
    ← ENNReal.ofReal_rpow_of_nonneg hB hθ.1]
  exact (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hp).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow h₀ hθ') (ENNReal.rpow_le_rpow h₁ hθ.1))

/-- A function in `L^{p₀}` and in `L^{p₁}` is in `Lᵖ` at the interpolated exponent
`1 / p = (1 - θ) / p₀ + θ / p₁`, `0 ≤ θ ≤ 1`. The endpoint exponents may be `0` or `∞` and need
not be ordered. -/
theorem MemLp.of_inv_eq {f : α → ε} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hf₀ : MemLp f p₀ μ)
    (hf₁ : MemLp f p₁ μ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) : MemLp f p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · -- An interpolated exponent `0` forces an endpoint exponent `0`.
    have h : p₀ = 0 ∨ p₁ = 0 := by
      by_contra! h
      exact ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 h.1),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 h.2)⟩
        (hp.symm.trans ENNReal.inv_zero)
    rcases h with rfl | rfl <;> assumption
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hp).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hf₀.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 hf₁.eLpNorm_ne_top)))

/-- A uniformly bounded family in one endpoint space which tends to zero in the other
endpoint space tends to zero at every interpolation parameter strictly above zero.
No finiteness assumption on the measure or the endpoint exponents is needed. -/
theorem tendsto_eLpNorm_of_eventually_le_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι}
    {f : ι → α → ε} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ᶠ i in l, eLpNorm (f i) p₀ μ ≤ C)
    (ht : Filter.Tendsto (fun i ↦ eLpNorm (f i) p₁ μ) l (nhds 0)) :
    Filter.Tendsto (fun i ↦ eLpNorm (f i) p μ) l (nhds 0) := by
  have hfin : C ^ (1 - θ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.2]) hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hfin hθ.1).comp ht)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hb] with i hi
  exact (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ.1.le, hθ.2⟩ hp).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hi (by linarith [hθ.2])) le_rfl)

/-- **Logarithmic convexity of the `Lᵖ` norms between ordered exponents.** If `p₀ ≠ 0` and
`p₀ ≤ p ≤ p₁`, then `‖f‖_p ≤ ‖f‖_{p₀} ^ (1 - θ) ‖f‖_{p₁} ^ θ` for the interpolation parameter
`θ = (1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁) ∈ [0, 1]` (`TauCeti.mem_Icc_and_inv_eq_of_le_of_le`),
which is `0` when `p₀ = p₁`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le {f : α → ε} {p₀ p p₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) :
    eLpNorm f p μ ≤
      eLpNorm f p₀ μ ^ (1 - (p₀⁻¹.toReal - p⁻¹.toReal) / (p₀⁻¹.toReal - p₁⁻¹.toReal)) *
        eLpNorm f p₁ μ ^ ((p₀⁻¹.toReal - p⁻¹.toReal) / (p₀⁻¹.toReal - p₁⁻¹.toReal)) :=
  eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (TauCeti.mem_Icc_and_inv_eq_of_le_of_le hp₀ h₀ h₁).1
    (TauCeti.mem_Icc_and_inv_eq_of_le_of_le hp₀ h₀ h₁).2

/-- The `Lᵖ` norm at an intermediate exponent `p₀ ≤ p ≤ p₁`, with `p₀ ≠ 0`, is at most the
larger of the `L^{p₀}` and `L^{p₁}` norms: `‖f‖_p ≤ max (‖f‖_{p₀}, ‖f‖_{p₁})`. This is the
quantitative form of `MeasureTheory.MemLp.of_le_of_le`. -/
theorem eLpNorm_le_max_of_le_of_le {f : α → ε} {p₀ p p₁ : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (h₀ : p₀ ≤ p)
    (h₁ : p ≤ p₁) : eLpNorm f p μ ≤ max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) := by
  obtain ⟨hθ, -⟩ := TauCeti.mem_Icc_and_inv_eq_of_le_of_le hp₀ h₀ h₁
  set θ := (p₀⁻¹.toReal - p⁻¹.toReal) / (p₀⁻¹.toReal - p₁⁻¹.toReal)
  calc eLpNorm f p μ ≤ eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le hp₀ h₀ h₁
    _ ≤ max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) ^ (1 - θ) *
          max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) ^ θ := by
        gcongr
        · exact sub_nonneg.2 hθ.2
        · exact le_max_left _ _
        · exact hθ.1
        · exact le_max_right _ _
    _ = max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) := by
        rw [mul_comm]
        exact ENNReal.rpow_mul_rpow_one_sub _ hθ.1 hθ.2

/-- **`Lᵖ`–`L^∞` interpolation for a bounded function, root form.** If `f` is almost everywhere
strongly measurable and `‖f‖ ≤ C` almost everywhere, then
`‖f‖_q ≤ C ^ (1 - p / q) ‖f‖_p ^ (p / q)` for `0 < p ≤ q ≤ ∞`. -/
theorem eLpNorm_le_rpow_one_sub_mul_rpow_of_ae_le {f : α → ε} {p q C : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hp : p ≠ 0) (hpq : p ≤ q)
    (hC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f q μ ≤ C ^ (1 - p.toReal / q.toReal) * eLpNorm f p μ ^ (p.toReal / q.toReal) := by
  have hratio0 : 0 ≤ p.toReal / q.toReal := by positivity
  have hratio1 : p.toReal / q.toReal ≤ 1 := by
    rcases eq_or_ne q ∞ with rfl | hq
    · simp
    · exact (div_le_one (ENNReal.toReal_pos ((pos_iff_ne_zero.2 hp).trans_le hpq).ne' hq)).2
        (ENNReal.toReal_mono hq hpq)
  have hθ : 1 - p.toReal / q.toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hratio1, sub_le_self _ hratio0⟩
  have hinv : q⁻¹ = ENNReal.ofReal (1 - (1 - p.toReal / q.toReal)) * p⁻¹ +
      ENNReal.ofReal (1 - p.toReal / q.toReal) * (∞ : ℝ≥0∞)⁻¹ := by
    simp only [sub_sub_cancel, ENNReal.inv_top, mul_zero, add_zero]
    rcases eq_or_ne q ∞ with rfl | hq
    · simp
    have hpfin : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos ((pos_iff_ne_zero.2 hp).trans_le hpq).ne' hq
    rw [ENNReal.ofReal_div_of_pos hq0, ENNReal.ofReal_toReal hpfin, ENNReal.ofReal_toReal hq]
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hp hpfin, one_mul]
  have htop : eLpNorm f ∞ μ ≤ C := by
    rw [eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hC
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (p₀ := p) (p₁ := ∞) hθ hinv).trans ?_
  rw [sub_sub_cancel, mul_comm]
  exact mul_le_mul' (ENNReal.rpow_le_rpow htop hθ.1) le_rfl

/-- A function in `L^{p₀}` and in `L^{p₁}` is in `Lᵖ` for every `p₀ ≤ p ≤ p₁`, provided
`p₀ ≠ 0`. -/
theorem MemLp.of_le_of_le {f : α → ε} {p₀ p p₁ : ℝ≥0∞} (hf₀ : MemLp f p₀ μ)
    (hf₁ : MemLp f p₁ μ) (hp₀ : p₀ ≠ 0) (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) : MemLp f p μ :=
  (memLp_iff_eLpNorm_of_pos (hp₀.bot_lt.trans_le h₀)).2
    ((eLpNorm_le_max_of_le_of_le hp₀ h₀ h₁).trans_lt
      (max_lt hf₀.eLpNorm_lt_top hf₁.eLpNorm_lt_top))

/-- A function in `Lᵖ` is everywhere the sum of a function in `L^{p₀}` and a function in `L^{p₁}`
whenever `p` lies between `p₀` and `p₁`, in either order. For `0 < p < ∞` the two pieces are the
parts of `f` where `‖f‖ₑ ≥ 1` and where `‖f‖ₑ < 1`. -/
theorem MemLp.exists_add_eq_of_mem_uIcc {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {f : α → ε} {p₀ p p₁ : ℝ≥0∞} (hf : MemLp f p μ) (hp : p ∈ Set.uIcc p₀ p₁) :
    ∃ g h : α → ε, MemLp g p₀ μ ∧ MemLp h p₁ μ ∧ g + h = f := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · -- One of `p₀` and `p₁` is `∞`.
    rcases Set.mem_uIcc.1 hp with ⟨-, h₁⟩ | ⟨-, h₀⟩
    · exact ⟨0, f, .zero, top_le_iff.1 h₁ ▸ hf, zero_add f⟩
    · exact ⟨f, 0, top_le_iff.1 h₀ ▸ hf, .zero, add_zero f⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · -- One of `p₀` and `p₁` is `0`.
    rcases Set.mem_uIcc.1 hp with ⟨h₀, -⟩ | ⟨h₁, -⟩
    · exact ⟨f, 0, nonpos_iff_eq_zero.1 h₀ ▸ hf, .zero, add_zero f⟩
    · exact ⟨0, f, .zero, nonpos_iff_eq_zero.1 h₁ ▸ hf, zero_add f⟩
  have hfm := hf.aestronglyMeasurable
  set S := {x | 1 ≤ ‖f x‖ₑ}
  have hS : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const hfm.eNorm
  -- The part of `f` where `‖f‖ₑ ≥ 1` has finite-measure support, so it lies in `Lʳ` for `r ≤ p`.
  have hlarge {r : ℝ≥0∞} (hr : r ≤ p) : MemLp (S.indicator f) r μ :=
    (hf.indicator hS).mono_exponent_of_measure_support_ne_top
      (fun _ hx => Set.indicator_of_notMem hx f)
      (hf.meas_ge_lt_top'_eNorm hp0 hpt one_ne_zero (by simp)).ne hr
  -- The part where `‖f‖ₑ < 1` is bounded, so it lies in `Lʳ` for `p ≤ r`.
  have hsmall {r : ℝ≥0∞} (hr : p ≤ r) : MemLp (Sᶜ.indicator f) r μ := by
    refine (hf.indicator hS.compl).of_le_of_le (memLp_top_of_bound_eNorm (hfm.indicator₀ hS.compl) 1
      (.of_forall fun x => ?_)) hp0 hr le_top
    by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx, ENNReal.coe_one]
      exact (not_le.1 hx).le
    · rw [Set.indicator_of_notMem hx, eNorm_zero]
      exact zero_le
  rcases Set.mem_uIcc.1 hp with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact ⟨_, _, hlarge h₀, hsmall h₁, Set.indicator_self_add_compl S f⟩
  · exact ⟨_, _, hsmall h₀, hlarge h₁, Set.indicator_compl_add_self S f⟩

/-- The inclusion `Lᵖ ⊆ L^{p₀} + L^{p₁}` of submodules of the almost everywhere classes of
functions, whenever `p` lies between `p₀` and `p₁`, in either order. -/
theorem Lp.LpSubmodule_le_sup_of_mem_uIcc (𝕜 : Type*) {E : Type*} [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p₀ p p₁ : ℝ≥0∞} (hp : p ∈ Set.uIcc p₀ p₁) :
    LpSubmodule 𝕜 E p μ ≤ LpSubmodule 𝕜 E p₀ μ ⊔ LpSubmodule 𝕜 E p₁ μ := fun f hf => by
  -- Membership in `LpSubmodule` is by definition membership in `Lp` (`Lp.coe_LpSubmodule`).
  obtain ⟨g, h, hg, hh, hgh⟩ := (Lp.memLp ⟨f, hf⟩).exists_add_eq_of_mem_uIcc hp
  refine Submodule.mem_sup.2 ⟨hg.toLp g, (hg.toLp g).property, hh.toLp h, (hh.toLp h).property,
    AEEqFun.ext ?_⟩
  filter_upwards [AEEqFun.coeFn_add (hg.toLp g : α →ₘ[μ] E) (hh.toLp h), hg.coeFn_toLp,
    hh.coeFn_toLp] with x hx hgx hhx
  rw [hx, Pi.add_apply, hgx, hhx, ← Pi.add_apply, hgh]

/-- **Intermediate norms from a comparison of two norms.** Let `0 < p ≤ q ≤ r`. If
`‖f‖_r ≤ K ‖f‖_p`, then `‖f‖_q ≤ K ^ ((1 / p - 1 / q) / (1 / p - 1 / r)) ‖f‖_p`.
No finiteness assumption is needed, and the exponent of `K` is `0` when `p = r`. -/
theorem eLpNorm_le_rpow_mul_eLpNorm_of_le_of_le {f : α → ε} {p q r K : ℝ≥0∞}
    (hp : p ≠ 0) (hpq : p ≤ q) (hqr : q ≤ r) (h : eLpNorm f r μ ≤ K * eLpNorm f p μ) :
    eLpNorm f q μ ≤
      K ^ ((p⁻¹.toReal - q⁻¹.toReal) / (p⁻¹.toReal - r⁻¹.toReal)) * eLpNorm f p μ := by
  obtain ⟨hθ, -⟩ := TauCeti.mem_Icc_and_inv_eq_of_le_of_le hp hpq hqr
  set θ := (p⁻¹.toReal - q⁻¹.toReal) / (p⁻¹.toReal - r⁻¹.toReal)
  calc eLpNorm f q μ
      ≤ eLpNorm f p μ ^ (1 - θ) * eLpNorm f r μ ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le hp hpq hqr
    _ ≤ eLpNorm f p μ ^ (1 - θ) * (K * eLpNorm f p μ) ^ θ := by
        gcongr
        · exact hθ.1
    _ = K ^ θ * eLpNorm f p μ := by
        simpa only [one_mul, ENNReal.one_rpow] using
          ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1 hθ.2 1 K (eLpNorm f p μ)

/-- **Extrapolation of a reverse moment inequality.** Let `0 < p ≤ s < r` and `p ≤ q ≤ r`. If
`‖f‖_r` is finite and `‖f‖_r ≤ K ‖f‖_s`, then

`‖f‖_q ≤ K ^ ((1 / p - 1 / q) / (1 / s - 1 / r)) ‖f‖_p`.

Thus one reverse inequality between two moments controls every moment up to `r` by every moment
down to `p`, with the exponent of `K` linear in `1 / p - 1 / q`. For instance, a comparison
`‖f‖_2 ≤ K ‖f‖_1` gives `‖f‖_q ≤ K ^ (2 (1 / p - 1 / q)) ‖f‖_p` for `0 < p ≤ 1` and `p ≤ q ≤ 2`.
The finiteness of `‖f‖_r` cannot be dropped: if `‖f‖_s = ‖f‖_r = ∞`, the hypothesis holds for every
`K ≠ 0` whatever `‖f‖_p` is. -/
theorem eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul {f : α → ε} {p q s r K : ℝ≥0∞}
    (hp : p ≠ 0) (hps : p ≤ s) (hsr : s < r) (hpq : p ≤ q) (hqr : q ≤ r)
    (hr : eLpNorm f r μ ≠ ∞) (h : eLpNorm f r μ ≤ K * eLpNorm f s μ) :
    eLpNorm f q μ ≤
      K ^ ((p⁻¹.toReal - q⁻¹.toReal) / (s⁻¹.toReal - r⁻¹.toReal)) * eLpNorm f p μ := by
  have hs := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le (f := f) (μ := μ) hp hps hsr.le
  -- Real reciprocal exponents `a = 1 / p`, `b = 1 / s`, `c = 1 / r` and `d = 1 / q`.
  have hp' : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp
  have hs' : s⁻¹ ≠ ∞ := ne_top_of_le_ne_top hp' (ENNReal.inv_le_inv.2 hps)
  have hcb : r⁻¹.toReal < s⁻¹.toReal := ENNReal.toReal_strict_mono hs' (ENNReal.inv_lt_inv.2 hsr)
  have hba : s⁻¹.toReal ≤ p⁻¹.toReal := ENNReal.toReal_mono hp' (ENNReal.inv_le_inv.2 hps)
  set a := p⁻¹.toReal
  set b := s⁻¹.toReal
  set c := r⁻¹.toReal
  set d := q⁻¹.toReal
  set A := eLpNorm f p μ
  set C := eLpNorm f r μ
  set θ := (a - d) / (a - c) with hθ_def
  -- The weight `t = (b - c) / (a - c)` of `‖f‖_p` in the interpolation bound for `‖f‖_s`.
  set t := 1 - (a - b) / (a - c) with ht_def
  have hac : 0 < a - c := by linarith
  have ht : 0 < t := by
    rw [ht_def, sub_pos, div_lt_one hac]
    linarith
  -- First `‖f‖_r ≤ K ^ (1 / t) ‖f‖_p`, by absorbing `‖f‖_r ^ (1 - t)`.
  have hθs' : (a - b) / (a - c) = 1 - t := by rw [ht_def, sub_sub_cancel]
  rw [hθs'] at hs
  have hC : C ≤ K ^ t⁻¹ * A :=
    ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow ht (by
      simpa only [sub_sub_cancel] using ENNReal.rpow_one_sub_le_of_le_mul_rpow (p := 1 - t)
        (by linarith) hr (h.trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl hs)))
  -- Then interpolate `‖f‖_q` between `‖f‖_p` and `‖f‖_r`.
  have he : t⁻¹ * θ = (a - d) / (b - c) := by
    have hbc : b - c ≠ 0 := by linarith
    have ht' : t = (b - c) / (a - c) := by
      rw [ht_def]
      field_simp
      ring
    rw [ht', hθ_def]
    field_simp
  have key := eLpNorm_le_rpow_mul_eLpNorm_of_le_of_le (q := q) hp hpq hqr hC
  rwa [← ENNReal.rpow_mul, ← hθ_def, he] at key

/-- **Absorbing an intermediate norm.** Let `0 < p ≤ s < r`. If `‖f‖_r` is finite and
`‖f‖_r ≤ A + K ‖f‖_s`, then

`‖f‖_r ≤ 2 A + (2 K) ^ ((1 / p - 1 / r) / (1 / s - 1 / r)) ‖f‖_p`.

No smallness of `K` is needed: the price of a large `K` is the weaker norm `‖f‖_p`. For `A = 0` see
`MeasureTheory.eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul`. -/
theorem eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul {f : α → ε} {p s r A K : ℝ≥0∞}
    (hp : p ≠ 0) (hps : p ≤ s) (hsr : s < r) (hr : eLpNorm f r μ ≠ ∞)
    (h : eLpNorm f r μ ≤ A + K * eLpNorm f s μ) :
    eLpNorm f r μ ≤ 2 * A +
      (2 * K) ^ ((p⁻¹.toReal - r⁻¹.toReal) / (s⁻¹.toReal - r⁻¹.toReal)) * eLpNorm f p μ := by
  rcases le_total (eLpNorm f r μ) (2 * A) with hA | hA
  · exact hA.trans le_self_add
  -- Otherwise `2 A ≤ ‖f‖_r`, so `‖f‖_r ≤ 2 K ‖f‖_s`.
  refine (eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul hp hps hsr (hps.trans hsr.le) le_rfl hr
    (ENNReal.le_of_add_le_add_left hr ?_)).trans le_add_self
  calc eLpNorm f r μ + eLpNorm f r μ ≤ 2 * (A + K * eLpNorm f s μ) := by
        rw [← two_mul]
        gcongr
    _ = 2 * A + 2 * K * eLpNorm f s μ := by rw [mul_add, mul_assoc]
    _ ≤ eLpNorm f r μ + 2 * K * eLpNorm f s μ := by gcongr

/-- **Absorbing an intermediate norm, for real-valued norms.** Let `0 < p ≤ s < r` and `A, K ≥ 0`.
If `‖f‖_p` is finite and `‖f‖_r ≤ A + K ‖f‖_s`, as real numbers, then

`‖f‖_r ≤ 2 A + (2 K) ^ ((1 / p - 1 / r) / (1 / s - 1 / r)) ‖f‖_p`.

This is the real-valued form of `MeasureTheory.eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul`. -/
theorem toReal_eLpNorm_le_two_mul_add_of_le_add_mul {f : α → ε} {p s r : ℝ≥0∞} {A K : ℝ}
    (hp : p ≠ 0) (hps : p ≤ s) (hsr : s < r) (hfp : eLpNorm f p μ ≠ ∞) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (h : (eLpNorm f r μ).toReal ≤ A + K * (eLpNorm f s μ).toReal) :
    (eLpNorm f r μ).toReal ≤ 2 * A +
      (2 * K) ^ ((p⁻¹.toReal - r⁻¹.toReal) / (s⁻¹.toReal - r⁻¹.toReal)) *
        (eLpNorm f p μ).toReal := by
  rcases eq_or_ne (eLpNorm f r μ) ∞ with hr | hr
  · rw [hr, ENNReal.toReal_top]
    positivity
  have hs : eLpNorm f s μ ≠ ∞ :=
    ((eLpNorm_le_max_of_le_of_le hp hps hsr.le).trans_lt (max_lt hfp.lt_top hr.lt_top)).ne
  have hs0 : s⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 ((pos_iff_ne_zero.2 hp).trans_le hps).ne'
  have hθ : 0 ≤ (p⁻¹.toReal - r⁻¹.toReal) / (s⁻¹.toReal - r⁻¹.toReal) :=
    div_nonneg
      (sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp)
        (ENNReal.inv_le_inv.2 (hps.trans hsr.le))))
      (sub_nonneg.2 (ENNReal.toReal_mono hs0 (ENNReal.inv_le_inv.2 hsr.le)))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hr,
    ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hs] at h
  have hKθ := ENNReal.rpow_ne_top_of_nonneg hθ (by finiteness : 2 * ENNReal.ofReal K ≠ ∞)
  refine (ENNReal.toReal_mono (by finiteness)
    (eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul hp hps hsr hr h)).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofNat]

/-- A bound `‖f‖_p ≤ ‖f₀‖_{p₀} ^ (1 - θ) ‖f₁‖_{p₁} ^ θ` on the extended `Lᵖ` norms of elements
`f ∈ Lᵖ`, `f₀ ∈ L^{p₀}` and `f₁ ∈ L^{p₁}`, for `0 ≤ θ ≤ 1`, is the same bound on their norms. -/
theorem Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le {E E₀ E₁ : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E₀] [NormedAddCommGroup E₁] {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {f : Lp E p μ} {f₀ : Lp E₀ p₀ μ} {f₁ : Lp E₁ p₁ μ}
    (h : eLpNorm f p μ ≤ eLpNorm f₀ p₀ μ ^ (1 - θ) * eLpNorm f₁ p₁ μ ^ θ) :
    ‖f‖ ≤ ‖f₀‖ ^ (1 - θ) * ‖f₁‖ ^ θ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) (Lp.eLpNorm_ne_top f₀))
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 (Lp.eLpNorm_ne_top f₁))) h

/-- **Logarithmic convexity of the `Lᵖ` norms**, for elements `f ∈ Lᵖ`, `f₀ ∈ L^{p₀}` and
`f₁ ∈ L^{p₁}` representing the same function: if `0 ≤ θ ≤ 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, then `‖f‖ ≤ ‖f₀‖ ^ (1 - θ) ‖f₁‖ ^ θ`. -/
theorem Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {f : Lp E p μ}
    {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ} (h₀ : (f : α → E) =ᵐ[μ] f₀) (h₁ : (f : α → E) =ᵐ[μ] f₁) :
    ‖f‖ ≤ ‖f₀‖ ^ (1 - θ) * ‖f₁‖ ^ θ := by
  have key : eLpNorm f p μ ≤ eLpNorm f₀ p₀ μ ^ (1 - θ) * eLpNorm f₁ p₁ μ ^ θ := by
    rw [← eLpNorm_congr_ae h₀, ← eLpNorm_congr_ae h₁]
    exact eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hp
  exact Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le hθ key

/-- **Hölder's inequality for a pointwise geometric mean**, for elements `g ∈ Lᵖ`, `g₀ ∈ L^{p₀}`
and `g₁ ∈ L^{p₁}`: if `0 ≤ θ ≤ 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and
`‖g‖ ≤ ‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ` almost everywhere, then `‖g‖ ≤ ‖g₀‖ ^ (1 - θ) ‖g₁‖ ^ θ`. -/
theorem Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_le {E E₀ E₁ : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E₀] [NormedAddCommGroup E₁] {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {g : Lp E p μ}
    {g₀ : Lp E₀ p₀ μ} {g₁ : Lp E₁ p₁ μ}
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g₀ x‖ ^ (1 - θ) * ‖g₁ x‖ ^ θ) :
    ‖g‖ ≤ ‖g₀‖ ^ (1 - θ) * ‖g₁‖ ^ θ := by
  refine Lp.norm_le_norm_rpow_mul_norm_rpow_of_eLpNorm_le hθ
    (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le hθ hp (Lp.aestronglyMeasurable g)
      (Lp.aestronglyMeasurable g₀) (Lp.aestronglyMeasurable g₁) (h.mono fun x hx ↦ ?_))
  simpa only [ofReal_norm, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hθ.2),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.1] using ENNReal.ofReal_le_ofReal hx

end MeasureTheory
