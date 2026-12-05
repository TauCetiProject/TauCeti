/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# The identity operator: Marcinkiewicz interpolation loses a constant

The diagonal Marcinkiewicz theorem between weak type `(1, 1)` and `L^∞`,
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, turns a subadditive operator
`T` with

`s * ν {T g > s} ≤ A * ∫⁻ ‖g‖ ∂μ` and `T g ≤ b ‖g‖_∞`

into one of strong type `(p, p)` for every `1 < p < ∞`, with the bound

`∫⁻ (T v) ^ p ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ A · ∫⁻ ‖v‖ ^ p`,

for any splitting parameters `c, d > 0` with `b c + d ≤ 1`. This file computes the best constant
this theorem can give, and tests it on the identity operator `T g = ‖g‖`, on any measure space,
for which `A = b = 1` and the true strong type `(p, p)` constant is `1`.

* The identity is subadditive, of weak type `(1, 1)` with constant `1` by Markov's inequality, and
  bounded on `L^∞` with constant `1`, so the engine applies to it and returns
  `∫⁻ ‖v‖ ^ p ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ · ∫⁻ ‖v‖ ^ p` for every `c, d > 0` with `c + d ≤ 1`
  (`TauCeti.Examples.MarcinkiewiczIdentity.lintegral_eNorm_rpow_le_mul_lintegral_eNorm_rpow`).
  Neither constant can be lowered as soon as some set has positive finite measure, for instance
  for Lebesgue measure on `ℝ`: the weak type `(1, 1)` constant is least
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_meas_lt_eNorm_le_mul_lintegral_eNorm`), and
  so is the `L^∞` constant
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_eNorm_ae_le_ofReal_mul_eLpNormEssSup`).
* The best constant the engine can give the identity is `p (p / (p - 1)) ^ p`: it is the least
  value of `p c ^ (1 - p) / (p - 1) · d⁻¹` over the admissible splitting parameters, attained at
  `c = (p - 1) / p`, `d = 1 / p`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_rpow_one_sub_div_sub_one_mul_inv`). The
  lower bound is Young's inequality `x ^ (p - 1) ≤ 1 / p + (p - 1) / p · x ^ p`. More generally,
  for an `L^∞` constant `b > 0` the least value over `b c + d ≤ 1` is
  `b ^ (p - 1) · p (p / (p - 1)) ^ p`, attained at `c = (p - 1) / (p b)`, `d = 1 / p`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_rpow_one_sub_div_mul_inv`).
* This constant exceeds `1` (`TauCeti.Examples.MarcinkiewiczIdentity.one_lt_mul_div_sub_one_rpow`),
  so every constant the engine produces does
  (`TauCeti.Examples.MarcinkiewiczIdentity.one_lt_mul_rpow_one_sub_div_sub_one_mul_inv`), and it
  tends to infinity as `p → 1`
  (`TauCeti.Examples.MarcinkiewiczIdentity.tendsto_mul_div_sub_one_rpow_nhdsGT_one`).
* The true constant of the identity is `1`: as soon as some set has positive finite measure, for
  instance on the real line, it is the least `C` with `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for every `v`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_lintegral_eNorm_rpow_le_mul`).

So the constant of the Marcinkiewicz theorem is not sharp, and it degenerates at the endpoint
`p = 1` even for an operator of strong type `(1, 1)`. This is not a defect of the theorem: its
hypotheses only see the weak type `(1, 1)` bound, and the maximal function shows that a weak type
`(1, 1)` operator bounded on `L^∞` need not be of strong type `(1, 1)`. The complex method of
Riesz–Thorin (`TauCeti/MeasureTheory/Integral/RieszThorin.lean`) has the exact constant
`M₀ ^ (1 - θ) M₁ ^ θ` instead, which is `1` for the identity.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.2 (the Marcinkiewicz interpolation theorem).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace TauCeti.Examples.MarcinkiewiczIdentity

variable {p b c d : ℝ}

/-! ### The engine applied to the identity -/

section Engine

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [ESeminormedAddMonoid G]

/-- **The Marcinkiewicz theorem applied to the identity.** The identity `g ↦ ‖g‖` is subadditive,
of weak type `(1, 1)` and bounded on `L^∞`, both with constant `1`, so
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` bounds its strong type `(p, p)`
constant by `p c ^ (1 - p) / (p - 1) · d⁻¹` for every `c, d > 0` with `c + d ≤ 1`. -/
theorem lintegral_eNorm_rpow_le_mul_lintegral_eNorm_rpow {v : α → G} (hv : AEMeasurable v μ)
    (hp : 1 < p) (hc : 0 < c) (hd : 0 < d) (hcd : c + d ≤ 1) :
    ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * ENNReal.ofReal d⁻¹ *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have h := lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup (T := fun g x => ‖g x‖ₑ)
    (A := 1) (b := 1) hv hv.eNorm hp zero_le_one hc hd (by rwa [one_mul])
    (fun g h _ _ => ae_of_all _ fun x => eNorm_add_le (g x) (h x))
    (fun g hg s => by
      rw [one_mul]
      exact (mul_le_mul_right (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le)) s).trans
        (mul_meas_ge_le_lintegral₀ hg.eNorm s))
    (fun g _ => (eNorm_ae_le_eLpNormEssSup g μ).mono fun x hx => by
      simpa only [ENNReal.ofReal_one, one_mul] using hx)
  rwa [mul_one] at h

end Engine

/-! ### The best constant of the engine -/

/-- **The best constant of the Marcinkiewicz theorem for the identity.** Over the splitting
parameters `c, d > 0` with `c + d ≤ 1`, the constant `p c ^ (1 - p) / (p - 1) · d⁻¹` of
`TauCeti.Examples.MarcinkiewiczIdentity.lintegral_eNorm_rpow_le_mul_lintegral_eNorm_rpow` has least
value `p (p / (p - 1)) ^ p`, attained at `c = (p - 1) / p` and `d = 1 / p`. -/
theorem isLeast_mul_rpow_one_sub_div_sub_one_mul_inv (hp : 1 < p) :
    IsLeast {K | ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c + d ≤ 1 ∧ p * c ^ (1 - p) / (p - 1) * d⁻¹ = K}
      (p * (p / (p - 1)) ^ p) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 0 < p / (p - 1) := div_pos hp0 hp1
  refine ⟨⟨(p - 1) / p, 1 / p, div_pos hp1 hp0, one_div_pos.2 hp0, ?_, ?_⟩, ?_⟩
  · rw [← add_div, sub_add_cancel, div_self hp0.ne']
  · rw [Real.rpow_one_sub_eq_inv_rpow_sub_one (div_pos hp1 hp0).le,
      ← Real.inv_rpow (div_pos hp1 hp0).le, inv_div, Real.rpow_eq_rpow_sub_one_mul hq.le hp0.ne']
    field_simp
  · rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    -- Young's inequality at `x = p c / (p - 1)` gives `p A (1 - c) ≤ 1` for
    -- `A = (p / (p - 1)) ^ (p - 1) c ^ (p - 1)`, and `d ≤ 1 - c`.
    have hx := Real.mul_rpow_sub_one_le_sub_one_mul_rpow_add_one hp (mul_pos hq hc).le
    rw [Real.rpow_eq_rpow_sub_one_mul (mul_pos hq hc).le hp0.ne', Real.mul_rpow hq.le hc.le] at hx
    have hpq : (p - 1) * (p / (p - 1)) = p := mul_div_cancel₀ _ hp1.ne'
    have hle : p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * d ≤ 1 := by
      calc _ ≤ p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * (1 - c) := by gcongr; linarith
        _ = p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) -
              (p - 1) * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1) * (p / (p - 1) * c)) := by
            linear_combination ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1) * c) * hpq
        _ ≤ 1 := by linarith
    rw [Real.rpow_one_sub_eq_inv_rpow_sub_one hc.le, Real.rpow_eq_rpow_sub_one_mul hq.le hp0.ne',
      ← sub_nonneg]
    calc (0 : ℝ) ≤ p * (1 - p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * d) /
          ((p - 1) * c ^ (p - 1) * d) :=
          div_nonneg (mul_nonneg hp0.le (sub_nonneg.2 hle)) (by positivity)
      _ = _ := by field_simp

/-- The constant at `c = (p - 1) / (p b)` and `d = 1 / p`. -/
private theorem mul_rpow_one_sub_div_mul_inv_eq (hp : 1 < p) (hb : 0 < b) :
    p * ((p - 1) / (p * b)) ^ (1 - p) / (p - 1) * (1 / p)⁻¹ =
      b ^ (p - 1) * (p * (p / (p - 1)) ^ p) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  -- Write both sides through `X = (p / (p - 1)) ^ (p - 1)` and `Y = b ^ (p - 1)`.
  have hX : ((p - 1) / (p * b)) ^ (1 - p) = (p / (p - 1)) ^ (p - 1) * b ^ (p - 1) := by
    rw [← Real.mul_rpow (div_pos hp0 hp1).le hb.le,
      Real.rpow_one_sub_eq_inv_rpow_sub_one (div_pos hp1 (mul_pos hp0 hb)).le,
      ← Real.inv_rpow (div_pos hp1 (mul_pos hp0 hb)).le]
    congr 1
    field_simp
  rw [hX, Real.rpow_eq_rpow_sub_one_mul (div_pos hp0 hp1).le hp0.ne']
  field_simp

/-- **The best constant of Marcinkiewicz interpolation between weak type `(1, 1)` and `L^∞`.**
For `p > 1` and an `L^∞` bound with constant `b > 0`, the constant
`p c ^ (1 - p) / (p - 1) · d⁻¹` of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, over all splitting parameters
`c, d > 0` with `b c + d ≤ 1`, has least value `b ^ (p - 1) · p (p / (p - 1)) ^ p`, attained at
`c = (p - 1) / (p b)` and `d = 1 / p`. -/
theorem isLeast_mul_rpow_one_sub_div_mul_inv (hp : 1 < p) (hb : 0 < b) :
    IsLeast {K | ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ b * c + d ≤ 1 ∧ p * c ^ (1 - p) / (p - 1) * d⁻¹ = K}
      (b ^ (p - 1) * (p * (p / (p - 1)) ^ p)) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine ⟨⟨(p - 1) / (p * b), 1 / p, div_pos hp1 (mul_pos hp0 hb), one_div_pos.2 hp0,
    by field_simp; linarith, mul_rpow_one_sub_div_mul_inv_eq hp hb⟩, ?_⟩
  rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
  -- With `e = b c`, the constant at `c` is `b ^ (p - 1)` times the constant at `e` for `b = 1`.
  have hce : c ^ (1 - p) = b ^ (p - 1) * (b * c) ^ (1 - p) := by
    rw [Real.mul_rpow hb.le hc.le, ← mul_assoc, ← Real.rpow_add hb]
    simp
  rw [hce]
  calc b ^ (p - 1) * (p * (p / (p - 1)) ^ p)
      ≤ b ^ (p - 1) * (p * (b * c) ^ (1 - p) / (p - 1) * d⁻¹) :=
        mul_le_mul_of_nonneg_left ((isLeast_mul_rpow_one_sub_div_sub_one_mul_inv hp).2
          ⟨b * c, d, mul_pos hb hc, hd, hcd, rfl⟩) (Real.rpow_nonneg hb.le _)
    _ = p * (b ^ (p - 1) * (b * c) ^ (1 - p)) / (p - 1) * d⁻¹ := by ring

/-- The best constant `p (p / (p - 1)) ^ p` of the Marcinkiewicz theorem for the identity exceeds
the true constant `1`. -/
theorem one_lt_mul_div_sub_one_rpow (hp : 1 < p) : 1 < p * (p / (p - 1)) ^ p := by
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.2 hp)]; linarith
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ < p * (p / (p - 1)) ^ p :=
      mul_lt_mul hp (Real.one_lt_rpow hq (one_pos.trans hp)).le one_pos (one_pos.trans hp).le

/-- **Every constant the Marcinkiewicz theorem gives for the identity exceeds `1`**, the true strong
type `(p, p)` constant of the identity. -/
theorem one_lt_mul_rpow_one_sub_div_sub_one_mul_inv (hp : 1 < p) (hc : 0 < c) (hd : 0 < d)
    (hcd : c + d ≤ 1) : 1 < p * c ^ (1 - p) / (p - 1) * d⁻¹ :=
  (one_lt_mul_div_sub_one_rpow hp).trans_le
    ((isLeast_mul_rpow_one_sub_div_sub_one_mul_inv hp).2 ⟨c, d, hc, hd, hcd, rfl⟩)

/-- **The best constant of the Marcinkiewicz theorem for the identity blows up as `p → 1`**,
although the identity is of strong type `(1, 1)`. -/
theorem tendsto_mul_div_sub_one_rpow_nhdsGT_one :
    Tendsto (fun p : ℝ => p * (p / (p - 1)) ^ p) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun p : ℝ => (p - 1)⁻¹) (𝓝[>] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_sub_right 1).tendsto' 1 0 (sub_self 1)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun p hp => sub_pos.2 hp
  refine tendsto_atTop_mono' _ (eventually_nhdsWithin_of_forall fun p (hp : 1 < p) => ?_) h
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 1 ≤ p / (p - 1) := by rw [one_le_div hp1]; linarith
  calc (p - 1)⁻¹ = 1 / (p - 1) := inv_eq_one_div _
    _ ≤ p / (p - 1) := by gcongr
    _ = (p / (p - 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (p / (p - 1)) ^ p := Real.rpow_le_rpow_of_exponent_le hq hp.le
    _ ≤ p * (p / (p - 1)) ^ p := le_mul_of_one_le_left (by positivity) hp.le

/-! ### The constants of the identity -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The weak type `(1, 1)` constant of the identity is `1`.** By Markov's inequality the modulus
`g ↦ ‖g‖` satisfies the weak type `(1, 1)` hypothesis
`r * μ {‖g‖ > r} ≤ A * ∫⁻ ‖g‖ ∂μ` of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` with `A = 1`, and if some set
has positive finite measure, no smaller `A` does. -/
theorem isLeast_mul_meas_lt_eNorm_le_mul_lintegral_eNorm {s : Set α} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ∞) :
    IsLeast {A : ℝ≥0∞ | ∀ g : α → ℝ, AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r * μ {x | r < ‖g x‖ₑ} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ} 1 := by
  refine ⟨fun g hg r => ?_, fun A hA => ?_⟩
  · calc r * μ {x | r < ‖g x‖ₑ} ≤ r * μ {x | r ≤ ‖g x‖ₑ} := by
          gcongr with x
          exact le_of_lt
      _ ≤ 1 * ∫⁻ x, ‖g x‖ₑ ∂μ := by rw [one_mul]; exact mul_meas_ge_le_lintegral₀ hg.eNorm r
  -- Test against the indicator `g` of a measurable hull `u` of `s`, at every level `r < 1`.
  set u := toMeasurable μ s
  have hu : MeasurableSet u := measurableSet_toMeasurable μ s
  have hμu : μ u = μ s := measure_toMeasurable s
  have hint : ∫⁻ x, ‖u.indicator (fun _ => (1 : ℝ)) x‖ₑ ∂μ = μ u := by
    simpa only [ENNReal.rpow_one, eNorm_one, one_mul] using
      lintegral_enorm_rpow_indicator_const μ hu.nullMeasurableSet (1 : ℝ) one_pos
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hsub : u ⊆ {x | r < ‖u.indicator (fun _ => (1 : ℝ)) x‖ₑ} := fun x hx => by
    simpa [hx] using hr
  have h := (mul_le_mul_right (measure_mono hsub) r).trans
    (hA _ ((aemeasurable_const (b := (1 : ℝ))).indicator hu) r)
  rw [hint, hμu] at h
  exact (ENNReal.mul_le_mul_iff_left hs0 hst).1 h

/-- **The `L^∞` constant of the identity is `1`.** The modulus `g ↦ ‖g‖` satisfies the `L^∞`
hypothesis `‖g‖ ≤ b ‖g‖_∞` almost everywhere of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` with `b = 1`, and for a nonzero
measure no smaller `b` does. -/
theorem isLeast_eNorm_ae_le_ofReal_mul_eLpNormEssSup (hμ : μ ≠ 0) :
    IsLeast {b : ℝ | ∀ g : α → ℝ, AEMeasurable g μ →
      (fun x => ‖g x‖ₑ) ≤ᵐ[μ] fun _ => ENNReal.ofReal b * eLpNormEssSup g μ} 1 := by
  refine ⟨fun g _ => ?_, fun b hb => ?_⟩
  · filter_upwards [ae_le_eLpNormEssSup (f := g)] with x hx
    rwa [ENNReal.ofReal_one, one_mul]
  -- Test against the constant `1`: if `b < 1`, the bound fails everywhere.
  by_contra hb1
  have h := hb (fun _ => (1 : ℝ)) aemeasurable_const
  have hE : eLpNormEssSup (fun _ : α => (1 : ℝ)) μ ≤ 1 :=
    eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun _ => by simp)
  have hlt : ENNReal.ofReal b * eLpNormEssSup (fun _ : α => (1 : ℝ)) μ < 1 :=
    (mul_le_of_le_one_right' hE).trans_lt (ENNReal.ofReal_lt_one.2 (not_le.1 hb1))
  refine hμ (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_) (ae_iff.1 h)))
  simpa using hlt

/-- **The true constant of the identity operator is `1`.** If some set has positive finite
measure, then for every `p > 0` the least `C` with `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for all
measurable real functions `v` is `1`. -/
theorem isLeast_lintegral_eNorm_rpow_le_mul (hp : 0 < p) {s : Set α} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ∞) :
    IsLeast {C : ℝ≥0∞ | ∀ v : α → ℝ, AEMeasurable v μ →
      ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≤ C * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ} 1 := by
  refine ⟨fun v _ => (one_mul _).ge, fun C hC => ?_⟩
  -- Test against the indicator of a measurable hull `u` of `s`.
  have hu : MeasurableSet (toMeasurable μ s) := measurableSet_toMeasurable μ s
  have h := hC _ ((aemeasurable_const (b := (1 : ℝ))).indicator hu)
  rw [lintegral_enorm_rpow_indicator_const μ hu.nullMeasurableSet _ hp, eNorm_one,
    ENNReal.one_rpow, one_mul, measure_toMeasurable] at h
  exact (ENNReal.mul_le_mul_iff_left hs0 hst).1 (by rwa [one_mul])


end TauCeti.Examples.MarcinkiewiczIdentity
