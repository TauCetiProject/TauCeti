/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import Mathlib.Analysis.MeanInequalities

/-!
# The identity operator: Marcinkiewicz interpolation loses a constant

The diagonal Marcinkiewicz theorem between weak type `(1, 1)` and `L^∞`,
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, turns a weak type `(1, 1)`
bound with constant `A` and an `L^∞` bound with constant `b` into the strong type `(p, p)` bound

`∫⁻ (T v) ^ p ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ A · ∫⁻ ‖v‖ ^ p`, `1 < p < ∞`,

for any splitting parameters `c, d > 0` with `b c + d ≤ 1`. This file tests the constant on the
identity operator `T g = ‖g‖`, on any measure space, for which `A = b = 1` and the true strong type
`(p, p)` constant is `1`.

* The identity is subadditive, of weak type `(1, 1)` with constant `1` by Markov's inequality, and
  bounded on `L^∞` with constant `1`, so the engine applies to it and returns
  `∫⁻ ‖v‖ ^ p ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ · ∫⁻ ‖v‖ ^ p` for every `c, d > 0` with `c + d ≤ 1`
  (`TauCeti.Examples.MarcinkiewiczIdentity.lintegral_eNorm_rpow_le_mul_lintegral_eNorm_rpow`).
* The best constant the engine can give is `p (p / (p - 1)) ^ p`: it is the least value of
  `p c ^ (1 - p) / (p - 1) · d⁻¹` over the admissible splitting parameters, attained at
  `c = (p - 1) / p`, `d = 1 / p`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_rpow_one_sub_div_sub_one_mul_inv`). The
  lower bound is Young's inequality `x ^ (p - 1) ≤ 1 / p + (p - 1) / p · x ^ p`.
* This constant exceeds `1` (`TauCeti.Examples.MarcinkiewiczIdentity.one_lt_mul_div_sub_one_rpow`),
  so every constant the engine produces does
  (`TauCeti.Examples.MarcinkiewiczIdentity.one_lt_mul_rpow_one_sub_div_sub_one_mul_inv`), and it
  tends to infinity as `p → 1`
  (`TauCeti.Examples.MarcinkiewiczIdentity.tendsto_mul_div_sub_one_rpow_nhdsGT_one`).
* The true constant of the identity is `1`: on the real line it is the least `C` with
  `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for every `v`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_lintegral_eNorm_rpow_le_mul`).

So the constant of the Marcinkiewicz theorem is not sharp, and it degenerates at the endpoint
`p = 1` even for an operator of strong type `(1, 1)`. This is not a defect of the theorem: its
hypotheses only see the weak type `(1, 1)` bound, and the maximal function shows that a weak type
`(1, 1)` operator bounded on `L^∞` need not be of strong type `(1, 1)`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.2 (the Marcinkiewicz interpolation theorem).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace TauCeti.Examples.MarcinkiewiczIdentity

variable {p c d : ℝ}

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

/-- Peeling one factor off a real power: `x ^ p = x ^ (p - 1) · x` for `x ≠ 0`. -/
private theorem rpow_eq_rpow_sub_one_mul {x : ℝ} (hx : x ≠ 0) : x ^ p = x ^ (p - 1) * x := by
  rw [← Real.rpow_add_one hx, sub_add_cancel]

/-- A negative exponent as an inverse: `x ^ (1 - p) = (x ^ (p - 1))⁻¹` for `0 ≤ x`. -/
private theorem rpow_one_sub {x : ℝ} (hx : 0 ≤ x) : x ^ (1 - p) = (x ^ (p - 1))⁻¹ := by
  rw [← Real.rpow_neg hx, neg_sub]

/-- Young's inequality `1 · y ≤ 1 / p + y ^ q / q` for `y = x ^ (p - 1)` and the conjugate
exponent `q = p / (p - 1)`, in the form `p x ^ (p - 1) ≤ (p - 1) x ^ p + 1`. -/
private theorem mul_rpow_sub_one_le (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    p * x ^ (p - 1) ≤ (p - 1) * x ^ p + 1 := by
  have h := Real.young_inequality_of_nonneg zero_le_one (Real.rpow_nonneg hx (p - 1))
    (Real.HolderConjugate.conjExponent hp)
  rw [Real.one_rpow, one_mul, ← Real.rpow_mul hx, Real.conjExponent,
    mul_div_cancel₀ _ (sub_pos.2 hp).ne'] at h
  calc p * x ^ (p - 1) ≤ p * (1 / p + x ^ p / (p / (p - 1))) := by gcongr
    _ = (p - 1) * x ^ p + 1 := by field_simp; ring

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
  · rw [rpow_one_sub (div_pos hp1 hp0).le, ← Real.inv_rpow (div_pos hp1 hp0).le, inv_div,
      rpow_eq_rpow_sub_one_mul (p := p) hq.ne']
    field_simp
  · rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    -- Young's inequality at `x = p c / (p - 1)` gives `p A (1 - c) ≤ 1` for
    -- `A = (p / (p - 1)) ^ (p - 1) c ^ (p - 1)`, and `d ≤ 1 - c`.
    have hx := mul_rpow_sub_one_le hp (mul_pos hq hc).le
    rw [rpow_eq_rpow_sub_one_mul (p := p) (mul_pos hq hc).ne', Real.mul_rpow hq.le hc.le] at hx
    have hpq : (p - 1) * (p / (p - 1)) = p := mul_div_cancel₀ _ hp1.ne'
    have hle : p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * d ≤ 1 := by
      calc _ ≤ p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * (1 - c) := by gcongr; linarith
        _ = p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) -
              (p - 1) * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1) * (p / (p - 1) * c)) := by
            linear_combination ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1) * c) * hpq
        _ ≤ 1 := by linarith
    rw [rpow_one_sub hc.le, rpow_eq_rpow_sub_one_mul (p := p) hq.ne', ← sub_nonneg]
    calc (0 : ℝ) ≤ p * (1 - p * ((p / (p - 1)) ^ (p - 1) * c ^ (p - 1)) * d) /
          ((p - 1) * c ^ (p - 1) * d) :=
          div_nonneg (mul_nonneg hp0.le (sub_nonneg.2 hle)) (by positivity)
      _ = _ := by field_simp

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

/-! ### The true constant -/

/-- **The true strong type `(p, p)` constant of the identity on the real line is `1`**: it is the
least `C` with `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for every `v`, as the indicator of `[0, 1]` shows. -/
theorem isLeast_lintegral_eNorm_rpow_le_mul (hp : 0 < p) :
    IsLeast {C : ℝ≥0∞ | ∀ v : ℝ → ℝ, ∫⁻ x, ‖v x‖ₑ ^ p ≤ C * ∫⁻ x, ‖v x‖ₑ ^ p} 1 := by
  refine ⟨fun v => by rw [one_mul], fun C hC => ?_⟩
  have h1 : ∫⁻ x, ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x‖ₑ ^ p = 1 := by
    calc ∫⁻ x, ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x‖ₑ ^ p
        = ∫⁻ x, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x :=
          lintegral_congr fun x => by
            by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx, ENNReal.zero_rpow_of_pos hp]
      _ = 1 := by
          rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero,
            ENNReal.ofReal_one]
  simpa [h1] using hC ((Icc (0 : ℝ) 1).indicator 1)

end TauCeti.Examples.MarcinkiewiczIdentity
