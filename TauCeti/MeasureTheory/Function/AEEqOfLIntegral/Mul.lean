/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.Order.Ring.Square

/-!
# Almost everywhere equality from matching second moments

Two real functions with integrable second and mixed moments, all of which agree, are almost
everywhere equal: the function `(g₂ - g₁)²` has integral `T - 2 T + T = 0`, hence vanishes almost
everywhere (`TauCeti.ae_eq_of_integral_mul_eq_of_integral_sq_eq`). The same holds for two
a.e.-measurable `ℝ≥0∞`-valued functions with finite mixed moment whose second moments satisfy
`∫⁻ u * u + ∫⁻ v * v ≤ 2 * ∫⁻ u * v` (`AEMeasurable.ae_eq_of_lintegral_mul_self_add_le`),
in particular when all three moments equal a finite value (`TauCeti.ae_eq_of_lintegral_mul_eq`).

For square-integrable real functions it also suffices that each second moment is at most that
of their arithmetic mean (`TauCeti.ae_eq_of_integral_sq_le_integral_sq_midpoint`).

The polarisation lemma `TauCeti.ae_eq_of_integral_mul_eq_of_integral_sq_eq` is adapted from
`cameronfreer/exchangeability` (`Probability/CondExp.lean`, pin
`e0532e59ceff23edab44dda9ab0655debbc9cc22`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Two real functions with equal integrals of their squares (`∫ g₁² = ∫ g₂²`) and matching cross
integral (`∫ g₂ g₁ = ∫ g₁²`) are a.e. equal: the `L²` distance polarises to
`∫ (g₂ - g₁)² = ∫ g₂² - 2 ∫ g₂ g₁ + ∫ g₁² = 0`. The squares `g₁²`, `g₂²` are assumed
integrable; the product `g₂ g₁` is then integrable or has integral `0`, which forces both squares
to have integral `0`. -/
lemma ae_eq_of_integral_mul_eq_of_integral_sq_eq {g₁ g₂ : Ω → ℝ}
    (hg₁sq : Integrable (fun ω ↦ g₁ ω * g₁ ω) μ)
    (hg₂sq : Integrable (fun ω ↦ g₂ ω * g₂ ω) μ)
    (h_cross : ∫ ω, g₂ ω * g₁ ω ∂μ = ∫ ω, g₁ ω * g₁ ω ∂μ)
    (h_sq : ∫ ω, g₁ ω * g₁ ω ∂μ = ∫ ω, g₂ ω * g₂ ω ∂μ) :
    g₁ =ᵐ[μ] g₂ := by
  by_cases hg₂g₁ : Integrable (fun ω ↦ g₂ ω * g₁ ω) μ
  swap
  · rw [integral_undef hg₂g₁] at h_cross
    have h₁ := (integral_eq_zero_iff_of_nonneg (fun ω ↦ mul_self_nonneg (g₁ ω)) hg₁sq).mp
      h_cross.symm
    have h₂ := (integral_eq_zero_iff_of_nonneg (fun ω ↦ mul_self_nonneg (g₂ ω)) hg₂sq).mp
      (h_sq.symm.trans h_cross.symm)
    filter_upwards [h₁, h₂] with ω h₁ω h₂ω
    simp only [Pi.zero_apply, mul_self_eq_zero] at h₁ω h₂ω
    rw [h₁ω, h₂ω]
  have h_L2_zero : ∫ ω, (g₂ ω - g₁ ω) ^ 2 ∂μ = 0 := by
    have h_expand : ∀ᵐ ω ∂μ,
        (g₂ ω - g₁ ω) ^ 2 = g₂ ω * g₂ ω - 2 * (g₂ ω * g₁ ω) + g₁ ω * g₁ ω := by
      filter_upwards with ω
      ring
    have hc2_int : Integrable (fun ω ↦ 2 * (g₂ ω * g₁ ω)) μ := hg₂g₁.const_mul 2
    have hsub_int : Integrable (fun ω ↦ g₂ ω * g₂ ω - 2 * (g₂ ω * g₁ ω)) μ := hg₂sq.sub hc2_int
    have h1 : ∫ ω, (g₂ ω - g₁ ω) ^ 2 ∂μ =
        ∫ ω, g₂ ω * g₂ ω ∂μ - 2 * ∫ ω, g₂ ω * g₁ ω ∂μ + ∫ ω, g₁ ω * g₁ ω ∂μ := by
      rw [integral_congr_ae h_expand, integral_add hsub_int hg₁sq,
        integral_sub hg₂sq hc2_int, integral_const_mul]
    rw [h1, h_cross, h_sq]
    ring
  have h_sq_int : Integrable (fun ω ↦ (g₂ ω - g₁ ω) ^ 2) μ := by
    have h_eq : (fun ω ↦ (g₂ ω - g₁ ω) ^ 2)
        = fun ω ↦ g₂ ω * g₂ ω - 2 * (g₂ ω * g₁ ω) + g₁ ω * g₁ ω := by
      funext ω
      ring
    rw [h_eq]
    exact (hg₂sq.sub (hg₂g₁.const_mul 2)).add hg₁sq
  have h_diff_zero : ∀ᵐ ω ∂μ, (g₂ ω - g₁ ω) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg _) h_sq_int).mp h_L2_zero
  filter_upwards [h_diff_zero] with ω hω
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hω)).symm

/-- Two square-integrable real functions agree almost everywhere if the second moment of each
is at most the second moment of their arithmetic mean. This follows from the parallelogram
identity. -/
theorem ae_eq_of_integral_sq_le_integral_sq_midpoint {a b : Ω → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h1 : ∫ ω, a ω ^ 2 ∂μ ≤ ∫ ω, ((a ω + b ω) / 2) ^ 2 ∂μ)
    (h2 : ∫ ω, b ω ^ 2 ∂μ ≤ ∫ ω, ((a ω + b ω) / 2) ^ 2 ∂μ) : a =ᵐ[μ] b := by
  have I1 : Integrable (fun ω ↦ a ω ^ 2 / 2 + b ω ^ 2 / 2) μ :=
    (ha.integrable_sq.div_const 2).add (hb.integrable_sq.div_const 2)
  have I3 : Integrable (fun ω ↦ (a ω - b ω) ^ 2) μ := (ha.sub hb).integrable_sq
  have hpar : ∫ ω, ((a ω + b ω) / 2) ^ 2 ∂μ =
      (∫ ω, a ω ^ 2 ∂μ) / 2 + (∫ ω, b ω ^ 2 ∂μ) / 2 - (∫ ω, (a ω - b ω) ^ 2 ∂μ) / 4 := by
    rw [← integral_div, ← integral_div, ← integral_div,
      ← integral_add (ha.integrable_sq.div_const 2) (hb.integrable_sq.div_const 2),
      ← integral_sub I1 (I3.div_const 4)]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have h0 : ∫ ω, (a ω - b ω) ^ 2 ∂μ = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun ω ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) I3).1 h0] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

/-- Two almost everywhere measurable functions `u v : Ω → ℝ≥0∞` with finite mixed moment
`∫⁻ u * v` are almost everywhere equal if the sum of their second moments is at most twice the
mixed moment. -/
theorem _root_.AEMeasurable.ae_eq_of_lintegral_mul_self_add_le {u v : Ω → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hfin : ∫⁻ ω, u ω * v ω ∂μ ≠ ∞)
    (h : ∫⁻ ω, u ω * u ω ∂μ + ∫⁻ ω, v ω * v ω ∂μ ≤ 2 * ∫⁻ ω, u ω * v ω ∂μ) : u =ᵐ[μ] v := by
  have huv : AEMeasurable (fun ω ↦ u ω * v ω) μ := hu.mul hv
  have huu : AEMeasurable (fun ω ↦ u ω * u ω) μ := hu.mul hu
  rw [← lintegral_add_left' huu] at h
  simp only [← sq, sq_add_sq_eq_two_mul_add_sq] at h
  rw [lintegral_add_left' (huv.const_mul 2), lintegral_const_mul'' _ huv] at h
  have hzero := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)).1
    (h.trans_eq (add_zero _).symm)
  have hd : AEMeasurable (fun ω ↦ (u ω - v ω + (v ω - u ω)) ^ 2) μ :=
    ((hu.sub hv).add (hv.sub hu)).pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hd).1 (nonpos_iff_eq_zero.1 hzero)] with ω hω
  simp only [Pi.zero_apply, sq_eq_zero_iff, add_eq_zero, tsub_eq_zero_iff_le] at hω
  exact hω.1.antisymm hω.2

/-- Two almost everywhere measurable functions `u v : Ω → ℝ≥0∞` whose second moments `∫⁻ u * u`,
`∫⁻ v * v` and mixed moment `∫⁻ u * v` all equal the same finite number `T` are almost everywhere
equal. -/
theorem ae_eq_of_lintegral_mul_eq {u v : Ω → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hv : AEMeasurable v μ) {T : ℝ≥0∞} (hT : T ≠ ∞)
    (huu : ∫⁻ ω, u ω * u ω ∂μ = T) (huv : ∫⁻ ω, u ω * v ω ∂μ = T)
    (hvv : ∫⁻ ω, v ω * v ω ∂μ = T) : u =ᵐ[μ] v :=
  hu.ae_eq_of_lintegral_mul_self_add_le hv (huv ▸ hT) (by rw [huu, huv, hvv, two_mul])

end TauCeti
