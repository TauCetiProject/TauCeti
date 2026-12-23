/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The geometric mean of a function against split probability densities

Let `K i ≥ 0`, `i ∈ s`, be integrable weights of total mass `1`, so that `∑ i, K i` is a
probability density split into finitely many pieces, and let `b i ≥ 0` be functions with
`K i * b i` integrable. The geometric mean of the `b i` against these weights is at most their
arithmetic mean, after a regularization `ε > 0` that keeps the logarithm integrable where `b i`
vanishes:

`exp (∑ i ∈ s, ∫ K i log (b i + ε)) ≤ ∑ i ∈ s, ∫ K i b i + ε`.

For a single weight this is Jensen's inequality for the concave logarithm. For several weights it
also contains the weighted arithmetic–geometric mean inequality between the pieces, whose weights
are the masses `∫ K i`.

With Hölder's inequality the bound turns a logarithmic estimate
`a ≤ exp (∑ i ∈ s, ∫ K i log (b i + ε))`, valid for every `ε > 0`, into the estimate
`a ≤ ∑ i ∈ s, ‖K i‖_{r i} ‖b i‖_{q i}` for conjugate exponents. For the complex interpolation
method, Calderón's boundary estimate bounds the logarithm of the norm of the value of a strip
function at `θ` by such a sum. There the two weights are the Poisson kernels of the strip
`0 < re z < 1` at `θ`, of masses `1 - θ` and `θ`, and the `b i` are the norms of the function on
the two boundary lines. The estimate below then gives the boundary `Lᵖ` form of Calderón's bound.

## Main declarations

* `TauCeti.exp_sum_integral_mul_log_add_le`: the geometric–arithmetic mean inequality for a split
  probability density.
* `TauCeti.le_sum_lpNorm_mul_lpNorm_of_forall_le_exp`: a logarithmic estimate for every `ε > 0`
  gives the bound `∑ i, ‖K i‖_{r i} ‖b i‖_{q i}`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, 1976, Lemma 4.3.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Lemma C.2.10 and Corollary C.2.11.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A nonnegative weight `K` times the regularized logarithm `log (b + ε)` of a nonnegative
function `b` is integrable as soon as `K` and `K b` are. -/
private theorem integrable_mul_log_add {K b : α → ℝ} (hK : 0 ≤ᵐ[μ] K) (hKi : Integrable K μ)
    (hb : 0 ≤ᵐ[μ] b) (hKb : Integrable (fun x ↦ K x * b x) μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ K x * Real.log (b x + ε)) μ := by
  -- Only the values of `b` where `K ≠ 0` matter, and there `b = (K * b) / K`, so the integrand
  -- is measurable without a measurability hypothesis on `b`.
  have hm : AEStronglyMeasurable (fun x ↦ K x * Real.log (b x + ε)) μ := by
    have heq : (fun x ↦ K x * Real.log (b x + ε)) =
        fun x ↦ K x * Real.log (K x * b x / K x + ε) := by
      ext x
      rcases eq_or_ne (K x) 0 with hx | hx
      · simp [hx]
      · rw [mul_div_cancel_left₀ _ hx]
    rw [heq]
    exact hKi.aestronglyMeasurable.mul
      ((hKb.aemeasurable.div hKi.aemeasurable).add_const ε).log.aestronglyMeasurable
  refine Integrable.mono' ((hKi.mul_const (|Real.log ε| + ε)).add hKb) hm ?_
  -- `log ε ≤ log (b + ε) ≤ b + ε - 1` bounds the logarithm by `|log ε| + ε + b`.
  filter_upwards [hK, hb] with x hKx hbx
  simp only [Pi.zero_apply] at hKx hbx
  have hlo : Real.log ε ≤ Real.log (b x + ε) := Real.log_le_log hε (by linarith)
  have hhi : Real.log (b x + ε) ≤ b x + ε - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have habs : |Real.log (b x + ε)| ≤ |Real.log ε| + ε + b x :=
    abs_le.2 ⟨by linarith [neg_abs_le (Real.log ε)], by linarith [abs_nonneg (Real.log ε)]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKx]
  calc K x * |Real.log (b x + ε)| ≤ K x * (|Real.log ε| + ε + b x) :=
        mul_le_mul_of_nonneg_left habs hKx
    _ = K x * (|Real.log ε| + ε) + K x * b x := by ring

/-- **The geometric–arithmetic mean inequality for a split probability density.** Let `K i ≥ 0`,
`i ∈ s`, be integrable weights of total mass `1`, and let `b i ≥ 0` have `K i * b i`
integrable. Then for every `ε > 0`

`exp (∑ i ∈ s, ∫ K i log (b i + ε)) ≤ ∑ i ∈ s, ∫ K i b i + ε`.

For a single weight this is Jensen's inequality for the concave logarithm. For several weights
it also contains the weighted arithmetic–geometric mean inequality between the pieces, with the
masses `∫ K i` as weights. The regularization `ε` keeps the logarithm integrable where `b i`
vanishes. -/
theorem exp_sum_integral_mul_log_add_le {s : Finset ι} {K b : ι → α → ℝ}
    (hK : ∀ i ∈ s, 0 ≤ᵐ[μ] K i) (hKi : ∀ i ∈ s, Integrable (K i) μ)
    (hmass : ∑ i ∈ s, ∫ x, K i x ∂μ = 1) (hb : ∀ i ∈ s, 0 ≤ᵐ[μ] b i)
    (hKb : ∀ i ∈ s, Integrable (fun x ↦ K i x * b i x) μ) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (∑ i ∈ s, ∫ x, K i x * Real.log (b i x + ε) ∂μ) ≤
      ∑ i ∈ s, ∫ x, K i x * b i x ∂μ + ε := by
  -- Integrate the tangent line `log y ≤ log A + y / A - 1` of the logarithm at the right-hand
  -- side `A = S + ε` against each weight and sum: the total mass `1` leaves exactly `log A`.
  set S := ∑ i ∈ s, ∫ x, K i x * b i x ∂μ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae <| by
    filter_upwards [hK i hi, hb i hi] with x hKx hbx using mul_nonneg hKx hbx
  have hA : 0 < S + ε := by linarith
  set c := Real.log (S + ε) - 1 + ε / (S + ε)
  have hpt (i : ι) (hi : i ∈ s) : ∫ x, K i x * Real.log (b i x + ε) ∂μ ≤
      ∫ x, (c * K i x + (S + ε)⁻¹ * (K i x * b i x)) ∂μ := by
    refine integral_mono_ae (integrable_mul_log_add (hK i hi) (hKi i hi) (hb i hi) (hKb i hi)
      hε) (((hKi i hi).const_mul c).add ((hKb i hi).const_mul _)) ?_
    filter_upwards [hK i hi, hb i hi] with x hKx hbx
    simp only [Pi.zero_apply] at hKx hbx
    have hy : 0 < b i x + ε := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hA)
    rw [Real.log_div hy.ne' hA.ne'] at hlog
    calc K i x * Real.log (b i x + ε)
        ≤ K i x * (Real.log (S + ε) + (b i x + ε) / (S + ε) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hKx
      _ = c * K i x + (S + ε)⁻¹ * (K i x * b i x) := by
          simp only [c]
          field_simp
          ring
  rw [← Real.exp_log hA, Real.exp_le_exp]
  calc ∑ i ∈ s, ∫ x, K i x * Real.log (b i x + ε) ∂μ
      ≤ ∑ i ∈ s, ∫ x, (c * K i x + (S + ε)⁻¹ * (K i x * b i x)) ∂μ := Finset.sum_le_sum hpt
    _ = c * ∑ i ∈ s, ∫ x, K i x ∂μ + (S + ε)⁻¹ * S := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_add ((hKi i hi).const_mul c) ((hKb i hi).const_mul _), integral_const_mul,
        integral_const_mul]
    _ = Real.log (S + ε) := by
      rw [hmass]
      simp only [c]
      field_simp
      ring

/-- **A logarithmic estimate gives an `Lᵖ` estimate.** Let `K i ≥ 0`, `i ∈ s`, be integrable
weights of total mass `1` with `K i ∈ L^{r i}`, and let `0 ≤ b i ∈ L^{q i}` for conjugate
exponents `1 / q i + 1 / r i = 1`. If `a ≤ exp (∑ i ∈ s, ∫ K i log (b i + ε))` for every
`ε > 0`, then

`a ≤ ∑ i ∈ s, ‖K i‖_{r i} ‖b i‖_{q i}`. -/
theorem le_sum_lpNorm_mul_lpNorm_of_forall_le_exp {s : Finset ι} {K b : ι → α → ℝ}
    {q r : ι → ℝ≥0∞} {a : ℝ} (hqr : ∀ i ∈ s, (q i).HolderConjugate (r i))
    (hK : ∀ i ∈ s, 0 ≤ᵐ[μ] K i) (hKi : ∀ i ∈ s, Integrable (K i) μ)
    (hKr : ∀ i ∈ s, MemLp (K i) (r i) μ) (hmass : ∑ i ∈ s, ∫ x, K i x ∂μ = 1)
    (hb : ∀ i ∈ s, 0 ≤ᵐ[μ] b i) (hbq : ∀ i ∈ s, MemLp (b i) (q i) μ)
    (ha : ∀ ε > 0, a ≤ Real.exp (∑ i ∈ s, ∫ x, K i x * Real.log (b i x + ε) ∂μ)) :
    a ≤ ∑ i ∈ s, lpNorm (K i) (r i) μ * lpNorm (b i) (q i) μ := by
  have hKb (i : ι) (hi : i ∈ s) : Integrable (fun x ↦ K i x * b i x) μ := by
    have := (hqr i hi).symm
    exact (hKr i hi).integrable_mul (hbq i hi)
  have hsum : a ≤ ∑ i ∈ s, ∫ x, K i x * b i x ∂μ :=
    le_of_forall_pos_le_add fun ε hε ↦ (ha ε hε).trans
      (exp_sum_integral_mul_log_add_le hK hKi hmass hb hKb hε)
  -- Bound each term by Hölder's inequality.
  refine hsum.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have := (hqr i hi).symm
  have hne : eLpNorm (K i) (r i) μ * eLpNorm (b i) (q i) μ ≠ ∞ :=
    ENNReal.mul_ne_top (hKr i hi).eLpNorm_ne_top (hbq i hi).eLpNorm_ne_top
  calc ∫ x, K i x * b i x ∂μ ≤ ‖∫ x, K i x * b i x ∂μ‖ := Real.le_norm_self _
    _ = ‖∫ x, K i x * b i x ∂μ‖ₑ.toReal := (toReal_eNorm _).symm
    _ ≤ (eLpNorm (K i) (r i) μ * eLpNorm (b i) (q i) μ).toReal :=
      ENNReal.toReal_mono hne enorm_integral_mul_le
    _ = lpNorm (K i) (r i) μ * lpNorm (b i) (q i) μ := by
      rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm]

end TauCeti
