/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.MeanInequalities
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

For finitely many such estimates at once, one for each coordinate `k` of a finite family, the
same inequality gives an `ℓᵖ` bound: if the functions `b j k` satisfy `∑ k, b j k ^ σ j ≤ 1`
almost everywhere and the weights satisfy `∑ j, (p / σ j) ∫ K j = 1`, then the numbers `a k`
bounded by the logarithmic estimates satisfy `∑ k, a k ^ p ≤ 1`. For the complex interpolation
method this is the reverse inequality in the identification of the interpolation space of a
couple of finite `ℓ^{qⱼ}` sums with the `ℓ^q` sum of the interpolation spaces.

## Main declarations

* `TauCeti.exp_sum_integral_mul_log_add_le`: the geometric–arithmetic mean inequality for a split
  probability density.
* `TauCeti.le_sum_lpNorm_mul_lpNorm_of_forall_le_exp`: a logarithmic estimate for every `ε > 0`
  gives the bound `∑ i, ‖K i‖_{r i} ‖b i‖_{q i}`.
* `TauCeti.sum_rpow_le_one_of_forall_le_exp`: logarithmic estimates for every coordinate of a
  finite family give the `ℓᵖ` bound `∑ k, a k ^ p ≤ 1`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, 1976, Lemma 4.3.2 and
  Theorem 5.1.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Lemma C.2.10 and Corollary C.2.11.
-/

public section

namespace TauCeti

open MeasureTheory Filter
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

/-! ### The `ℓ^q` form of the logarithmic estimate -/

/-- For `0 ≤ b ≤ 1`, `ε > 0`, `p > 0` and an exponent `σ` that is `0` or at least `1`,
`p log (b + ε) ≤ (p / σ) log ((b + ε) ^ σ + ε) + p ε`. For `σ = 0`, where `p / σ = 0`, this is
`log (b + ε) ≤ ε`. -/
private theorem mul_log_add_le_div_mul_log_rpow_add_add {b ε p σ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε : 0 < ε) (hp : 0 < p) (hσ : σ = 0 ∨ 1 ≤ σ) :
    p * Real.log (b + ε) ≤ p / σ * Real.log ((b + ε) ^ σ + ε) + p * ε := by
  have hpos : 0 < b + ε := by linarith
  rcases hσ with rfl | hσ
  · rw [div_zero, zero_mul, zero_add]
    gcongr
    linarith [Real.log_le_sub_one_of_pos hpos]
  have heq : p * Real.log (b + ε) = p / σ * Real.log ((b + ε) ^ σ) := by
    rw [Real.log_rpow hpos]
    field_simp
  have hle : p / σ * Real.log ((b + ε) ^ σ) ≤ p / σ * Real.log ((b + ε) ^ σ + ε) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
      (div_nonneg hp.le (by linarith))
  linarith [mul_pos hp hε]

/-- A weight `L` times `(b + ε) ^ σ` is integrable when `L` is integrable, `b` is measurable with
values in `[0, 1]` almost everywhere, `ε ≥ 0` and `σ ≥ 0`. -/
private theorem integrable_mul_add_rpow {L b : α → ℝ} (hL : Integrable L μ)
    (hbm : AEStronglyMeasurable b μ) (hb0 : 0 ≤ᵐ[μ] b) (hb1 : ∀ᵐ x ∂μ, b x ≤ 1) {ε σ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) : Integrable (fun x ↦ L x * (b x + ε) ^ σ) μ :=
  hL.mul_bdd ((hbm.aemeasurable.add_const ε).pow_const σ).aestronglyMeasurable
    (c := (1 + ε) ^ σ) (by
      filter_upwards [hb0, hb1] with x (hx0 : 0 ≤ b x) hx1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hσ)

/-- The estimate of `TauCeti.sum_rpow_le_one_of_forall_le_exp` for one coordinate and a fixed
regularization `ε > 0`: if `0 ≤ a ≤ exp (∑ j, ∫ K j log (b j + ε))`, then `a ^ p` is at most
`exp (p ε ∑ j, ∫ K j)` times `∑ j, ∫ (p / σ j) K j (b j + ε) ^ σ j + ε`. -/
private theorem rpow_le_exp_mul_sum_integral_add {κ : Type*} [Fintype κ] {K b : κ → α → ℝ}
    {σ : κ → ℝ} {a p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hK : ∀ j, 0 ≤ᵐ[μ] K j)
    (hKi : ∀ j, Integrable (K j) μ) (hmass : ∑ j, p / σ j * ∫ x, K j x ∂μ = 1)
    (hσ : ∀ j, σ j = 0 ∨ 1 ≤ σ j) (hbm : ∀ j, AEStronglyMeasurable (b j) μ)
    (hb0 : ∀ j, 0 ≤ᵐ[μ] b j) (hb1 : ∀ j, ∀ᵐ x ∂μ, b j x ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.exp (∑ j, ∫ x, K j x * Real.log (b j x + ε) ∂μ)) :
    a ^ p ≤ Real.exp (p * ε * ∑ j, ∫ x, K j x ∂μ) *
      (∑ j, ∫ x, p / σ j * K j x * (b j x + ε) ^ σ j ∂μ + ε) := by
  have hσ0 (j : κ) : 0 ≤ σ j := (hσ j).elim (·.ge) (zero_le_one.trans)
  -- the weights `(p / σ j) K j` against the functions `(b j + ε) ^ σ j`
  have hK'i (j : κ) : Integrable (fun x ↦ p / σ j * K j x) μ := (hKi j).const_mul _
  have hK' (j : κ) : 0 ≤ᵐ[μ] fun x ↦ p / σ j * K j x := by
    filter_upwards [hK j] with x hx using mul_nonneg (div_nonneg hp.le (hσ0 j)) hx
  have hB0 (j : κ) : 0 ≤ᵐ[μ] fun x ↦ (b j x + ε) ^ σ j := by
    filter_upwards [hb0 j] with x (hx : 0 ≤ b j x) using Real.rpow_nonneg (by linarith) _
  have hKB (j : κ) := integrable_mul_add_rpow (hK'i j) (hbm j) (hb0 j) (hb1 j) hε.le (hσ0 j)
  -- integrate the pointwise comparison of the logarithms against `K j`
  have hj (j : κ) : p * ∫ x, K j x * Real.log (b j x + ε) ∂μ ≤
      ∫ x, p / σ j * K j x * Real.log ((b j x + ε) ^ σ j + ε) ∂μ + p * ε * ∫ x, K j x ∂μ := by
    have hKb : Integrable (fun x ↦ K j x * b j x) μ := by
      simpa using integrable_mul_add_rpow (ε := 0) (σ := 1) (hKi j) (hbm j) (hb0 j) (hb1 j)
        le_rfl zero_le_one
    have hlog := integrable_mul_log_add (hK j) (hKi j) (hb0 j) hKb hε
    have hlogB := integrable_mul_log_add (hK' j) (hK'i j) (hB0 j) (hKB j) hε
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hlogB ((hKi j).const_mul _)]
    refine integral_mono_ae (hlog.const_mul _) (hlogB.add ((hKi j).const_mul _)) ?_
    filter_upwards [hK j, hb0 j, hb1 j] with x hx hx0 hx1
    calc p * (K j x * Real.log (b j x + ε)) = K j x * (p * Real.log (b j x + ε)) := by ring
      _ ≤ K j x * (p / σ j * Real.log ((b j x + ε) ^ σ j + ε) + p * ε) :=
        mul_le_mul_of_nonneg_left
          (mul_log_add_le_div_mul_log_rpow_add_add hx0 hx1 hε hp (hσ j)) hx
      _ = _ := by ring
  have hgm : Real.exp (∑ j, ∫ x, p / σ j * K j x * Real.log ((b j x + ε) ^ σ j + ε) ∂μ) ≤
      ∑ j, ∫ x, p / σ j * K j x * (b j x + ε) ^ σ j ∂μ + ε :=
    exp_sum_integral_mul_log_add_le (s := Finset.univ) (fun j _ ↦ hK' j) (fun j _ ↦ hK'i j)
      (by simpa only [integral_const_mul] using hmass) (fun j _ ↦ hB0 j)
      (fun j _ ↦ hKB j) hε
  calc a ^ p ≤ Real.exp (∑ j, ∫ x, K j x * Real.log (b j x + ε) ∂μ) ^ p :=
        Real.rpow_le_rpow ha0 ha hp.le
    _ = Real.exp (p * ∑ j, ∫ x, K j x * Real.log (b j x + ε) ∂μ) := by
        rw [← Real.exp_mul, mul_comm]
    _ ≤ Real.exp (∑ j, ∫ x, p / σ j * K j x * Real.log ((b j x + ε) ^ σ j + ε) ∂μ +
          p * ε * ∑ j, ∫ x, K j x ∂μ) := by
        rw [Real.exp_le_exp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hj j
    _ ≤ _ := by
        rw [Real.exp_add, mul_comm]
        gcongr

/-- Minkowski's inequality against the constant `ε`, integrated against a weight `c K ≥ 0`: if
`∑ k, b k ^ σ ≤ 1` almost everywhere for some `σ ≥ 1`, then
`∑ k, ∫ c K (b k + ε) ^ σ ≤ c (∫ K) (1 + N ^ (1 / σ) ε) ^ σ`, where `N` is the number of
indices. -/
private theorem sum_integral_mul_add_rpow_le [Fintype ι] {K : α → ℝ} {b : ι → α → ℝ}
    {c σ ε : ℝ} (hc : 0 ≤ c) (hσ : 1 ≤ σ) (hK : 0 ≤ᵐ[μ] K) (hKi : Integrable K μ)
    (hKB : ∀ k, Integrable (fun x ↦ c * K x * (b k x + ε) ^ σ) μ) (hb0 : ∀ k, 0 ≤ᵐ[μ] b k)
    (hbσ : ∀ᵐ x ∂μ, ∑ k, b k x ^ σ ≤ 1) (hε : 0 ≤ ε) :
    ∑ k, ∫ x, c * K x * (b k x + ε) ^ σ ∂μ ≤
      c * (∫ x, K x ∂μ) * (1 + (Fintype.card ι : ℝ) ^ (1 / σ) * ε) ^ σ := by
  rw [← integral_finsetSum _ fun k _ ↦ hKB k, ← integral_const_mul, ← integral_mul_const]
  refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hKB k)
    ((hKi.const_mul _).mul_const _) ?_
  filter_upwards [hK, ae_all_iff.2 hb0, hbσ] with x hx hx0 hxσ
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Real.sum_add_const_rpow_le _ hσ (fun k _ ↦ hx0 k)
    hε).trans ?_) (mul_nonneg hc hx)
  have hB : 0 ≤ ∑ k, b k x ^ σ := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hx0 k) _
  rw [Finset.card_univ]
  gcongr
  exact Real.rpow_le_one hB hxσ (one_div_nonneg.2 (by linarith))

/-- **The `ℓ^q` form of the logarithmic estimate.** Let `K j ≥ 0`, `j ∈ κ`, be integrable weights
and let each exponent `σ j` be `0` (standing for `∞`) or at least `1`, with
`∑ j, (p / σ j) ∫ K j = 1`, which forces `p > 0` (a weight with `σ j = 0` does not count). Let the
`b j k : α → ℝ`, `k ∈ ι`, be measurable and nonnegative almost everywhere, with
`∑ k, b j k ^ σ j ≤ 1` almost everywhere when `σ j ≠ 0` and `b j k ≤ 1` almost everywhere when
`σ j = 0`. If `0 ≤ a k ≤ exp (∑ j, ∫ K j log (b j k + ε))` for every `k` and
every `ε > 0`, then

`∑ k, a k ^ p ≤ 1`.

For the complex interpolation method, Calderón's boundary estimate bounds the norms `a k` of the
coordinates of the value at `θ` of a strip function for a couple of finite `ℓ^{qⱼ}` sums in this
way. The weights are the Poisson kernels of the strip at `θ`, the `b j k` are the coordinate norms
on the two boundary lines and `σ j = qⱼ`, and the bound gives the `ℓ^q` estimate for the
interpolated exponent `q = p`. -/
theorem sum_rpow_le_one_of_forall_le_exp {κ : Type*} [Fintype ι] [Fintype κ] {K : κ → α → ℝ}
    {σ : κ → ℝ} {b : κ → ι → α → ℝ} {a : ι → ℝ} {p : ℝ} (hK : ∀ j, 0 ≤ᵐ[μ] K j)
    (hKi : ∀ j, Integrable (K j) μ) (hmass : ∑ j, p / σ j * ∫ x, K j x ∂μ = 1)
    (hσ : ∀ j, σ j = 0 ∨ 1 ≤ σ j) (hbm : ∀ j k, AEStronglyMeasurable (b j k) μ)
    (hb0 : ∀ j k, 0 ≤ᵐ[μ] b j k) (hb1 : ∀ j, σ j = 0 → ∀ k, ∀ᵐ x ∂μ, b j k x ≤ 1)
    (hbσ : ∀ j, σ j ≠ 0 → ∀ᵐ x ∂μ, ∑ k, b j k x ^ σ j ≤ 1) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ k, ∀ ε > 0, a k ≤ Real.exp (∑ j, ∫ x, K j x * Real.log (b j k x + ε) ∂μ)) :
    ∑ k, a k ^ p ≤ 1 := by
  have hσ0 (j : κ) : 0 ≤ σ j := (hσ j).elim (·.ge) (zero_le_one.trans)
  -- the total mass `1` of the weights `(p / σ j) K j ≥ 0` forces `p > 0`
  have hp : 0 < p := by
    by_contra! hp
    have : ∑ j, p / σ j * ∫ x, K j x ∂μ ≤ 0 := Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hp (hσ0 j))
        (integral_nonneg_of_ae (hK j))
    linarith
  -- for `σ j ≠ 0` the bound `b j k ≤ 1` follows from `b j k ^ σ j ≤ ∑ k, b j k ^ σ j ≤ 1`
  have hb1' (j : κ) (k : ι) : ∀ᵐ x ∂μ, b j k x ≤ 1 := by
    by_cases h : σ j = 0
    · exact hb1 j h k
    filter_upwards [ae_all_iff.2 (hb0 j), hbσ j h] with x hx0 hx
    exact not_lt.1 fun h1 ↦ (Real.one_lt_rpow h1 ((hσ0 j).lt_of_ne' h)).not_ge <|
      (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hx0 i) _) (Finset.mem_univ k)).trans hx
  set W := ∑ j, ∫ x, K j x ∂μ
  set N : ℝ := (Fintype.card ι : ℝ)
  -- the bound at the regularization `ε`, which tends to `1` as `ε → 0`
  set f : ℝ → ℝ := fun ε ↦ Real.exp (p * ε * W) *
    (∑ j, p / σ j * (∫ x, K j x ∂μ) * (1 + N ^ (1 / σ j) * ε) ^ σ j + N * ε)
  have hf0 : f 0 = 1 := by simp [f, hmass]
  have hfc : Continuous f :=
    (Real.continuous_exp.comp (by fun_prop)).mul ((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((Real.continuous_rpow_const (hσ0 j)).comp (by fun_prop))).add
        (by fun_prop))
  refine ge_of_tendsto (hf0 ▸ hfc.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) ↦ ?_)
  have hKB (j : κ) (k : ι) := integrable_mul_add_rpow ((hKi j).const_mul (p / σ j)) (hbm j k)
    (hb0 j k) (hb1' j k) hε.le (hσ0 j)
  -- summed over `k`, Minkowski's inequality bounds the integrands
  have hsum (j : κ) : ∑ k, ∫ x, p / σ j * K j x * (b j k x + ε) ^ σ j ∂μ ≤
      p / σ j * (∫ x, K j x ∂μ) * (1 + N ^ (1 / σ j) * ε) ^ σ j := by
    rcases hσ j with h | h
    · simp [h]
    exact sum_integral_mul_add_rpow_le (div_nonneg hp.le (hσ0 j)) h (hK j) (hKi j) (hKB j)
      (hb0 j) (hbσ j (by linarith)) hε.le
  calc ∑ k, a k ^ p
      ≤ ∑ k, Real.exp (p * ε * W) * (∑ j, ∫ x, p / σ j * K j x * (b j k x + ε) ^ σ j ∂μ + ε) :=
        Finset.sum_le_sum fun k _ ↦ rpow_le_exp_mul_sum_integral_add hp hε hK hKi hmass hσ
          (hbm · k) (hb0 · k) (hb1' · k) (ha0 k) (ha k ε hε)
    _ = Real.exp (p * ε * W) *
          (∑ j, ∑ k, ∫ x, p / σ j * K j x * (b j k x + ε) ^ σ j ∂μ + N * ε) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ ≤ f ε := by
        simp only [f]
        gcongr
        exact hsum _

end TauCeti
