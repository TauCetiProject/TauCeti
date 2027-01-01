/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.ENNReal
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Minkowski's inequalities for finite families in mixed norms

For a finite family of functions `fᵢ : α → ℝ≥0∞` and exponents `t, p`, compare the `Lᵖ` norm of
the pointwise `ℓᵗ` norm `(∑ᵢ fᵢ ^ t) ^ (1 / t)` with the `ℓᵗ` norm of the `Lᵖ` norms `‖fᵢ‖ₚ`.
Minkowski's inequality gives one comparison on each side of the diagonal `t = p`:

* for `t ≤ p`, `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)`, by the triangle inequality in
  `L^{p / t}` applied to the functions `fᵢ ^ t`;
* for `p ≤ t < ∞`, `(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ`, by Minkowski's integral
  inequality for finite sums in `ℓ^{t / p}`, applied to the functions `fᵢ ^ p`.

Minkowski's integral inequality for a finite family,
`(∑ᵢ (∫⁻ fᵢ) ^ p) ^ (1 / p) ≤ ∫⁻ (∑ᵢ fᵢ ^ p) ^ (1 / p)` for `1 ≤ p`, is the special case of
`TauCeti.lintegral_Lp_lintegral_le` in which one of the two measures is the counting measure on a
finite set, and is proved directly by Hölder's inequality, which needs no σ-finiteness of the
measure `μ` (`TauCeti.sum_Lp_lintegral_le`).

An estimate `‖(∑ⱼ gⱼ ^ t) ^ (1 / t)‖_q ≤ C ‖(∑ⱼ fⱼ ^ t) ^ (1 / t)‖ₚ` that holds for all finite
tuples of pairs `(fⱼ, gⱼ)` of almost everywhere measurable functions from a family, with repetitions
allowed, also holds with coefficients `cⱼ ≥ 0` in the two sums. Repetitions give coefficients in
`ℕ`. For real coefficients, use the integer parts of `n cⱼ`, divide by `n`, and let `n → ∞`. The
family need not be closed under multiples.

These inequalities transfer bounds between a Banach space `X` and the Bochner space `Lᵖ(X)` whose
norm is computed fibrewise, for instance for martingale type and cotype.

## Main results

* `TauCeti.eLpNorm_rpow_sum_rpow_le`: `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)` for
  `0 < t` and `t ≤ p`.
* `TauCeti.rpow_sum_eLpNorm_rpow_le`: `(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ` for
  `0 < t` and `p ≤ t`.
* `TauCeti.eLpNorm_rpow_sum_mul_rpow_le_of_forall_fin`: an estimate between mixed norms for all
  finite tuples from a family gives the estimate for all finite sums with nonnegative coefficients.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.19.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Minkowski's inequality in `Lᵖ(ℓᵗ)` below the diagonal.** For `0 < t` with `t ≤ p`, the `Lᵖ`
norm of the pointwise `ℓᵗ` norm of finitely many functions is at most the `ℓᵗ` norm of their `Lᵖ`
norms: `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)`. -/
theorem eLpNorm_rpow_sum_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (htp : ENNReal.ofReal t ≤ p) :
    eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ ≤
      (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have hp : p / ENNReal.ofReal t * ENNReal.ofReal t = p :=
    ENNReal.div_mul_cancel ht0 ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p / ENNReal.ofReal t := by
    rwa [ENNReal.le_div_iff_mul_le (.inl ht0) (.inl ENNReal.ofReal_ne_top), one_mul]
  set F := fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)
  have hF : AEStronglyMeasurable F μ :=
    ((Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _)
      |>.aestronglyMeasurable
  -- The `t`-th power of the left side is the `L^{p / t}` norm of `∑ᵢ fᵢ ^ t`.
  have hpow (g : α → ℝ≥0∞) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x ↦ g x ^ t) (p / ENNReal.ofReal t) μ = eLpNorm g p μ ^ t := by
    simpa only [eNorm_eq_self, hp] using eLpNorm_eNorm_rpow g hg ht (p := p / ENNReal.ofReal t)
  have hsum : eLpNorm F p μ ^ t ≤ ∑ i ∈ s, eLpNorm (f i) p μ ^ t := by
    calc eLpNorm F p μ ^ t = eLpNorm (∑ i ∈ s, fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := by
          rw [← hpow F hF]
          congr 1
          ext x
          simp only [F, Finset.sum_apply, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
            ENNReal.rpow_one]
      _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := eLpNorm_sum_le hp1
      _ = ∑ i ∈ s, eLpNorm (f i) p μ ^ t :=
          sum_congr rfl fun i hi ↦ hpow _ (hf i hi).aestronglyMeasurable
  calc eLpNorm F p μ = (eLpNorm F p μ ^ t) ^ (1 / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
    _ ≤ _ := by gcongr

/-- **Minkowski's inequality in `Lᵖ(ℓᵗ)` above the diagonal.** For `p ≤ t < ∞`, the `ℓᵗ` norm of
the `Lᵖ` norms of finitely many functions is at most the `Lᵖ` norm of their pointwise `ℓᵗ` norm:
`(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ`. The measure need not be σ-finite. -/
theorem rpow_sum_eLpNorm_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hpt : p ≤ ENNReal.ofReal t) :
    (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) ≤
      eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [sum_congr rfl fun i hi ↦ by
      rw [eLpNorm_exponent_zero (hf i hi).aestronglyMeasurable, ENNReal.zero_rpow_of_pos ht],
      sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 ht)]
    exact zero_le
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpt
  set R := p.toReal
  have hR : 0 < R := ENNReal.toReal_pos hp0 hp
  have hRt : R ≤ t := ENNReal.toReal_le_of_le_ofReal ht.le hpt
  have hP : 1 ≤ t / R := (one_le_div hR).2 hRt
  -- Write every `Lᵖ` norm as the `1 / R`-th power of the integral of the `R`-th power.
  have hnorm (g : α → ℝ≥0∞) (hg : AEMeasurable g μ) :
      eLpNorm g p μ = (∫⁻ x, g x ^ R ∂μ) ^ (1 / R) :=
    eLpNorm_eq_lintegral_rpow hp0 hp hg
  have hF : AEMeasurable (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) μ :=
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _
  have hmink := sum_Lp_lintegral_le s (f := fun i x ↦ f i x ^ R)
    (fun i hi ↦ (hf i hi).pow_const R) hP
  rw [hnorm _ hF]
  have hR0 := hR.ne'
  have ht0 := ht.ne'
  calc (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t)
      = ((∑ i ∈ s, (∫⁻ x, f i x ^ R ∂μ) ^ (t / R)) ^ (1 / (t / R))) ^ (1 / R) := by
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i hi ↦ by
          rw [hnorm _ (hf i hi), ← ENNReal.rpow_mul, one_div_mul_eq_div]]
        congr 1
        field_simp
    _ ≤ (∫⁻ x, (∑ i ∈ s, (f i x ^ R) ^ (t / R)) ^ (1 / (t / R)) ∂μ) ^ (1 / R) :=
        ENNReal.rpow_le_rpow hmink (by positivity)
    _ = (∫⁻ x, ((∑ i ∈ s, f i x ^ t) ^ (1 / t)) ^ R ∂μ) ^ (1 / R) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i _ ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hR0]]
        congr 1
        field_simp

/-- An estimate between mixed norms for all finite tuples of indices in `s`, with repetitions
allowed, gives the estimate for the sums over `s` with coefficients `m i` in `ℕ`: take the tuple
that contains every `i ∈ s` exactly `m i` times. -/
private theorem eLpNorm_sum_natCast_mul_rpow_le_of_forall_fin {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f : ι → α → ℝ≥0∞} {g : ι → β → ℝ≥0∞} {t : ℝ} (ht : 0 < t) {p q C : ℝ≥0∞}
    {s : Finset ι} (H : ∀ (k : ℕ) (σ : Fin k → ι), (∀ j, σ j ∈ s) →
      eLpNorm (fun y ↦ (∑ j, g (σ j) y ^ t) ^ t⁻¹) q ν ≤
        C * eLpNorm (fun x ↦ (∑ j, f (σ j) x ^ t) ^ t⁻¹) p μ) (m : ι → ℕ) :
    eLpNorm (fun y ↦ ∑ i ∈ s, m i * g i y ^ t) (q / .ofReal t) ν ≤
      C ^ t * eLpNorm (fun x ↦ ∑ i ∈ s, m i * f i x ^ t) (p / .ofReal t) μ := by
  let e := (Fintype.equivFin (Σ i : s, Fin (m i))).symm
  have hsum (z : ι → ℝ≥0∞) : ∑ j, z (e j).fst = ∑ i ∈ s, m i * z i := by
    rw [e.sum_comp fun j ↦ z j.fst, Fintype.sum_sigma, ← Finset.sum_coe_sort s]
    simp
  have h := (eLpNorm_rpow_inv_le_mul_iff ht).1 (H _ (fun j ↦ (e j).fst) fun j ↦ (e j).fst.property)
  rwa [funext fun y ↦ hsum fun i ↦ g i y ^ t, funext fun x ↦ hsum fun i ↦ f i x ^ t] at h

/-- **From tuples to nonnegative coefficients.** Let `s` be a finite set of indices, and for `i ∈ s`
let `f i` and `g i` be almost everywhere measurable functions with values in `[0, ∞]`. If
`‖(∑ⱼ g (σ j) ^ t) ^ (1 / t)‖_q ≤ C ‖(∑ⱼ f (σ j) ^ t) ^ (1 / t)‖_p` for all finite tuples `σ` of
indices in `s`, with repetitions allowed, then
`‖(∑ᵢ cᵢ g i ^ t) ^ (1 / t)‖_q ≤ C ‖(∑ᵢ cᵢ f i ^ t) ^ (1 / t)‖_p` for all coefficients `cᵢ ≥ 0`. -/
theorem eLpNorm_rpow_sum_mul_rpow_le_of_forall_fin {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : ι → α → ℝ≥0∞} {g : ι → β → ℝ≥0∞} {t : ℝ} (ht : 0 < t) {p q C : ℝ≥0∞} {s : Finset ι}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) (hg : ∀ i ∈ s, AEMeasurable (g i) ν)
    (H : ∀ (k : ℕ) (σ : Fin k → ι), (∀ j, σ j ∈ s) →
      eLpNorm (fun y ↦ (∑ j, g (σ j) y ^ t) ^ t⁻¹) q ν ≤
        C * eLpNorm (fun x ↦ (∑ j, f (σ j) x ^ t) ^ t⁻¹) p μ) (c : ι → ℝ≥0) :
    eLpNorm (fun y ↦ (∑ i ∈ s, c i * g i y ^ t) ^ t⁻¹) q ν ≤
      C * eLpNorm (fun x ↦ (∑ i ∈ s, c i * f i x ^ t) ^ t⁻¹) p μ := by
  -- It suffices to prove the estimate for the `t`-th powers with an additional factor `b < 1`.
  rw [eLpNorm_rpow_inv_le_mul_iff ht]
  refine (one_mul _).symm.trans_le (ENNReal.mul_le_of_forall_lt fun b' hb' z hz ↦ ?_)
  obtain ⟨b, hb'b, hb₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb'
  refine (mul_le_mul' hb'b.le hz.le).trans ?_
  have hb₀ : 0 < b := ENNReal.coe_pos.1 (bot_le.trans_lt hb'b)
  -- Approximate the coefficients `c i` from below by the fractions `⌊n * c i⌋₊ / n`.
  obtain ⟨n, hn₀, hn⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, b * (n * c i) ≤ ⌊n * c i⌋₊ := by
    refine ((eventually_ne_atTop 0).and ((eventually_all_finset s).2 fun i _ ↦ ?_)).exists
    rcases eq_or_ne (c i) 0 with hi | hi
    · simp [hi]
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
      (pos_iff_ne_zero.2 hi)).eventually_ge_atTop (⌈(b / (1 - b) : ℝ)⌉₊ : ℝ≥0)] with n hn
    exact_mod_cast (Nat.mul_lt_floor (K := ℝ) (b := b) (a := n * c i) (by exact_mod_cast hb₀)
      (by exact_mod_cast hb₁) (by exact_mod_cast hn)).le
  have hfm (d : ι → ℝ≥0∞) : AEMeasurable (fun x ↦ ∑ i ∈ s, d i * f i x ^ t) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ ((hf i hi).pow_const t).const_mul _
  have hgm (d : ι → ℝ≥0∞) : AEMeasurable (fun y ↦ ∑ i ∈ s, d i * g i y ^ t) ν :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ ((hg i hi).pow_const t).const_mul _
  rw [← ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 hn₀) (ENNReal.natCast_ne_top n)]
  calc n * (b * eLpNorm (fun y ↦ ∑ i ∈ s, c i * g i y ^ t) (q / .ofReal t) ν)
      = eLpNorm (fun y ↦ n * b * ∑ i ∈ s, c i * g i y ^ t) (q / .ofReal t) ν := by
        rw [eLpNorm_const_mul_ennreal (hgm _).aestronglyMeasurable, mul_assoc]
    _ ≤ eLpNorm (fun y ↦ ∑ i ∈ s, (⌊n * c i⌋₊ : ℝ≥0∞) * g i y ^ t) (q / .ofReal t) ν := by
        refine eLpNorm_mono_eNorm_ae ((hgm _).const_mul _).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        simp only [eNorm_eq_self, Finset.mul_sum, ← mul_assoc]
        gcongr with i hi
        rw [mul_comm (n : ℝ≥0∞), mul_assoc]
        exact_mod_cast hn i hi
    _ ≤ C ^ t * eLpNorm (fun x ↦ ∑ i ∈ s, (⌊n * c i⌋₊ : ℝ≥0∞) * f i x ^ t) (p / .ofReal t) μ :=
        eLpNorm_sum_natCast_mul_rpow_le_of_forall_fin ht H fun i ↦ ⌊n * c i⌋₊
    _ ≤ C ^ t * eLpNorm (fun x ↦ n * ∑ i ∈ s, c i * f i x ^ t) (p / .ofReal t) μ := by
        gcongr
        refine eLpNorm_mono_eNorm_ae (hfm _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        simp only [eNorm_eq_self, Finset.mul_sum, ← mul_assoc]
        gcongr with i
        exact_mod_cast Nat.floor_le (zero_le (a := n * c i))
    _ = n * (C ^ t * eLpNorm (fun x ↦ ∑ i ∈ s, c i * f i x ^ t) (p / .ofReal t) μ) := by
        rw [eLpNorm_const_mul_ennreal (hfm _).aestronglyMeasurable, mul_left_comm]

end TauCeti
