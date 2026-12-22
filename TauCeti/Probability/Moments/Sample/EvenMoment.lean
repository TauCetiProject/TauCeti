/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Sample.Mean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Moments.MarcinkiewiczZygmund

/-!
# Even moments of the deviation of a sample mean

Let `ν` be a probability measure and `f` a function in `L^{2m}(ν)` with values in a real inner
product space. Draw a sample `z = (z i)` of size `k ≥ 1` independently from `ν`, that is under
`Measure.pi fun _ ↦ ν`. The sample mean of `f (z i)` deviates from `∫ f dν` by

`𝔼 ‖k⁻¹ ∑ i, f (z i) - ∫ f dν‖ ^ (2m) ≤ (16m / k) ^ m ∫ ‖f‖ ^ (2m) dν`.

This is the moment form of the law of large numbers that the Croot–Sisask lemma uses: with `f`
a translate of a function on a group, it bounds how well an average of `k` random translates
approximates the convolution with a normalised indicator.

The bound combines three estimates. The Marcinkiewicz–Zygmund inequality
(`TauCeti.Probability.integral_norm_sum_pow_le_pow_mul_integral`) bounds the moment of the sum of
the independent centred samples `f (z i) - ∫ f dν` by `(4m) ^ m` times the moment of their square
function. The power mean inequality bounds `(∑ i, ‖x i‖ ^ 2) ^ m` by
`k ^ (m - 1) ∑ i, ‖x i‖ ^ (2m)`.
Finally, centring at the mean costs a factor at most `2 ^ (2m)`: for any `n` and any `f ∈ Lⁿ(ν)`,
`∫ ‖f - ∫ f dν‖ ^ n ≤ 2 ^ n ∫ ‖f‖ ^ n`, by Jensen's inequality `‖∫ f dν‖ ^ n ≤ ∫ ‖f‖ ^ n`
(`TauCeti.integral_norm_sub_integral_pow_le`).

## Main statements

* `TauCeti.integral_norm_sub_integral_pow_le`: the centred moment bound
  `∫ ‖f - ∫ f dν‖ ^ n ≤ 2 ^ n ∫ ‖f‖ ^ n` on a probability space.
* `TauCeti.integral_norm_finiteMean_sub_pow_le_pi`: the even moment bound for the deviation of a
  sample mean, for `f ∈ L^{2m}(ν)`.
* `TauCeti.lintegral_enorm_finiteMean_sub_pow_le_pi`: the same bound in `ℝ≥0∞`, for any almost
  everywhere strongly measurable `f`; its right side is infinite when `f ∉ L^{2m}(ν)`.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §7.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti

variable {M E : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]

/-- **Centring costs at most a factor `2 ^ n`.** On a probability space, the `n`-th moment of
`f ∈ Lⁿ` about its mean is at most `2 ^ n` times its `n`-th moment about `0`. -/
theorem integral_norm_sub_integral_pow_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : M → E} {n : ℕ} (hf : MemLp f n ν) :
    ∫ x, ‖f x - ∫ y, f y ∂ν‖ ^ n ∂ν ≤ 2 ^ n * ∫ x, ‖f x‖ ^ n ∂ν := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set c := ∫ y, f y ∂ν
  have hint : Integrable (fun x ↦ ‖f x‖ ^ n) ν := hf.integrable_norm_pow'
  -- Jensen's inequality for the convex function `‖·‖ ^ n`.
  have hc : ‖c‖ ^ n ≤ ∫ x, ‖f x‖ ^ n ∂ν :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) n).map_integral_le
      (by fun_prop) isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _)
      (hf.integrable (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)) hint
  calc ∫ x, ‖f x - c‖ ^ n ∂ν
      ≤ ∫ x, 2 ^ (n - 1) * (‖f x‖ ^ n + ‖c‖ ^ n) ∂ν := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((hint.add (integrable_const _)).const_mul _) (.of_forall fun x ↦ ?_)
        calc ‖f x - c‖ ^ n ≤ (‖f x‖ + ‖c‖) ^ n := by gcongr; exact norm_sub_le _ _
          _ ≤ 2 ^ (n - 1) * (‖f x‖ ^ n + ‖c‖ ^ n) := add_pow_le (by positivity) (by positivity) n
    _ = 2 ^ (n - 1) * (∫ x, ‖f x‖ ^ n ∂ν + ‖c‖ ^ n) := by
        rw [integral_const_mul, integral_add hint (integrable_const _)]
        simp
    _ ≤ 2 ^ (n - 1) * (2 * ∫ x, ‖f x‖ ^ n ∂ν) := by gcongr; linarith
    _ = 2 ^ n * ∫ x, ‖f x‖ ^ n ∂ν := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]

/-- The power mean inequality, integrated over a sample: for `g ∈ L^{2m}(ν)` and a sample `z` of
size `k` drawn independently from `ν`, `𝔼 (∑ i, ‖g (z i)‖ ^ 2) ^ m ≤ k ^ m ∫ ‖g‖ ^ (2m) dν`. -/
private theorem integral_sum_norm_sq_pow_le_pi {ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    (n : ℕ) {g : M → E} (hg : MemLp g (2 * (n + 1) : ℕ) ν) :
    ∫ z, (∑ i, ‖g (z i)‖ ^ 2) ^ (n + 1) ∂(Measure.pi fun _ : ι ↦ ν) ≤
      (Fintype.card ι : ℝ) ^ (n + 1) * ∫ x, ‖g x‖ ^ (2 * (n + 1)) ∂ν := by
  set P := Measure.pi fun _ : ι ↦ ν
  have hint (i : ι) : Integrable (fun z : ι → M ↦ ‖g (z i)‖ ^ (2 * (n + 1))) P :=
    (hg.comp_measurePreserving (measurePreserving_eval _ i)).integrable_norm_pow'
  have heval (i : ι) : ∫ z, ‖g (z i)‖ ^ (2 * (n + 1)) ∂P = ∫ x, ‖g x‖ ^ (2 * (n + 1)) ∂ν :=
    integral_comp_eval (μ := fun _ : ι ↦ ν) (f := fun x ↦ ‖g x‖ ^ (2 * (n + 1)))
      (hg.aestronglyMeasurable.norm.pow _)
  calc ∫ z, (∑ i, ‖g (z i)‖ ^ 2) ^ (n + 1) ∂P
      ≤ ∫ z, (Fintype.card ι : ℝ) ^ n * ∑ i, ‖g (z i)‖ ^ (2 * (n + 1)) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((integrable_finsetSum _ fun i _ ↦ hint i).const_mul _) (.of_forall fun z ↦ ?_)
        have h := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun i ↦ ‖g (z i)‖ ^ 2)
          (fun _ _ ↦ by positivity) n
        simpa only [card_univ, ← pow_mul, mul_comm 2] using h
    _ = (Fintype.card ι : ℝ) ^ (n + 1) * ∫ x, ‖g x‖ ^ (2 * (n + 1)) ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
        simp only [heval, sum_const, card_univ, nsmul_eq_mul]
        ring

variable {ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The sum form of the even moment bound: for `f ∈ L^{2m}(ν)` and a sample `z` of size `k`
drawn independently from `ν`, `𝔼 ‖∑ i, (f (z i) - ∫ f dν)‖ ^ (2m) ≤ (16mk) ^ m ∫ ‖f‖ ^ (2m) dν`. -/
private theorem integral_norm_sum_sub_integral_pow_le_pi (n : ℕ) {f : M → E}
    (hf : MemLp f (2 * (n + 1) : ℕ) ν) :
    ∫ z, ‖∑ i, (f (z i) - ∫ x, f x ∂ν)‖ ^ (2 * (n + 1)) ∂(Measure.pi fun _ : ι ↦ ν) ≤
      (16 * (n + 1 : ℕ) * Fintype.card ι) ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν := by
  set c := ∫ x, f x ∂ν
  set P := Measure.pi fun _ : ι ↦ ν
  have hfc : MemLp (fun x ↦ f x - c) (2 * (n + 1) : ℕ) ν := hf.sub (memLp_const c)
  have hfc' : MemLp (fun x ↦ f x - c) (2 * (n + 1 : ℕ)) ν := by exact_mod_cast hfc
  -- The centred samples are independent with mean zero.
  have hind : iIndepFun (fun i (z : ι → M) ↦ f (z i) - c) P :=
    iIndepFun_pi (X := fun _ x ↦ f x - c) fun _ ↦ hfc.aestronglyMeasurable.aemeasurable
  have hmean (i : ι) : ∫ z, f (z i) - c ∂P = 0 := by
    refine (integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := fun x ↦ f x - c)
      hfc.aestronglyMeasurable).trans ?_
    rw [integral_sub (hf.integrable (by norm_cast; omega)) (integrable_const c)]
    simp [c]
  -- Marcinkiewicz–Zygmund, the power mean inequality, and the cost of centring.
  have hMZ := Probability.integral_norm_sum_pow_le_pow_mul_integral hind univ
    (fun i _ ↦ hmean i) (n + 1) fun i _ ↦ hfc'.comp_measurePreserving (measurePreserving_eval _ i)
  have hsq := integral_sum_norm_sq_pow_le_pi (ι := ι) n hfc
  have hcent : ∫ x, ‖f x - c‖ ^ (2 * (n + 1)) ∂ν ≤
      4 ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν := by
    simpa only [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      integral_norm_sub_integral_pow_le hf
  calc ∫ z, ‖∑ i, (f (z i) - c)‖ ^ (2 * (n + 1)) ∂P
      ≤ (4 * (n + 1 : ℕ)) ^ (n + 1) * ((Fintype.card ι : ℝ) ^ (n + 1) *
          (4 ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν)) :=
        hMZ.trans (by gcongr; exact hsq.trans (by gcongr))
    _ = (16 * (n + 1 : ℕ) * Fintype.card ι) ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν := by
        rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow]
        ring

/-- **Even moments of the deviation of a sample mean.** For `f ∈ L^{2m}(ν)` and a sample `z` of
size `k ≥ 1` drawn independently from the probability measure `ν`, the sample mean of `f (z i)`
satisfies `𝔼 ‖k⁻¹ ∑ i, f (z i) - ∫ f dν‖ ^ (2m) ≤ (16m / k) ^ m ∫ ‖f‖ ^ (2m) dν`. -/
theorem integral_norm_finiteMean_sub_pow_le_pi [Nonempty ι] (m : ℕ) {f : M → E}
    (hf : MemLp f (2 * m) ν) :
    ∫ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ ^ (2 * m) ∂(Measure.pi fun _ : ι ↦ ν) ≤
      (16 * m / Fintype.card ι) ^ m * ∫ x, ‖f x‖ ^ (2 * m) ∂ν := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- The deviation of the sample mean is `k⁻¹` times the sum of the centred samples.
  have hdev (z : ι → M) : ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ ^ (2 * (n + 1)) =
      ((Fintype.card ι : ℝ) ^ (2 * (n + 1)))⁻¹ *
        ‖∑ i, (f (z i) - ∫ x, f x ∂ν)‖ ^ (2 * (n + 1)) := by
    rw [← finiteMean_sub_const, finiteMean_eq_inv_smul_sum, norm_smul, mul_pow, norm_inv,
      Real.norm_natCast, inv_pow]
  simp only [hdev, integral_const_mul]
  calc ((Fintype.card ι : ℝ) ^ (2 * (n + 1)))⁻¹ *
        ∫ z, ‖∑ i, (f (z i) - ∫ x, f x ∂ν)‖ ^ (2 * (n + 1)) ∂(Measure.pi fun _ : ι ↦ ν)
      ≤ ((Fintype.card ι : ℝ) ^ (2 * (n + 1)))⁻¹ *
          ((16 * (n + 1 : ℕ) * Fintype.card ι) ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν) := by
        gcongr
        exact integral_norm_sum_sub_integral_pow_le_pi n (by exact_mod_cast hf)
    _ = (16 * (n + 1 : ℕ) / Fintype.card ι) ^ (n + 1) * ∫ x, ‖f x‖ ^ (2 * (n + 1)) ∂ν := by
        rw [pow_mul, div_pow, mul_pow _ (Fintype.card ι : ℝ)]
        field_simp [hk.ne']
        ring

/-- **Even moments of the deviation of a sample mean**, in `ℝ≥0∞`: the bound
`TauCeti.integral_norm_finiteMean_sub_pow_le_pi` for any almost everywhere strongly measurable `f`.
For `m ≥ 1` and `f ∉ L^{2m}(ν)` its right side is infinite. -/
theorem lintegral_enorm_finiteMean_sub_pow_le_pi [Nonempty ι] (m : ℕ) {f : M → E}
    (hf : AEStronglyMeasurable f ν) :
    ∫⁻ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ₑ ^ (2 * m)
        ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) * ∫⁻ x, ‖f x‖ₑ ^ (2 * m) ∂ν := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h2m : 2 * m ≠ 0 := by omega
  by_cases hfin : ∫⁻ x, ‖f x‖ₑ ^ (2 * m) ∂ν = ∞
  · have hC : ENNReal.ofReal ((16 * m / Fintype.card ι) ^ m) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (by positivity)
    rw [hfin, ENNReal.mul_top hC]
    exact le_top
  have hmem : MemLp f (2 * m : ℕ) ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast h2m)]
    rw [lintegral_enorm_pow_eq_eLpNorm_pow h2m hf] at hfin
    exact lt_top_iff_ne_top.2 fun h ↦ hfin (by rw [h, ENNReal.top_pow h2m])
  have hmem' : MemLp f (2 * m) ν := by exact_mod_cast hmem
  have hdev : MemLp (fun z : ι → M ↦ finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν) (2 * m : ℕ)
      (Measure.pi fun _ : ι ↦ ν) :=
    hmem.finiteMean_pi.sub (memLp_const _)
  -- Both sides are lower integrals of integrable functions.
  have hL := ofReal_integral_norm_eq_lintegral_eNorm hdev.integrable_norm_pow'
  have hR := ofReal_integral_norm_eq_lintegral_eNorm hmem.integrable_norm_pow'
  simp only [norm_pow, norm_norm, eNorm_pow, eNorm_norm] at hL hR
  rw [← hL, ← hR, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_finiteMean_sub_pow_le_pi m hmem')

end TauCeti
