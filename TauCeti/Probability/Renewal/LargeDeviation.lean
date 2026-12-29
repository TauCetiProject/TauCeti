/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.MeasureTheory.Group.Convolution.Subadditive
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.LocalLimit.UniformBound
import TauCeti.Probability.Moments.FukNagaev
import TauCeti.Probability.Renewal.StableLimit

/-!
# The local large deviation bound for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with
index `-α`, `0 < α < 1`, and let `a` be a quantile norming, that is `n G(a n) → 1`. The `n`-th
convolution power `F^{∗n}` is the law of the `n`-th arrival time `S n` of the renewal process with
gaps of law `F`, and `S n` is of the order of `a n`. The local large deviation bound says that there
is `C` with

  `F^{∗n}([x, x + h]) ≤ C (1 + h) n G(x) / a n`      for every `n`, `x > 0` and `h ≥ 0`.

For `x` of the order of `a n` the right side is of the order `1 / a n`, the uniform bound of the
local limit theorem; far beyond `a n` it is `n G(x)`, the probability that one of the `n` gaps
exceeds `x`, times the uniform bound. This is the estimate that controls the contribution of the
small indices `n` to the renewal measure `∑ n, F^{∗n}` near `x`, which is what strong renewal
theorems with infinite mean need. The bound fails at `x = 0`, where `F^{∗0} = δ₀` charges `[0, h]`.

## Main results

* `MeasureTheory.Measure.exists_measureReal_convolutionPower_Icc_le`: the local large deviation
  bound.
* `MeasureTheory.Measure.exists_mul_measureReal_convolutionPower_Icc_le`: the uniform window
  bound `a k F^{∗k}([z, z + h]) ≤ C (1 + h)` for all `k`, `z` and `h`, from the local limit theorem.
* `ProbabilityTheory.iIndepFun.exists_measureReal_sum_range_mem_Icc_le_rpow`: for independent gaps
  `X i` of law `F`, the bound `C (1 + h) (n G(x)) ^ (1 / (2 γ)) / a n` for the probability that
  `S n` lies in `[x, x + h]` and no gap exceeds `γ x`.

## Proof

Write `y = x / 2`, `F_≤` for the restriction of `F` to `[0, y]` and `F_>` for the restriction to
`(y, ∞)`. By the uniform bound of the local limit theorem
(`ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le`), applied to the arrival times,
which converge in distribution after division by `a n` to a positive stable law
(`TauCeti.Probability.tendstoInDistribution_arrival_div`), every window of length `h` has
`F^{∗k}`-mass at most `C₁ / a k`, where `C₁` is a multiple of `1 + h`.

* *A gap above `y`.* By the binomial bound
  `(F_≤ + F_>)^{∗n} ≤ F_≤^{∗n} + n F^{∗(n-1)} ∗ F_>`
  (`MeasureTheory.Measure.add_convolutionPower_succ_le`), it remains to bound
  `(F^{∗(n-1)} ∗ F_>)([x, x + h]) ≤ G(y) C₁ / a (n - 1)`.
* *No gap above `y`.* Split `F_≤^{∗n} = F_≤^{∗m} ∗ F_≤^{∗(n-m)}` with `m = ⌈n / 2⌉`. A sum of two
  terms in `[x, x + h]` has a term at least `y`, so the mass of `[x, x + h]` is at most
  `F_≤^{∗m}([y, ∞)) C₁ / a (n - m) + F_≤^{∗(n-m)}([y, ∞)) C₁ / a m`. By Markov's inequality and the
  subadditivity of the mean along convolution powers, `F_≤^{∗j}([y, ∞)) ≤ j E[X; X ≤ y] / y`, and
  Karamata's theorem bounds the truncated mean by a multiple of `y G(y)`
  (`TauCeti.exists_setIntegral_rpow_le_mul_tailFn`).

Finally `G(y) ≤ K G(x)` by regular variation, and the norming constants at `n - 1`, `m` and
`n - m` are at least a fixed multiple of `a n`, since `a` is regularly varying with index `1 / α`.

If all gaps are at most `γ x`, one of the two halves of the sum is at least `x / 2`, and the
Fuk–Nagaev inequality in place of Markov's gives this a probability of the order
`(n G(x)) ^ (1 / (2 γ))`. The other half has to fall into a window of length `h`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Theorem 1.1, (1.6), and §3, Steps 1–3.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- **Markov's inequality for a truncated convolution power.** The `m`-th convolution power of the
restriction of a probability measure `F` to `[0, y]` gives `[y, ∞)` a mass at most
`m ∫_{[0, y]} p dF(p) / y`, stated in multiplied-out form. -/
private theorem mul_convolutionPower_restrict_Iic_Ici_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (y : ℝ≥0) (m : ℕ) :
    y * (F.restrict (Iic y)).convolutionPower m (Ici y) ≤ m * ∫⁻ p in Iic y, (p : ℝ≥0∞) ∂F := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [not_le.2 (pos_iff_ne_zero.2 hy)]
  -- Adding the missing mass at `0` gives a probability measure with the same mean.
  set G := F.restrict (Iic y) + F (Iic y)ᶜ • dirac 0
  have : IsProbabilityMeasure G := ⟨by
    simp only [G, add_apply, smul_apply, restrict_apply_univ, measure_univ, smul_eq_mul, mul_one,
      measure_add_measure_compl measurableSet_Iic]⟩
  have hG : ∫⁻ p, (p : ℝ≥0∞) ∂G = ∫⁻ p in Iic y, (p : ℝ≥0∞) ∂F := by
    simp [G, lintegral_add_measure]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := G.convolutionPower m)
    measurable_coe_nnreal_ennreal.aemeasurable y
  simp only [ENNReal.coe_le_coe, Ici_def] at hmarkov
  calc (y : ℝ≥0∞) * (F.restrict (Iic y)).convolutionPower m (Ici y)
      ≤ y * G.convolutionPower m (Ici y) :=
        mul_le_mul_right (convolutionPower_mono (Measure.le_add_right le_rfl) m _) _
    _ ≤ ∫⁻ p, (p : ℝ≥0∞) ∂G.convolutionPower m := hmarkov
    _ ≤ m * ∫⁻ p, (p : ℝ≥0∞) ∂G :=
        lintegral_convolutionPower_le_mul G measurable_coe_nnreal_ennreal
          (fun p q ↦ (ENNReal.coe_add p q).le) hm
    _ = m * ∫⁻ p in Iic y, (p : ℝ≥0∞) ∂F := by rw [hG]

/-- **Markov's inequality for a truncated convolution power and a regularly varying tail.** If the
tail of `F` is regularly varying with index `-α`, `α < 1`, there is `K > 0` such that for every
`y > 0` and every `j`, the `j`-th convolution power of the restriction of `F` to `[0, y]` gives
`[y, ∞)` a mass at most `j K F((y, ∞))`. -/
private theorem exists_measureReal_convolutionPower_restrict_Iic_Ici_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    ∃ K > 0, ∀ y : ℝ≥0, 0 < y → ∀ j : ℕ,
      ((F.restrict (Iic y)).convolutionPower j).real (Ici y) ≤ j * K * tailFn F y := by
  obtain ⟨K, hK, hmean⟩ := exists_setIntegral_rpow_le_mul_tailFn F hF (t := 1) hα
  refine ⟨K, hK, fun y hy j ↦ ?_⟩
  -- Karamata's theorem: the truncated mean is at most `K y F((y, ∞))`.
  have hint : ∫⁻ p in Iic y, (p : ℝ≥0∞) ∂F ≤ ENNReal.ofReal (K * y * tailFn F y) := by
    have h := hmean y (NNReal.coe_pos.2 hy)
    simp only [Real.rpow_one, NNReal.coe_le_coe, Iic_def] at h
    rw [lintegral_coe_eq_integral _ (Measure.integrableOn_of_bounded (M := y) (by finiteness)
      measurable_coe_nnreal_real.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun p hp ↦ by simpa using hp)))]
    exact ENNReal.ofReal_le_ofReal h
  have hT := tailFn_nonneg F y
  have hy0 : (y : ℝ≥0∞) ≠ 0 := by simpa using hy.ne'
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((ENNReal.mul_le_mul_iff_right hy0 ENNReal.coe_ne_top).1
      ((mul_convolutionPower_restrict_Iic_Ici_le F y j).trans
        ((mul_le_mul_right hint _).trans_eq ?_)))
  simp only [ENNReal.ofReal_mul, mul_nonneg, hK.le, NNReal.coe_nonneg, Nat.cast_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  ring

/-- **The decomposition at half the threshold.** Let `y = x / 2` and let `F_≤` be the restriction
of `F` to `[0, y]`. If every window of length `h` has `F^{∗j}`-mass at most `w j`, and
`F_≤^{∗j}([y, ∞)) ≤ M j` for every `j`, then, with `n = k + 1` and `m = n - n / 2`,
`F^{∗n}([x, x + h]) ≤ M m w (n - m) + M (n - m) w m + n F((y, ∞)) w k`. -/
private theorem measureReal_convolutionPower_succ_Icc_le (F : Measure ℝ≥0)
    [IsFiniteMeasure F] {h x : ℝ≥0} {w M : ℕ → ℝ}
    (hW : ∀ j z, (F.convolutionPower j).real (Icc z (z + h)) ≤ w j)
    (hM : ∀ j, ((F.restrict (Iic (x / 2))).convolutionPower j).real (Ici (x / 2)) ≤ M j)
    (k : ℕ) :
    (F.convolutionPower (k + 1)).real (Icc x (x + h)) ≤
      M ((k + 1) - (k + 1) / 2) * w ((k + 1) / 2) + M ((k + 1) / 2) * w ((k + 1) - (k + 1) / 2) +
        ((k + 1 : ℕ) : ℝ) * (tailFn F ((x / 2 : ℝ≥0) : ℝ) * w k) := by
  set F₁ := F.restrict (Iic (x / 2))
  set F₂ := F.restrict (Iic (x / 2))ᶜ
  set m := (k + 1) - (k + 1) / 2
  set m' := (k + 1) / 2
  have hw (j : ℕ) : 0 ≤ w j := measureReal_nonneg.trans (hW j 0)
  have hM0 (j : ℕ) : 0 ≤ M j := measureReal_nonneg.trans (hM j)
  have hT0 := tailFn_nonneg F ((x / 2 : ℝ≥0) : ℝ)
  have hWe (j : ℕ) (z : ℝ≥0) :
      F.convolutionPower j (Icc z (z + h)) ≤ ENNReal.ofReal (w j) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hW j z)
  have hW₁ (j : ℕ) (z : ℝ≥0) : F₁.convolutionPower j (Icc z (z + h)) ≤ ENNReal.ofReal (w j) :=
    (convolutionPower_mono restrict_le_self j _).trans (hWe j z)
  have hMe (j : ℕ) : F₁.convolutionPower j (Ici (x / 2)) ≤ ENNReal.ofReal (M j) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hM j)
  -- The binomial bound `F^{∗n} ≤ F₁^{∗n} + n F^{∗k} ∗ F₂`.
  have hbin := le_iff'.1 (add_convolutionPower_succ_le F₁ F₂ k) (Icc x (x + h))
  rw [restrict_add_restrict_compl measurableSet_Iic, add_apply, smul_apply, smul_eq_mul] at hbin
  -- No gap above `x / 2`: split the power into two halves.
  have hhalf : F₁.convolutionPower (k + 1) (Icc x (x + h)) ≤
      ENNReal.ofReal (M m * w m') + ENNReal.ofReal (M m' * w m) := by
    rw [ENNReal.ofReal_mul (hM0 _), ENNReal.ofReal_mul (hM0 _),
      show k + 1 = m + m' from (Nat.sub_add_cancel (Nat.div_le_self _ 2)).symm,
      convolutionPower_add]
    exact (conv_Icc_le_add_of_forall_measure_Icc_le _ _ (hW₁ _) (hW₁ _) x).trans
      (by gcongr <;> exact hMe _)
  -- A gap above `x / 2`.
  have hgap : (F.convolutionPower k ∗ F₂) (Icc x (x + h)) ≤
      ENNReal.ofReal (tailFn F ((x / 2 : ℝ≥0) : ℝ) * w k) := by
    rw [conv_comm]
    refine (conv_Icc_le_mul_of_forall_measure_Icc_le F₂ _ (hWe k) x).trans_eq ?_
    rw [ENNReal.ofReal_mul hT0, tailFn_coe, ofReal_measureReal, restrict_apply_univ, compl_Iic]
  have h1 := mul_nonneg (hM0 m) (hw m')
  have h2 := mul_nonneg (hM0 m') (hw m)
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) (mul_nonneg hT0 (hw k))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((hbin.trans (add_le_add hhalf (mul_le_mul_right hgap _))).trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add h1 h2,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_succ]

/-- **The uniform window bound for the convolution powers.** Let `F` be a probability measure on
`ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, and let `a`
be a quantile norming, `n G(a n) → 1`. Then there is `C` with
`a k F^{∗k}([z, z + h]) ≤ C (1 + h)` for every `k`, every `z` and every `h ≥ 0`. -/
theorem exists_mul_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ C, ∀ (k : ℕ) (z h : ℝ≥0),
      a k * (F.convolutionPower k).real (Icc z (z + h)) ≤ C * (1 + h) := by
  -- Realize `F` as the law of the coordinates of a product space.
  set P := Measure.infinitePi fun _ : ℕ ↦ F
  set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun i ω ↦ ω i
  have hindep : iIndepFun T P := iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib (T n) (T 0) P P := F.identDistrib_eval_infinitePi n 0
  have hmap : P.map (T 0) = F := infinitePi_map_eval _ 0
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hconv := tendstoInDistribution_arrival_div hindep hid hα (hmap ▸ hF) (hmap ▸ han)
  have hν : ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
    rw [positiveStableMeasure_def]
    exact not_isDegenerate_stableMeasure
      (positiveStableScale_pos hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))) _
  obtain ⟨C, hC⟩ := iIndepFun.exists_abs_mul_measureReal_Icc_le (b := fun _ ↦ 0)
    (hindep.comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ)) fun _ ↦ measurable_coe_nnreal_real)
    (fun i ↦ (hid i).comp measurable_coe_nnreal_real) hν
    (by simpa [arrival_def, T] using hconv)
  refine ⟨C, fun k z h ↦ ?_⟩
  have hlaw := (hasLaw_arrival hindep hid k).map_eq
  rw [hmap] at hlaw
  have hset : arrival T k ⁻¹' Icc z (z + h) =
      {ω | ∑ i ∈ Finset.range k, (T i ω : ℝ) ∈ Icc (z : ℝ) (z + h)} := by
    ext ω
    simp [arrival_def, ← NNReal.coe_le_coe]
  rw [← hlaw, map_measureReal_apply_of_aemeasurable
    (aemeasurable_arrival (fun i ↦ (measurable_pi_apply i).aemeasurable) k) measurableSet_Icc,
    hset]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
    (hC k z h h.coe_nonneg)

/-- The norming constants are comparable on ranges `k ≤ n ≤ 2 k + 1`: there is `c > 0` with
`c a n ≤ a k` for all such `n` and `k`. -/
private theorem exists_pos_mul_le_of_le_two_mul_add_one {ρ : ℝ} {a : ℕ → ℝ}
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (ha : ∀ n, 0 < a n) :
    ∃ c > 0, ∀ n k : ℕ, k ≤ n → n ≤ 2 * k + 1 → c * a n ≤ a k := by
  obtain ⟨C, hC, hle⟩ := h.exists_pos_forall_mem_Icc_le_mul_of_natCeil (fun n _ ↦ ha n)
    (b := 1) (c := 3) one_pos
  refine ⟨min C⁻¹ (a 0 / a 1), lt_min (inv_pos.2 hC) (div_pos (ha 0) (ha 1)),
    fun n k hkn hnk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · -- Taking `m = n = 1` shows `C ≥ 1`.
      have hC1 : 1 ≤ C := le_of_mul_le_mul_right (by simpa using hle 1 1 (by norm_num)) (ha 1)
      exact mul_le_of_le_one_left (ha 0).le ((min_le_left _ _).trans (inv_le_one_of_one_le₀ hC1))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (ha 1).le).trans_eq
        (div_mul_cancel₀ _ (ha 1).ne')
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hnk' := hle n k ⟨(one_le_div hk0).2 (by exact_mod_cast hkn),
    (div_le_iff₀ hk0).2 (by exact_mod_cast (by omega : n ≤ 3 * k))⟩
  calc min C⁻¹ (a 0 / a 1) * a n ≤ C⁻¹ * (C * a k) :=
        mul_le_mul (min_le_left _ _) hnk' (ha n).le (inv_pos.2 hC).le
    _ = a k := by field_simp

/-- **The local large deviation bound.** Let `F` be a probability measure on `ℝ≥0` whose tail
`G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, and let `a` be a quantile
norming, `a n > 0` with `n G(a n) → 1`. Then there is `C` with
`F^{∗n}([x, x + h]) ≤ C (1 + h) n G(x) / a n` for every `n`, every `x > 0` and every `h ≥ 0`. -/
theorem exists_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ≥0), 0 < x →
      (F.convolutionPower n).real (Icc x (x + h)) ≤ C * (1 + h) * n * tailFn F x / a n := by
  obtain ⟨C₀, hC₀⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han
  obtain ⟨K₁, hK₁, hmark⟩ := exists_measureReal_convolutionPower_restrict_Iic_Ici_le F hα.2 hF
  obtain ⟨K₂, hK₂, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF (c := 1 / 2) one_half_pos
  obtain ⟨c, hc, hca⟩ := exists_pos_mul_le_of_le_two_mul_add_one
    (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn F) (neg_lt_zero.2 hα.1)
      one_ne_zero han) ha
  refine ⟨(2 * K₁ + 1) * C₀ * K₂ / c, fun n x h hx ↦ ?_⟩
  set C₁ := C₀ * (1 + h) with hC₁
  have hC₁0 : 0 ≤ C₁ := (mul_nonneg (ha 0).le measureReal_nonneg).trans (hC₀ 0 0 h)
  rcases n with _ | k
  · simp [not_le.2 hx]
  have hw0 (j : ℕ) : 0 ≤ C₁ / a j := div_nonneg hC₁0 (ha j).le
  have hdec := measureReal_convolutionPower_succ_Icc_le F (w := fun j ↦ C₁ / a j)
    (fun j z ↦ (le_div_iff₀' (ha j)).2 (hC₀ j z h)) (hmark (x / 2) (half_pos hx)) k
  set n := k + 1
  -- The tail at `x / 2` and the norming constants at `k`, `n / 2` and `n - n / 2` are comparable
  -- with the tail at `x` and the norming constant at `n`.
  have hTy : tailFn F ((x / 2 : ℝ≥0) : ℝ) ≤ K₂ * tailFn F x := by
    simpa [div_eq_inv_mul] using htail x
  have hw (j : ℕ) (hj : j ≤ n) (hj' : n ≤ 2 * j + 1) : C₁ / a j ≤ C₁ / (c * a n) :=
    div_le_div_of_nonneg_left hC₁0 (mul_pos hc (ha n)) (hca n j hj hj')
  have hj (j : ℕ) (hj : j ≤ n) :
      j * K₁ * tailFn F ((x / 2 : ℝ≥0) : ℝ) ≤ n * K₁ * (K₂ * tailFn F x) := by
    have := tailFn_nonneg F ((x / 2 : ℝ≥0) : ℝ)
    gcongr
  have hB : 0 ≤ n * K₁ * (K₂ * tailFn F x) := by
    have := tailFn_nonneg F x
    positivity
  refine hdec.trans ?_
  calc _ ≤ n * K₁ * (K₂ * tailFn F x) * (C₁ / (c * a n)) +
          n * K₁ * (K₂ * tailFn F x) * (C₁ / (c * a n)) +
          n * (K₂ * tailFn F x * (C₁ / (c * a n))) := by
        refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
        · exact mul_le_mul (hj _ (by omega)) (hw _ (by omega) (by omega)) (hw0 _) hB
        · exact mul_le_mul (hj _ (by omega)) (hw _ (by omega) (by omega)) (hw0 _) hB
        · exact mul_le_mul hTy (hw k (by omega) (by omega)) (hw0 _)
            (mul_nonneg hK₂.le (tailFn_nonneg F x))
    _ = (2 * K₁ + 1) * C₀ * K₂ / c * (1 + h) * n * tailFn F x / a n := by
        rw [hC₁]
        field_simp
        ring

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0} {α : ℝ} {a : ℕ → ℝ}

/-! ### Sums without a large gap -/

/-- Let `s` and `t` be disjoint blocks of independent variables. If the sum over `t` gives every
window of length `h` a mass at most `Q`, then the probability that the sum over `s ∪ t` lies in a
given window of length `h`, jointly with an event `E` of the block `s`, is at most `Q * P E`. -/
private theorem measureReal_sum_union_mem_Icc_le (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {s t : Finset ℕ} (hst : Disjoint s t)
    {E : Set (s → ℝ≥0)} (hE : MeasurableSet E) {Q h : ℝ}
    (hQ : ∀ y, P.real {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc y (y + h)} ≤ Q) (x : ℝ) :
    P.real {ω | ∑ i ∈ s ∪ t, (X i ω : ℝ) ∈ Icc x (x + h) ∧ (fun i : s ↦ X i ω) ∈ E} ≤
      Q * P.real {ω | (fun i : s ↦ X i ω) ∈ E} := by
  have := hindep.isProbabilityMeasure
  have hQ0 : 0 ≤ Q := measureReal_nonneg.trans (hQ 0)
  have hY : AEMeasurable (fun ω (i : s) ↦ X i ω) P := aemeasurable_pi_iff.2 fun i ↦ hX i
  have hZ : AEMeasurable (fun ω (i : t) ↦ X i ω) P := aemeasurable_pi_iff.2 fun i ↦ hX i
  let S : Set ((s → ℝ≥0) × (t → ℝ≥0)) :=
    {p | ∑ i, (p.1 i : ℝ) + ∑ i, (p.2 i : ℝ) ∈ Icc x (x + h)}
  have hS : MeasurableSet S := measurableSet_preimage (by fun_prop) measurableSet_Icc
  have key := (hindep.indepFun_finset₀ s t hst hX).setLIntegral_comp_le_mul_lintegral hY hZ hS
    (f := E.indicator 1) (measurable_one.indicator hE) (b := ENNReal.ofReal Q)
    (.of_forall fun y ↦ ?_)
  · have hEP : NullMeasurableSet {ω | (fun i : s ↦ X i ω) ∈ E} P := hY.nullMeasurable hE
    have hcomp : (fun ω ↦ E.indicator (1 : (s → ℝ≥0) → ℝ≥0∞) fun i : s ↦ X i ω) =
        {ω | (fun i : s ↦ X i ω) ∈ E}.indicator 1 := rfl
    have hEr (A : Set Ω) := hEP.mono_ac (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := P) (s := A)))
    rw [hcomp, lintegral_indicator_one₀ hEP, lintegral_indicator_one₀ (hEr _),
      Measure.restrict_apply₀ (hEr _)] at key
    have hset : {ω | ∑ i ∈ s ∪ t, (X i ω : ℝ) ∈ Icc x (x + h) ∧ (fun i : s ↦ X i ω) ∈ E} =
        {ω | (fun i : s ↦ X i ω) ∈ E} ∩ (fun ω ↦ (fun i : s ↦ X i ω, fun i : t ↦ X i ω)) ⁻¹' S := by
      ext ω
      simp only [S, Finset.sum_union hst, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        Finset.sum_coe_sort s fun i ↦ (X i ω : ℝ), Finset.sum_coe_sort t fun i ↦ (X i ω : ℝ),
        and_comm]
    have h := ENNReal.toReal_mono (by finiteness) key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ0, ← hset] at h
  · rw [Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_left hS)]
    refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hQ0).2
      (le_of_eq_of_le ?_ (hQ (x - ∑ i, (y i : ℝ))))
    congr 2
    ext ω
    simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, Finset.sum_coe_sort t fun i ↦ (X i ω : ℝ)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The uniform window bound for the sum over a block `t`, in terms of the norming constant at any
`n` with `|t| ≤ n ≤ 2 |t| + 1`. -/
private theorem exists_measureReal_sum_mem_Icc_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) :
    ∃ C ≥ 0, ∀ (n : ℕ) (t : Finset ℕ), t.card ≤ n → n ≤ 2 * t.card + 1 → ∀ x h : ℝ, 0 ≤ h →
      P.real {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc x (x + h)} ≤ C * (1 + h) / a n := by
  have := hindep.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).2 ‹IsProbabilityMeasure P›
  obtain ⟨C, hC⟩ := (P.map (X 0)).exists_mul_measureReal_convolutionPower_Icc_le hα hF han
  have hC0 : 0 ≤ C := by
    simpa using (mul_nonneg (ha 0).le measureReal_nonneg).trans (hC 0 0 0)
  obtain ⟨c, hc, hca⟩ := Measure.exists_pos_mul_le_of_le_two_mul_add_one
    (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn _) (neg_lt_zero.2 hα.1)
      one_ne_zero han) ha
  refine ⟨C / c, by positivity, fun n t htn hnt x h hh ↦ ?_⟩
  lift h to ℝ≥0 using hh
  -- As the sum is nonnegative, the window may be moved to `[0, ∞)`.
  have hsub : {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc x (x + h)} ⊆
      {ω | ∑ i ∈ t, X i ω ∈ Icc x.toNNReal (x.toNNReal + h)} := fun ω ⟨h1, h2⟩ ↦ by
    refine ⟨Real.toNNReal_le_iff_le_coe.2 (by simpa using h1), ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    exact h2.trans (by gcongr; exact Real.le_coe_toNNReal x)
  have hlaw := (hindep.hasLaw_finset_sum_convolutionPower
    (fun i ↦ ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩) t).measureReal_eq
      (p := (· ∈ Icc x.toNNReal (x.toNNReal + h))) measurableSet_Icc
  have hcn : 0 < c * a n := mul_pos hc (ha n)
  calc _ ≤ ((P.map (X 0)).convolutionPower t.card).real (Icc x.toNNReal (x.toNNReal + h)) :=
        (measureReal_mono hsub).trans_eq
          (by simpa only [Finset.sum_apply, ofPred_mem_eq] using hlaw)
    _ ≤ C * (1 + h) / a t.card := (le_div_iff₀' (ha _)).2 (hC _ _ h)
    _ ≤ C * (1 + h) / (c * a n) := by gcongr; exact hca n _ htn hnt
    _ = _ := by field_simp

/-- The event that a sum of coordinates is at least `u` while each of its terms is at most `v` is
measurable. -/
private theorem measurableSet_le_sum_and_forall_le {ι : Type*} (s : Finset ι) (u v : ℝ) :
    MeasurableSet {w : ι → ℝ≥0 | u ≤ ∑ i ∈ s, (w i : ℝ) ∧ ∀ i ∈ s, (w i : ℝ) ≤ v} := by
  have hm (i : ι) : Measurable fun w : ι → ℝ≥0 ↦ (w i : ℝ) :=
    (measurable_pi_apply i).coe_nnreal_real
  simp only [ofPred_and, ofPred_forall]
  exact (measurableSet_le measurable_const (Finset.measurable_fun_sum s fun i _ ↦ hm i)).inter
    (s.measurableSet_biInter fun i _ ↦ measurableSet_le (hm i) measurable_const)

/-- The Fuk–Nagaev bound at half the level, for a block of consecutive variables. -/
private theorem exists_measureReal_sum_Ico_ge_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α < 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K ≥ 0, ∀ (l m n : ℕ), m ≤ l + n → ∀ x : ℝ, 0 < x →
      P.real {ω | x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧
        ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} ≤
        K * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ := by
  have := hindep.isProbabilityMeasure
  obtain ⟨K, hK0, hK⟩ := hindep.exists_measureReal_sum_range_ge_le_tailFn hid hα hF (2 * γ)
  obtain ⟨K', hK'0, hK'⟩ := exists_tailFn_mul_le_mul_tailFn (P.map (X 0)) hF one_half_pos
  refine ⟨Real.exp (2 * γ)⁻¹ * (K * K') ^ (2 * γ)⁻¹, by positivity, fun l m n hn x hx ↦ ?_⟩
  -- The block has the law of an initial block of the same length.
  have hshift : P.real {ω | x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧
        ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} =
      P.real {ω | x / 2 ≤ ∑ i ∈ Finset.range (m - l), (X i ω : ℝ) ∧
        ∀ i < m - l, (X i ω : ℝ) ≤ 2 * γ * (x / 2)} := by
    let A : Set (ℕ → ℝ≥0) := {w | x / 2 ≤ ∑ i ∈ Finset.range (m - l), (w i : ℝ) ∧
      ∀ i ∈ Finset.range (m - l), (w i : ℝ) ≤ 2 * γ * (x / 2)}
    have hA : MeasurableSet A := measurableSet_le_sum_and_forall_le _ _ _
    have hlaw (j : ℕ) : P.real {ω | (fun k ↦ X (j + k) ω) ∈ A} =
        (Measure.infinitePi fun _ : ℕ ↦ P.map (X 0)).real A := by
      rw [← hindep.map_shift_eq_infinitePi hid j, map_measureReal_apply_of_aemeasurable
        (aemeasurable_pi_iff.2 fun k ↦ (hid (j + k)).aemeasurable_fst) hA]
      rfl
    have h := (hlaw l).trans (hlaw 0).symm
    simp only [A, mem_ofPred_eq, zero_add, Finset.mem_range] at h
    rw [← h]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_Ico_eq_sum_range, Finset.mem_Ico]
    refine and_congr_right fun _ ↦ ⟨fun H i hi ↦ ?_, fun H i hi ↦ ?_⟩
    · exact (H (l + i) ⟨by omega, by omega⟩).trans_eq (by ring)
    · have := H (i - l) (by omega)
      rw [Nat.add_sub_cancel' hi.1] at this
      exact this.trans_eq (by ring)
  rw [hshift]
  refine (hK (m - l) (x / 2) (by positivity)).trans ?_
  have hF0 := tailFn_nonneg (P.map (X 0))
  rw [mul_assoc (Real.exp _), ← Real.mul_rpow (by positivity) (mul_nonneg n.cast_nonneg (hF0 x))]
  gcongr Real.exp _ * ?_ ^ _
  · have := hF0 (x / 2)
    positivity
  calc K * (m - l : ℕ) * tailFn (P.map (X 0)) (x / 2)
      ≤ K * n * (K' * tailFn (P.map (X 0)) x) := by
        have := hF0 (x / 2)
        gcongr
        · omega
        · exact (congrArg _ (by ring)).trans_le (hK' x)
    _ = _ := by ring

/-- The contribution of the event that a block `s` of consecutive indices carries half of the
sum. -/
private theorem exists_measureReal_sum_mem_Icc_and_half_le_sum_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ C, ∀ (l m n : ℕ) (t : Finset ℕ), Disjoint (Finset.Ico l m) t →
      Finset.Ico l m ∪ t = Finset.range n → n ≤ 2 * t.card + 1 → ∀ x h : ℝ, 0 < x → 0 ≤ h →
      P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧ ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} ≤
        C * (1 + h) * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ / a n := by
  obtain ⟨C, hC0, hC⟩ := exists_measureReal_sum_mem_Icc_le hindep hid hα hF ha han
  obtain ⟨K, _, hK⟩ := exists_measureReal_sum_Ico_ge_le hindep hid hα.2 hF hγ
  refine ⟨C * K, fun l m n t hst hn hnt x h hx hh ↦ ?_⟩
  have hcard : (Finset.Ico l m).card + t.card = n := by
    rw [← Finset.card_union_of_disjoint hst, hn, Finset.card_range]
  rw [Nat.card_Ico] at hcard
  let E : Set (Finset.Ico l m → ℝ≥0) :=
    {w | x / 2 ≤ ∑ i, (w i : ℝ) ∧ ∀ i ∈ Finset.univ, (w i : ℝ) ≤ γ * x}
  have hE : MeasurableSet E := measurableSet_le_sum_and_forall_le _ _ _
  have hmem (ω : Ω) : (fun i : Finset.Ico l m ↦ X i ω) ∈ E ↔
      x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧ ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x := by
    simp only [E, mem_ofPred_eq, Finset.sum_coe_sort _ fun i ↦ (X i ω : ℝ),
      Finset.mem_univ, true_imp_iff, Subtype.forall]
  have key := measureReal_sum_union_mem_Icc_le hindep (fun i ↦ (hid i).aemeasurable_fst) hst hE
    (fun y ↦ hC n t (by omega) hnt y h hh) x
  simp only [hn, hmem] at key
  have := ha n
  calc _ ≤ _ := key
    _ ≤ C * (1 + h) / a n * (K * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹) := by
        gcongr
        exact hK l m n (by omega) x hx
    _ = _ := by ring

/-- **The local bound for sums without a large gap.** Let `X 0, X 1, …` be independent identically
distributed nonnegative random variables whose tail `G(x) = P(X 0 > x)` is regularly varying with
index `-α`, `0 < α < 1`, let `a` be a quantile norming, `a n > 0` with `n G(a n) → 1`, and let `γ`
be real. There is `C` such that, for all `n`, all `x > 0` and all `h ≥ 0`, the probability that
`X 0 + ⋯ + X (n - 1)` lies in `[x, x + h]` while `X i ≤ γ x` for every `i < n` is at most
`C (1 + h) (n G(x)) ^ (1 / (2 γ)) / a n`.

The bound has content for `γ > 0`; for `γ ≤ 0` the event is null. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_measureReal_sum_range_mem_Icc_le_rpow
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) (γ : ℝ) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ), 0 < x → 0 ≤ h →
      P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ γ * x} ≤
        C * (1 + h) * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ / a n := by
  have := hindep.isProbabilityMeasure
  rcases le_or_gt γ 0 with hγ | hγ
  · refine ⟨0, fun n x h hx _ ↦ ?_⟩
    have hempty : {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ γ * x} = ∅ := eq_empty_of_forall_notMem fun ω ⟨hS, hmax⟩ ↦
      (hS.1.trans (Finset.sum_nonpos fun i hi ↦ (hmax i (Finset.mem_range.1 hi)).trans
        (mul_nonpos_of_nonpos_of_nonneg hγ hx.le))).not_gt hx
    rw [hempty, measureReal_empty, zero_mul, zero_mul, zero_div]
  obtain ⟨C, hC⟩ := exists_measureReal_sum_mem_Icc_and_half_le_sum_le hindep hid hα hF ha han hγ
  refine ⟨2 * C, fun n x h hx hh ↦ ?_⟩
  -- One of the two halves of the indices carries at least half of the sum.
  have hdisj : Disjoint (Finset.Ico 0 (n / 2)) (Finset.Ico (n / 2) n) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hunion : Finset.Ico 0 (n / 2) ∪ Finset.Ico (n / 2) n = Finset.range n := by
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self n 2), Finset.range_eq_Ico]
  have h1 := hC _ _ n _ hdisj hunion (by rw [Nat.card_Ico]; omega) x h hx hh
  have h2 := hC _ _ n _ hdisj.symm (by rw [Finset.union_comm, hunion])
    (by rw [Nat.card_Ico]; omega) x h hx hh
  refine ((measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)).trans
    ((add_le_add h1 h2).trans_eq (by ring))
  obtain ⟨hS, hmax⟩ := hω
  have hsum : ∑ i ∈ Finset.range n, (X i ω : ℝ) =
      ∑ i ∈ Finset.Ico 0 (n / 2), (X i ω : ℝ) + ∑ i ∈ Finset.Ico (n / 2) n, (X i ω : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hx' := hsum ▸ hS.1
  by_cases hs : x / 2 ≤ ∑ i ∈ Finset.Ico 0 (n / 2), (X i ω : ℝ)
  · exact .inl ⟨hS, hs, fun i hi ↦ hmax i ((Finset.mem_Ico.1 hi).2.trans_le (Nat.div_le_self n 2))⟩
  · exact .inr ⟨hS, by linarith, fun i hi ↦ hmax i (Finset.mem_Ico.1 hi).2⟩

end TauCeti.Probability
