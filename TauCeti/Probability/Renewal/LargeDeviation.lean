/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.MeasureTheory.Group.Convolution.Subadditive
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.UniformBound
import TauCeti.Probability.Renewal.StableLimit

/-!
# The local large deviation bound for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with
index `-α`, `0 < α < 1`, and let `a` be a quantile norming, that is `n G(a n) → 1`. The `n`-th
convolution power `F^{∗n}` is the law of the `n`-th arrival time `S n` of the renewal process with
gaps of law `F`, and `S n` is of the order of `a n`. The local large deviation bound says that for
every `h ≥ 0` there is `C` with

  `F^{∗n}([x, x + h]) ≤ C n G(x) / a n`      for every `n` and every `x > 0`.

For `x` of the order of `a n` the right side is of the order `1 / a n`, the uniform bound of the
local limit theorem; far beyond `a n` it is `n G(x)`, the probability that one of the `n` gaps
exceeds `x`, times the uniform bound. This is the estimate that controls the contribution of the
small indices `n` to the renewal measure `∑ n, F^{∗n}` near `x`, which is what strong renewal
theorems with infinite mean need. The bound fails at `x = 0`, where `F^{∗0} = δ₀` charges `[0, h]`.

## Main results

* `MeasureTheory.Measure.exists_eventually_mul_measureReal_convolutionPower_Icc_le`: for `c > 0`
  and large `x`, the bound `x F^{∗n}([z, z + h]) ≤ C` for every `z` and every `n ≥ c / G(x)`.
* `MeasureTheory.Measure.exists_measureReal_convolutionPower_Icc_le`: the local large deviation
  bound.
* `MeasureTheory.Measure.exists_mul_measureReal_convolutionPower_Icc_le`: the uniform window
  bound `a k F^{∗k}([z, z + h]) ≤ C (1 + h)` for all `k`, `z` and `h`, from the local limit theorem.
* `MeasureTheory.Measure.exists_mul_convolutionPower_real_Icc_le_of_inv_tailFn_le`: for large
  `y` and `k ≥ 1 / G(y)`, the uniform window bound `y F^{∗k}([z, z + h]) ≤ C`.

## Proof

Write `y = x / 2`, `F_≤` for the restriction of `F` to `[0, y]` and `F_>` for the restriction to
`(y, ∞)`. By the uniform bound of the local limit theorem
(`ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le`), applied to the sums of
the coordinates of an infinite product of copies of `F`, which converge in distribution after
division by `a n` to a positive stable law
(`TauCeti.Probability.tendstoInDistribution_sum_eval_infinitePi_div`), every window of length `h`
has `F^{∗k}`-mass at most `C₁ / a k`.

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

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Theorem 1.1, (1.6), and §3, Steps 1–3, at `γ = 1`.
-/

public section

noncomputable section

open Filter Set Topology ProbabilityTheory TauCeti TauCeti.Probability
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
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hiid := (F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    measurable_coe_nnreal_real
  obtain ⟨C, hC⟩ := hiid.iIndepFun.exists_abs_mul_measureReal_Icc_le (b := fun _ ↦ 0)
    (hiid.identDistrib · 0)
    (not_isDegenerate_positiveStableMeasure hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2)))
    (by simpa using tendstoInDistribution_sum_eval_infinitePi_div F hα hF han)
  refine ⟨C, fun k z h ↦ ?_⟩
  have hlaw := infinitePi_real_setOf_sum_coe_mem F (Finset.range k)
    (measurableSet_Icc (a := (z : ℝ)) (b := z + h))
  have hset : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (z : ℝ) (z + h) = Icc z (z + h) := by
    ext p
    simp [← NNReal.coe_le_coe]
  rw [Finset.card_range, hset] at hlaw
  rw [← hlaw]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
    (hC k z h h.coe_nonneg)

/-- For large `y`, once `N` reaches the reciprocal gap tail at `y`, the concentration of the sum of
`N` gaps in any fixed-length window is at most a constant times `1 / y`. -/
theorem exists_mul_convolutionPower_real_Icc_le_of_inv_tailFn_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop, ∀ N : ℕ, (tailFn F y)⁻¹ ≤ N →
      ∀ z, y * (F.convolutionPower N).real (Icc z (z + h)) ≤ C := by
  obtain ⟨a, _, ha⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_lt_zero.mpr hα.1)
  have han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1) :=
    ha.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := F.exists_mul_measureReal_convolutionPower_Icc_le hα hF han
  -- If a N < y / 2, then N G(a N) ≥ G(y / 2) / G(y), eventually separated from 1.
  obtain ⟨b, hb, hb'⟩ := exists_between
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg one_half_pos one_half_lt_one (neg_lt_zero.mpr hα.1))
  obtain ⟨k, hk⟩ := eventually_atTop.1 (han.eventually_lt_const hb)
  have ht := (tendsto_tailFn_atTop F).const_mul (k : ℝ)
  refine ⟨max 1 (2 * (C * (1 + h))), lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [ht.eventually_lt_const (by simp : (k : ℝ) * 0 < 1),
    (hF.tendsto_div _ one_half_pos).eventually_const_lt hb'] with y hy hratio
  intro N hN z
  have hp := hF.pos_of_antitone (antitone_tailFn F) y
  have hNy : 1 ≤ (N : ℝ) * tailFn F y := (div_le_iff₀ hp).mp (by simpa using hN)
  have hkN : k ≤ N := by
    by_contra! hlt
    exact hy.not_ge (hNy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hp.le))
  have hcomp : y * (1 / 2) ≤ a N := by
    by_contra! hlt
    have hu := (lt_div_iff₀ hp).mp hratio
    have hv := hu.le.trans (antitone_tailFn F hlt.le)
    exact (hk N hkN).not_ge <| calc
      b ≤ b * (N * tailFn F y) := le_mul_of_one_le_right (zero_le_one.trans hb.le) hNy
      _ = N * (b * tailFn F y) := mul_left_comm _ _ _
      _ ≤ N * tailFn F (a N) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N)
  apply le_max_of_le_right
  have hmul := mul_le_mul_of_nonneg_right hcomp
    (measureReal_nonneg (μ := F.convolutionPower N) (s := Icc z (z + h)))
  linarith [hC N z h]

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
norming, `a n > 0` with `n G(a n) → 1`. Then for every `h ≥ 0` there is `C` with
`F^{∗n}([x, x + h]) ≤ C n G(x) / a n` for every `n` and every `x > 0`. -/
theorem exists_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (h : ℝ≥0) :
    ∃ C, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      (F.convolutionPower n).real (Icc x (x + h)) ≤ C * n * tailFn F x / a n := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ (k : ℕ) (z : ℝ≥0),
      a k * (F.convolutionPower k).real (Icc z (z + h)) ≤ C₁ :=
    let ⟨C, hC⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han
    ⟨C * (1 + h), fun k z ↦ hC k z h⟩
  have hC₁0 : 0 ≤ C₁ := (mul_nonneg (ha 0).le measureReal_nonneg).trans (hC₁ 0 0)
  obtain ⟨K₁, hK₁, hmark⟩ := exists_measureReal_convolutionPower_restrict_Iic_Ici_le F hα.2 hF
  obtain ⟨K₂, hK₂, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF (c := 1 / 2) one_half_pos
  obtain ⟨c, hc, hca⟩ := exists_pos_mul_le_of_le_two_mul_add_one
    (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn F) (neg_lt_zero.2 hα.1)
      one_ne_zero han) ha
  refine ⟨(2 * K₁ + 1) * C₁ * K₂ / c, fun n x hx ↦ ?_⟩
  rcases n with _ | k
  · simp [not_le.2 hx]
  have hw0 (j : ℕ) : 0 ≤ C₁ / a j := div_nonneg hC₁0 (ha j).le
  have hdec := measureReal_convolutionPower_succ_Icc_le F (w := fun j ↦ C₁ / a j)
    (fun j z ↦ (le_div_iff₀' (ha j)).2 (hC₁ j z)) (hmark (x / 2) (half_pos hx)) k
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
    _ = (2 * K₁ + 1) * C₁ * K₂ / c * n * tailFn F x / a n := by
        field_simp
        ring

/-- **The uniform window bound at indices of order at least `1 / G(x)`.** Let `F` be a probability
measure on `ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`.
Then for every `h ≥ 0` and `c > 0` there is `C ≥ 0` such that, for all large `x`,
`x F^{∗n}([z, z + h]) ≤ C` for every `n` with `n G(x) ≥ c` and every `z`. -/
theorem exists_eventually_mul_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (h : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, c ≤ n * tailFn F x → ∀ z : ℝ≥0,
      x * (F.convolutionPower n).real (Icc z (z + h)) ≤ C := by
  obtain ⟨a, ha, han⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_lt_zero.2 hα.1)
  replace han := han.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ : ∃ C, ∀ (k : ℕ) (z : ℝ≥0),
      a k * (F.convolutionPower k).real (Icc z (z + h)) ≤ C :=
    let ⟨C, hC⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han
    ⟨C * (1 + h), fun k z ↦ hC k z h⟩
  have hC0 : 0 ≤ C := (mul_nonneg (ha _).le measureReal_nonneg).trans (hC 0 0)
  -- The norming constants of these indices are at least `b x`.
  set b : ℝ := (8 / c) ^ (-α)⁻¹
  have hb : 0 < b := by positivity
  have hbα : b ^ (-α) = 8 / c := Real.rpow_inv_rpow (by positivity) (neg_ne_zero.2 hα.1.ne')
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (han.eventually_lt_const one_lt_two)
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  refine ⟨C / b, by positivity, ?_⟩
  filter_upwards [(hF.tendsto_div b hb).eventually_const_lt
      (show 4 / c < b ^ (-α) by rw [hbα]; gcongr; norm_num),
    (tendsto_tailFn_atTop F).eventually_lt_const (show 0 < c / (n₀ + 1) by positivity)]
    with x hx1 hx2 n hn z
  have hn₀n : n₀ ≤ n := by
    by_contra! hlt
    have : (n : ℝ) ≤ n₀ + 1 := by
      have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hlt.le
      linarith
    rw [lt_div_iff₀ (by positivity)] at hx2
    nlinarith [hpos x]
  have hbx : b * x ≤ a n := by
    by_contra! hlt
    have h1 : 4 / c * tailFn F x < tailFn F (a n) :=
      ((lt_div_iff₀ (hpos x)).1 hx1).trans_le (antitone_tailFn F (by rw [mul_comm]; exact hlt.le))
    have h2 : (n : ℝ) * tailFn F (a n) < 2 := hn₀ n hn₀n
    have h3 : 4 ≤ n * (4 / c * tailFn F x) := by
      calc (4 : ℝ) = 4 / c * c := by field_simp
        _ ≤ 4 / c * (n * tailFn F x) := by gcongr
        _ = n * (4 / c * tailFn F x) := by ring
    have h4 := mul_le_mul_of_nonneg_left h1.le n.cast_nonneg
    linarith
  rw [le_div_iff₀ hb]
  calc x * (F.convolutionPower n).real (Icc z (z + h)) * b
      = b * x * (F.convolutionPower n).real (Icc z (z + h)) := by ring
    _ ≤ a n * (F.convolutionPower n).real (Icc z (z + h)) := by gcongr
    _ ≤ C := hC n z

end MeasureTheory.Measure
