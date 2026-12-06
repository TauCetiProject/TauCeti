/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.PoleBoundary
public import TauCeti.Order.Northcott.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Counting the coefficients of powers of the zeta function

The summatory function of the iterated divisor function has a power-log asymptotic. See
Delange, Généralisation du théorème de Ikehara, Theorem III, §5.2.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.HigherPoleTauberian

private noncomputable abbrev positiveIndices (x : ℝ) := Finset.Icc 1 ⌊x⌋₊

private noncomputable abbrev divisorPartialSum (f : ArithmeticFunction ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ positiveIndices x, (f n : ℝ)

private noncomputable abbrev normalizedDivisorSum (j : ℕ) (x : ℝ) : ℝ :=
  divisorPartialSum (ArithmeticFunction.zeta ^ (j + 1)) x / x

private noncomputable abbrev logTerm (j : ℕ) (x : ℝ) : ℝ :=
  Real.log x ^ j / (j.factorial : ℝ)

private noncomputable abbrev logShift (x : ℝ) : ℝ := 1 + Real.log x

private noncomputable abbrev errorTerm (j : ℕ) (x : ℝ) : ℝ :=
  2 * (j : ℝ) * logShift x ^ (j - 1)

private theorem mem_positiveIndices {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ positiveIndices x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x :=
  Finset.mem_Icc.trans (and_congr_right fun _ ↦ Nat.le_floor_iff hx)

private theorem divisorPartialSum_zeta_mul (f : ArithmeticFunction ℕ) {x : ℝ} (hx : 1 ≤ x) :
    divisorPartialSum (ArithmeticFunction.zeta * f) x =
      ∑ a ∈ positiveIndices x, divisorPartialSum f (x / a) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hprod {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      a * b ∈ positiveIndices x ↔ a ∈ positiveIndices x ∧ b ∈ positiveIndices (x / a) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (Nat.zero_lt_of_lt ha)
    rw [mem_positiveIndices hx0, mem_positiveIndices hx0,
      mem_positiveIndices (div_nonneg hx0 ha0.le), Nat.cast_mul, le_div_iff₀ ha0,
      mul_comm (b : ℝ) (a : ℝ)]
    refine ⟨fun h ↦ ⟨⟨ha, ?_⟩, hb, h.2⟩, fun h ↦ ⟨Nat.mul_pos ha hb, h.2.2⟩⟩
    exact (le_mul_of_one_le_right ha0.le (by exact_mod_cast hb)).trans h.2
  calc
    divisorPartialSum (ArithmeticFunction.zeta * f) x =
        ∑ m ∈ positiveIndices x, ∑ p ∈ m.divisorsAntidiagonal, (f p.2 : ℝ) := by
      dsimp only [divisorPartialSum]
      simp only [ArithmeticFunction.mul_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      simp [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)]
    _ = ∑ a ∈ positiveIndices x, divisorPartialSum f (x / a) := by
      dsimp only [divisorPartialSum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun z : Σ _ : ℕ, ℕ × ℕ ↦ (⟨z.2.1, z.2.2⟩ : Σ _ : ℕ, ℕ))
        (fun w ↦ ⟨w.1 * w.2, (w.1, w.2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · rintro ⟨m, a, b⟩ hm
        simp only [Finset.mem_sigma] at hm ⊢
        have ha := Nat.one_le_iff_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hm.2)
        have hb := Nat.one_le_iff_ne_zero.mpr (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hm.2)
        exact (hprod ha hb).mp ((Nat.mem_divisorsAntidiagonal.mp hm.2).1 ▸ hm.1)
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_sigma] at hab ⊢
        have ha := ((mem_positiveIndices hx0).mp hab.1).1
        have hb := (Finset.mem_Icc.mp hab.2).1
        exact ⟨(hprod ha hb).mpr hab, Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, (Nat.mul_pos ha hb).ne'⟩⟩
      · rintro ⟨m, a, b⟩ hm
        have h := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hm).2
        simp only at h ⊢
        rw [h.1]

private theorem normalizedDivisorSum_succ (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    normalizedDivisorSum (j + 1) x =
      ∑ a ∈ positiveIndices x, normalizedDivisorSum j (x / a) / a := by
  change divisorPartialSum (ArithmeticFunction.zeta ^ (j + 1 + 1)) x / x = _
  rw [pow_succ', divisorPartialSum_zeta_mul _ hx, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt (Finset.mem_Icc.mp ha).1)
  dsimp only [normalizedDivisorSum]
  rw [div_div, div_mul_cancel₀ _ ha0]

private theorem abs_sum_logKernel_sub_le (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |(∑ a ∈ positiveIndices x, logTerm j (x / a) / a) - logTerm (j + 1) x| ≤ logTerm j x := by
  let f (t : ℝ) := max 0 (Real.log x - Real.log t) ^ j / (j.factorial : ℝ) / t
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hf0 (t : ℝ) (ht : 1 ≤ t) : 0 ≤ f t := by dsimp [f]; positivity
  have hanti : AntitoneOn f (Ici 1) := by
    intro u hu v _ huv
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    dsimp only [f]
    refine div_le_div₀ (by positivity) ?_ hu0 huv
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max_left _ (sub_le_sub_left (Real.log_le_log hu0 huv) _)) j) (by positivity)
  have hfi {b : ℝ} (hb : 1 ≤ b) : IntervalIntegrable f volume 1 b := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (hanti.mono (show Icc 1 b ⊆ Ici 1 from fun _ ht ↦ ht.1)).integrableOn_isCompact
      isCompact_Icc
  have hmono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
      (∫ t in (1 : ℝ)..u, f t) ≤ ∫ t in (1 : ℝ)..v, f t :=
    intervalIntegral.integral_mono_interval le_rfl hu huv
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hf0 t ht.1.le) (hfi (hu.trans huv))
  have hInt : (∫ t in (1 : ℝ)..x, f t) = logTerm (j + 1) x := by
    let g (t : ℝ) := -(Real.log x - Real.log t) ^ (j + 1) / ((j + 1).factorial : ℝ)
    have hg : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt g (f t) t := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hd := (hasDerivAt_const t (Real.log x)).sub (Real.hasDerivAt_log ht0.ne')
      convert (hd.pow (j + 1)).neg.div_const ((j + 1).factorial : ℝ) using 1
      dsimp only [f]
      rw [max_eq_right (sub_nonneg.mpr (Real.log_le_log ht0 ht.2))]
      simp only [Pi.sub_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, zero_sub]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hfi hx)]
    simp [g, logTerm, pow_succ, neg_div]
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff x).mpr hx
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxm : x ≤ ((m + 1 : ℕ) : ℝ) := (Nat.lt_succ_floor x).le
  have hsum' : (∑ a ∈ positiveIndices x, logTerm j (x / a) / a) =
      ∑ a ∈ Finset.Ico 1 (m + 1), f a := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hh := (mem_positiveIndices hx0.le).mp ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (Nat.zero_lt_of_lt hh.1)
    simp only [logTerm, f, Real.log_div hx0.ne' ha0.ne',
      max_eq_right (sub_nonneg.mpr (Real.log_le_log ha0 hh.2))]
  have hlo : logTerm (j + 1) x ≤ ∑ a ∈ Finset.Ico 1 (m + 1), f a := by
    have ha : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (↑(m + 1) : ℝ)) :=
      hanti.mono fun _ ht ↦ by simpa using ht.1
    rw [← hInt]
    exact (hmono hx hxm).trans (by
      simpa only [Nat.cast_one] using (ha.integral_le_sum_Ico (Nat.le_succ_of_le hm)))
  have hup : (∑ a ∈ Finset.Ico (1 + 1) (m + 1), f a) ≤ logTerm (j + 1) x := by
    have ha : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (m : ℝ)) :=
      hanti.mono fun _ ht ↦ by simpa using ht.1
    have h := ha.sum_le_integral_Ico hm
    rw [Finset.sum_Ico_add' (fun a : ℕ ↦ f a) 1 m 1, Nat.cast_one] at h
    exact h.trans ((hmono hm1 hmx).trans_eq hInt)
  rw [hsum', abs_of_nonneg (sub_nonneg.mpr hlo),
    Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hm)]
  have h1 : f 1 = logTerm j x := by simp [f, logTerm, Real.log_nonneg hx]
  rw [Nat.cast_one, h1]
  linarith only [hup]

private theorem one_le_logShift {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logShift x :=
  le_add_of_nonneg_right (Real.log_nonneg hx)

private theorem errorTerm_mul_logShift (j : ℕ) (x : ℝ) :
    errorTerm j x * logShift x = 2 * (j : ℝ) * logShift x ^ j := by
  cases j <;> simp [errorTerm, pow_succ, mul_assoc]

private theorem abs_normalizedDivisorSum_sub_logTerm_le (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |normalizedDivisorSum j x - logTerm j x| ≤ 1 / x + errorTerm j x := by
  have hH {x : ℝ} (hx : 1 ≤ x) : (∑ a ∈ positiveIndices x, 1 / (a : ℝ)) ≤ logShift x := by
    have h := (le_abs_self _).trans (abs_sum_logKernel_sub_le 0 hx)
    simpa [logTerm, logShift, one_div] using h
  have hbase (x : ℝ) : normalizedDivisorSum 0 x = (⌊x⌋₊ : ℝ) / x := by
    simp only [normalizedDivisorSum, zero_add, pow_one]
    congr 1
    calc
      divisorPartialSum ArithmeticFunction.zeta x = ∑ _a ∈ positiveIndices x, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [ArithmeticFunction.zeta_apply_ne (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp ha).1),
          Nat.cast_one]
      _ = _ := by simp [positiveIndices]
  -- The floor error averages to at most one; all later errors have one fewer log power.
  induction j generalizing x with
  | zero =>
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [hbase, show logTerm 0 x = 1 by simp [logTerm], ← div_self hx0.ne', ← sub_div,
      abs_div, abs_of_pos hx0]
    simpa [errorTerm, div_self hx0.ne'] using
      div_le_div_of_nonneg_right (Nat.abs_floor_sub_le hx0.le) hx0.le
  | succ j ih =>
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hmass : (∑ _a ∈ positiveIndices x, (1 / x : ℝ)) ≤ 1 := by
      simpa [positiveIndices, nsmul_eq_mul, div_eq_mul_inv] using
        (div_le_one hx0).mpr (Nat.floor_le hx0.le)
    have hR0 : 0 ≤ errorTerm j x := by
      dsimp only [errorTerm]
      exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (one_le_logShift hx)) _)
    have hstep : (∑ a ∈ positiveIndices x,
        |normalizedDivisorSum j (x / a) - logTerm j (x / a)| / a) ≤
        1 + 2 * (j : ℝ) * logShift x ^ j := by
      calc
        _ ≤ ∑ a ∈ positiveIndices x, (1 / x + errorTerm j x * (1 / (a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          obtain ⟨ha, hax⟩ := (mem_positiveIndices hx0.le).mp ha
          have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
          have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le ha1
          have hy : 1 ≤ x / (a : ℝ) := (one_le_div₀ ha0).mpr hax
          have hRy : errorTerm j (x / a) ≤ errorTerm j x := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (zero_le_one.trans (one_le_logShift hy)) ?_ _) (by positivity)
            exact add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hy)
              (div_le_self hx0.le ha1)) _
          calc
            _ ≤ (1 / (x / a) + errorTerm j x) / a :=
              div_le_div_of_nonneg_right ((ih hy).trans (add_le_add_right hRy _)) ha0.le
            _ = _ := by rw [add_div, div_div, div_mul_cancel₀ _ ha0.ne', mul_one_div]
        _ = (∑ _a ∈ positiveIndices x, (1 / x : ℝ)) +
            errorTerm j x * (∑ a ∈ positiveIndices x, 1 / (a : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 1 + errorTerm j x * logShift x :=
          add_le_add hmass (mul_le_mul_of_nonneg_left (hH hx) hR0)
        _ = _ := by rw [errorTerm_mul_logShift]
    let m := ∑ a ∈ positiveIndices x, logTerm j (x / a) / a
    have hdiff : |normalizedDivisorSum (j + 1) x - m| ≤ 1 + 2 * (j : ℝ) * logShift x ^ j := by
      dsimp only [m]
      rw [normalizedDivisorSum_succ j hx, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [← sub_div, abs_div, Nat.abs_cast] using hstep
    have hPx : logTerm j x ≤ logShift x ^ j := by
      have hlog := Real.log_nonneg hx
      have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      exact (div_le_self (pow_nonneg hlog _) hj).trans
        (pow_le_pow_left₀ hlog (le_add_of_nonneg_left zero_le_one) _)
    calc
      |normalizedDivisorSum (j + 1) x - logTerm (j + 1) x| ≤
          |normalizedDivisorSum (j + 1) x - m| + |m - logTerm (j + 1) x| := abs_sub_le _ _ _
      _ ≤ (1 + 2 * (j : ℝ) * logShift x ^ j) + logShift x ^ j :=
        add_le_add hdiff ((abs_sum_logKernel_sub_le j hx).trans hPx)
      _ ≤ 1 / x + errorTerm (j + 1) x := by
        have hpow : 1 ≤ logShift x ^ j := one_le_pow₀ (one_le_logShift hx)
        have hinv : 0 ≤ 1 / x := by positivity
        simp only [errorTerm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linarith only [hpow, hinv]

/-- The leading power-log asymptotic for the summatory function of the iterated divisor function. -/
theorem tendsto_summatory_zeta_pow_div (k : ℕ) :
    Tendsto (fun X : ℝ ↦ TauCeti.summatory (fun n : ℕ ↦ n)
      (fun n ↦ ((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℝ)) X /
        (X * Real.log X ^ k)) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  let C : ℝ := 2 * (k : ℝ) * (2 : ℝ) ^ k
  have hTail : Tendsto (fun x : ℝ ↦ 1 / x + C / logShift x) atTop (𝓝 0) := by
    have hLt : Tendsto logShift atTop atTop := tendsto_atTop_mono
      (fun _ ↦ le_add_of_nonneg_left zero_le_one) Real.tendsto_log_atTop
    simpa only [zero_add, id_eq] using
      ((tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop).const_div_atTop 1).add
        (hLt.const_div_atTop C)
  have hLim : Tendsto (fun x ↦ normalizedDivisorSum k x / Real.log x ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hTail
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with x hx hxlog
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hxlog
    have hp : 0 < Real.log x ^ k := pow_pos hlog0 _
    have heq : normalizedDivisorSum k x / Real.log x ^ k - 1 / (k.factorial : ℝ) =
        (normalizedDivisorSum k x - logTerm k x) / Real.log x ^ k := by
      rw [sub_div]
      simp only [logTerm, div_div, mul_comm (k.factorial : ℝ), div_mul_cancel_left₀ hp.ne', one_div]
    have hbound : errorTerm k x / Real.log x ^ k ≤ C / logShift x := by
      rw [div_le_div_iff₀ hp (zero_lt_one.trans_le (one_le_logShift hx)), errorTerm_mul_logShift]
      have hLlog : logShift x ≤ 2 * Real.log x := by
        dsimp only [logShift]
        linarith only [hxlog]
      calc
        _ ≤ 2 * (k : ℝ) * (2 * Real.log x) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_logShift hx)) hLlog _) (by positivity)
        _ = _ := by simp [C, mul_pow, mul_assoc]
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hp]
    calc
      _ ≤ (1 / x + errorTerm k x) / Real.log x ^ k :=
        div_le_div_of_nonneg_right (abs_normalizedDivisorSum_sub_logTerm_le k hx) hp.le
      _ ≤ 1 / x + C / logShift x := by
        rw [add_div]
        exact add_le_add (div_le_self (by positivity) (one_le_pow₀ hxlog)) hbound
  refine hLim.congr' ?_
  apply Eventually.of_forall
  intro x
  dsimp only [normalizedDivisorSum]
  rw [summatory_id_eq_sum_Icc (by simp), div_div]

end TauCeti.HigherPoleTauberian
