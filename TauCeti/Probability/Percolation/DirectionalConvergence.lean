/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Percolation.TimeConstant
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: `L¹` and simultaneous directional convergence

For i.i.d. nonnegative edge weights of law `ν` on `ι → ℤ` (for countable `ι`, in particular
`ℤ^d = Fin d → ℤ`), `TauCeti.Probability.Percolation.TimeConstant` proves almost sure convergence
`T(0, n x) / n → timeConstantAt ν x` in `ℝ≥0∞` one direction at a time. This file upgrades that
limit to `L¹` (both `eLpNorm` and Bochner integral), convergence in probability, and simultaneous
almost sure convergence across all lattice directions at once via Scheffé's lemma and countability
of the sites reachable from `0`.

## Main results

* `TauCeti.FirstPassage.ae_tendsto_passageTime_nsmul_div_toReal`,
  `TauCeti.FirstPassage.tendsto_eLpNorm_one_passageTime_nsmul_div_sub`,
  `TauCeti.FirstPassage.tendstoInMeasure_passageTime_nsmul_div`: single-direction almost sure (in
  `ℝ`), `L¹` (`eLpNorm`), and in-probability convergence.
* `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_nsmul_div_ennreal`,
  `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_nsmul_div`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt_of_single`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt_of_lintegral_lt_top`: simultaneous
  almost sure and `L¹` convergence in all lattice directions.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017, Section 2.1, (2.4), p. 11.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

/-! ### Single-direction `L¹` and in-measure convergence -/

section DirectionalL1

variable {ι : Type*} [DecidableEq ι]

/-- Real-valued almost sure convergence of `T(0, n z) / n` to `(timeConstantAt ν z).toReal` along
a single direction with `meanPassageTime ν z < ∞`. -/
theorem ae_tendsto_passageTime_nsmul_div_toReal [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • z) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν z).toReal) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .of_forall fun _ ↦ tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim z 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · obtain ⟨hfin, hae⟩ := tendsto_passageTime_nsmul_div ν hz
      exact hae.mono fun _ hτ ↦
        ((ENNReal.tendsto_toReal hfin.ne).comp hτ).congr fun _ ↦ by simp [ENNReal.toReal_div]
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        fun h ↦ hprob (h (Classical.arbitrary ι, 0))]
      simp

/-- **Directional `L¹` convergence (`eLpNorm` form).** Under `meanPassageTime ν z < ∞`, the
`L¹`-seminorm `eLpNorm (T(0, n z) / n - (timeConstantAt ν z).toReal) 1` tends to `0`. -/
theorem tendsto_eLpNorm_one_passageTime_nsmul_div_sub [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun τ ↦ (passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal) 1
        (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim z 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
      obtain ⟨hfin, htend⟩ := tendsto_meanPassageTime_nsmul_div ν hz
      have hmean : Tendsto (fun n : ℕ ↦ ∫ τ, (passageTime τ 0 (n • z) : ℝ) / n ∂μ) atTop
          (𝓝 (timeConstantAt ν z).toReal) := by
        refine ((ENNReal.tendsto_toReal hfin.ne).comp htend).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [integral_div, integral_eq_lintegral_of_nonneg_ae
            (.of_forall fun _ ↦ NNReal.coe_nonneg _)
            (measurable_passageTime 0 _).coe_nnreal_real.aestronglyMeasurable,
          meanPassageTime_def, ENNReal.toReal_div, ENNReal.toReal_natCast]
        exact congrArg (·.toReal / (n : ℝ))
          (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal).symm
      refine TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_integral_norm_sub
        (f := fun (n : ℕ) τ ↦ (passageTime τ 0 (n • z) : ℝ) / n)
        (g := fun _ ↦ (timeConstantAt ν z).toReal) (μ := μ)
        (.of_forall fun n ↦ ((integrable_passageTime_nsmul ν hz n).div_const (n : ℝ)).sub
          (integrable_const _)) ?_
      exact tendsto_integral_norm_sub_of_tendsto_integral
          (f := fun (n : ℕ) τ ↦ (passageTime τ 0 (n • z) : ℝ) / n)
          (g := fun _ ↦ (timeConstantAt ν z).toReal) (μ := μ)
          (fun n ↦ (integrable_passageTime_nsmul ν hz n).div_const (n : ℝ)) (integrable_const _)
          (fun n ↦ .of_forall fun _ ↦ div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg n))
          (ae_tendsto_passageTime_nsmul_div_toReal ν hz) (by simpa [integral_const] using hmean)
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        fun h ↦ hprob (h (Classical.arbitrary ι, 0))]
      simp

/-- **Convergence in probability along a direction.** Under `meanPassageTime ν z < ∞`,
`T(0, n z) / n` converges in measure to `(timeConstantAt ν z).toReal`. -/
theorem tendstoInMeasure_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    TendstoInMeasure (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
      (fun (n : ℕ) τ ↦ (passageTime τ 0 (n • z) : ℝ) / n) atTop
      (fun _ ↦ (timeConstantAt ν z).toReal) :=
  tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (tendsto_eLpNorm_one_passageTime_nsmul_div_sub ν hz)

end DirectionalL1

/-! ### Simultaneous convergence in all lattice directions -/

section Simultaneous

variable {ι : Type*} [DecidableEq ι]

/-- Simultaneous almost sure convergence in `ℝ≥0∞` for every lattice direction `x : ι → ℤ` at once,
on a lattice with countably many axes. Unreachable sites have identically zero passage times and
time constant, while the reachable sites form a countable set. -/
theorem ae_forall_tendsto_passageTime_nsmul_div_ennreal [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ x : ι → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstantAt ν x)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .of_forall fun _ x ↦ tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim x 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · have hreach := (ae_ball_iff (Set.countable_range (pathEnd (0 : ι → ℤ)))).2 fun x _ ↦
        (tendsto_passageTime_nsmul_div ν (hmean x)).right
      filter_upwards [hreach] with τ hτ x
      by_cases hx : ∃ p, pathEnd 0 p = x
      · exact hτ x hx
      · rw [timeConstantAt_eq_zero_of_not_exists_pathEnd ν hx]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rcases n.eq_zero_or_pos with rfl | hn
        · simp
        · rw [passageTime_eq_zero_of_not_exists_pathEnd τ
            (mt (exists_pathEnd_zero_nsmul_iff hn.ne').1 hx)]; simp
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        fun h ↦ hprob (h (Classical.arbitrary ι, 0))]
      simp

/-- Simultaneous almost sure convergence in `ℝ` for every lattice direction `x : ι → ℤ` at once, on
a lattice with countably many axes. -/
theorem ae_forall_tendsto_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ x : ι → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal) :=
  (ae_forall_tendsto_passageTime_nsmul_div_ennreal ν hmean).mono fun _ hτ x ↦
    ((ENNReal.tendsto_toReal ((timeConstantAt_le_meanPassageTime ν x).trans_lt (hmean x)).ne).comp
      (hτ x)).congr fun _ ↦ by simp [ENNReal.toReal_div]

/-- Simultaneous almost sure convergence and `L¹` convergence in every lattice direction on a
countable-dimensional lattice, from finite mean passage time along a single axis `i₀`. -/
theorem tendsto_passageTime_div_timeConstantAt_of_single [Countable ι] (ν : Measure ℝ≥0) {i₀ : ι}
    (hi₀ : meanPassageTime ν (Pi.single i₀ 1) < ∞) :
    (∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ x : ι → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal)) ∧
    ∀ x : ι → ℤ, Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (n • x) : ℝ) / n -
        (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν))
      atTop (𝓝 0) := by
  refine ⟨ae_forall_tendsto_passageTime_nsmul_div ν (meanPassageTime_lt_top ν hi₀), fun x ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl
      (tendsto_eLpNorm_one_passageTime_nsmul_div_sub ν (meanPassageTime_lt_top ν hi₀ x))

/-- **The limit in each lattice direction on `ℤ^d`.** If the passage time to a neighbour has finite
mean, then almost surely, for every lattice point `x : Fin d → ℤ` at once, `T(0, n x) / n`
converges to `(timeConstantAt ν x).toReal`, and for every `x` it converges to it in `L¹`. -/
theorem tendsto_passageTime_div_timeConstantAt {d : ℕ} [NeZero d] (ν : Measure ℝ≥0)
    (hν : meanPassageTime ν (Pi.single (0 : Fin d) 1) < ∞) :
    (∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ x : Fin d → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal)) ∧
    ∀ x : Fin d → ℤ, Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (n • x) : ℝ) / n -
        (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν))
      atTop (𝓝 0) :=
  tendsto_passageTime_div_timeConstantAt_of_single ν hν

/-- Simultaneous almost sure and `L¹` convergence in every lattice direction on a
countable-dimensional lattice when the edge weights have finite first moment. -/
theorem tendsto_passageTime_div_timeConstantAt_of_lintegral_lt_top [Countable ι]
    (ν : Measure ℝ≥0) (hν : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞) :
    (∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ x : ι → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal)) ∧
    ∀ x : ι → ℤ, Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (n • x) : ℝ) / n -
        (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν))
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · refine ⟨.of_forall fun _ x ↦ tendsto_const_nhds.congr fun _ ↦ ?_,
      fun x ↦ tendsto_const_nhds.congr fun _ ↦ ?_⟩ <;> (rw [Subsingleton.elim x 0]; simp)
  · by_cases hprob : IsProbabilityMeasure ν
    · exact tendsto_passageTime_div_timeConstantAt_of_single ν
        ((meanPassageTime_single_le ν i₀).trans_lt hν)
    · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        fun h ↦ hprob (h (i₀, 0))]
      simp

end Simultaneous

/-! ### Concrete checks and sharpness -/

section Examples

-- Zero direction: the `L¹` error vanishes identically for every law `ν` and every `n`.
example {d : ℕ} (ν : Measure ℝ≥0) (n : ℕ) : ∫ τ, |(passageTime τ 0 (n • (0 : Fin d → ℤ)) : ℝ) / n -
    (timeConstantAt ν (0 : Fin d → ℤ)).toReal|
    ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = 0 := by simp

-- Constant weights `c ≥ 0`: along the first axis, the `L¹` error vanishes for every `n > 0`.
example {d : ℕ} [NeZero d] (c : ℝ≥0) {n : ℕ} (hn : 0 < n) : ∫ τ,
    |(passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ) / n -
      (timeConstant (d := d) (Measure.dirac c)).toReal|
    ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ Measure.dirac c) = 0 := by
  rw [Measure.infinitePi_dirac (fun _ ↦ c), integral_dirac,
    passageTime_const_zero_nsmul_single, timeConstant_dirac]
  simp [Nat.cast_ne_zero.2 hn.ne']

-- An infinite time constant becomes zero under `toReal`. If the edge weights are at least
-- one, normalized passage times along the axis remain at least one in every dimension.
example {d : ℕ} [NeZero d] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 1 ≤ t)
    (htop : timeConstantAt ν (Pi.single (0 : Fin d) 1) = ∞) :
    (¬ ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν (Pi.single (0 : Fin d) 1)).toReal)) ∧
    (¬ Tendsto (fun n : ℕ ↦ eLpNorm (fun τ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ) /
        n - (timeConstantAt ν (Pi.single (0 : Fin d) 1)).toReal) 1
        (Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) atTop (𝓝 0)) := by
  set μ := Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν
  have htc0 : (timeConstantAt ν (Pi.single (0 : Fin d) 1)).toReal = 0 := by
    rw [htop, ENNReal.toReal_top]
  have hge1 : ∀ᵐ τ ∂μ, ∀ n : ℕ, 0 < n →
      (1 : ℝ) ≤ (passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ) / n := by
    filter_upwards [ae_all_iff.2 fun e : Fin d × (Fin d → ℤ) ↦
      (measurePreserving_eval_infinitePi (fun _ : Fin d × (Fin d → ℤ) ↦ ν)
        e).quasiMeasurePreserving.ae hν] with τ hτ n hn
    have hlen (x : Fin d → ℤ) (p : List (Fin d × Bool)) : (p.length : ℝ≥0) ≤ pathWeight τ x p := by
      induction p generalizing x with
      | nil => simp
      | cons s p ih =>
        rw [List.length_cons, Nat.cast_succ, add_comm, pathWeight_cons]
        exact add_le_add (hτ _) (ih _)
    rw [le_div_iff₀ (Nat.cast_pos.2 hn), one_mul]
    exact_mod_cast le_passageTime τ (exists_pathEnd_eq 0 _) fun p hp ↦
      (Nat.cast_le.2 (by simpa [hp] using natAbs_pathEnd_sub_le 0 p 0)).trans (hlen 0 p)
  refine ⟨fun hae ↦ ?_, fun hlp ↦ ?_⟩
  · obtain ⟨τ, hτ1, hτ2⟩ := (hge1.and hae).exists
    rw [htc0] at hτ2; linarith [ge_of_tendsto hτ2 ((eventually_gt_atTop 0).mono hτ1)]
  · rw [htc0] at hlp
    refine one_ne_zero (le_antisymm (ge_of_tendsto hlp ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
      zero_le)
    rw [eLpNorm_one_eq_lintegral_eNorm (((measurable_passageTime 0 _).coe_nnreal_real.div_const
      _).sub_const 0).aestronglyMeasurable]
    exact (by simp : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂μ).trans_le (lintegral_mono_ae (hge1.mono
      fun τ hτ ↦ by
        rw [sub_zero, Real.eNorm_eq_ofReal (by linarith [hτ n hn]), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hτ n hn)))

end Examples

end TauCeti.FirstPassage
