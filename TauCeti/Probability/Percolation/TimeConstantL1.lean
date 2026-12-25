/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Percolation.TimeConstant
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: `L¹` and simultaneous directional convergence

For i.i.d. nonnegative edge weights of law `ν` on `ι → ℤ` (for countable `ι`, in particular
`ℤ^d = Fin d → ℤ`), `TauCeti.Probability.Percolation.TimeConstant` proves almost sure convergence
`T(0, n x) / n → timeConstantAt ν x` in `ℝ≥0∞` one direction at a time. This file upgrades that
limit to `L¹` (both Bochner integral and `eLpNorm`), convergence in probability, and simultaneous
almost sure convergence across all lattice directions at once via Scheffé's lemma and countability
of the sites reachable from `0`.

We also prove shifted-origin convergence (`T(y, n x) / n` and `T(y, y + n x) / n`), simultaneous
almost sure and `L¹` convergence along all rational directions `T(0, ⌊n a / m⌋) / n → μ(a) / m`
via the first Borel–Cantelli lemma and Scheffé's lemma, and the exact one-dimensional formula
`T(0, n e₀) = ∑ k < n, τ(0, k e₀)`.

## Main results

* `TauCeti.FirstPassage.integral_passageTime_eq_toReal_meanPassageTime`,
  `TauCeti.FirstPassage.tendsto_integral_passageTime_nsmul_div`: Bochner expectations.
* `TauCeti.FirstPassage.ae_tendsto_passageTime_nsmul_div_toReal`,
  `TauCeti.FirstPassage.tendsto_integral_abs_passageTime_nsmul_div_sub`,
  `TauCeti.FirstPassage.tendsto_eLpNorm_one_passageTime_nsmul_div_sub`,
  `TauCeti.FirstPassage.tendstoInMeasure_passageTime_nsmul_div`: single-direction convergence.
* `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_nsmul_div_ennreal`,
  `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_nsmul_div`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt_of_single`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt`,
  `TauCeti.FirstPassage.tendsto_passageTime_div_timeConstantAt_of_lintegral_lt_top`: simultaneous
  almost sure and `L¹` convergence in all lattice directions.
* `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_from_nsmul_div`,
  `TauCeti.FirstPassage.tendsto_integral_abs_passageTime_from_nsmul_div_sub`,
  `TauCeti.FirstPassage.ae_tendsto_passageTime_add_nsmul_div`,
  `TauCeti.FirstPassage.tendsto_integral_abs_passageTime_add_nsmul_div_sub`,
  `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_add_nsmul_div`: shifted-origin variants.
* `TauCeti.FirstPassage.ae_forall_tendsto_passageTime_floor_div`,
  `TauCeti.FirstPassage.tendsto_integral_abs_passageTime_floor_div_sub`: rational directions.
* `TauCeti.FirstPassage.passageTime_finOne_zero_nsmul_single`,
  `TauCeti.FirstPassage.meanPassageTime_finOne_zero_nsmul_single`: one-dimensional formulas.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017, Section 2.1, (2.4), p. 11.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

/-! ### Single-direction expectations, `L¹`, and in-measure convergence -/

section DirectionalL1

variable {ι : Type*}

private theorem infinitePi_weights_eq_zero [Nonempty ι] {ν : Measure ℝ≥0}
    (h : ¬ IsProbabilityMeasure ν) : Measure.infinitePi (fun _ : ι × (ι → ℤ) ↦ ν) = 0 :=
  TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun hprob ↦
    h (hprob (Classical.arbitrary ι, 0))

private def translateWeightsEquiv (z : ι → ℤ) :
    (ι × (ι → ℤ) → ℝ≥0) ≃ᵐ (ι × (ι → ℤ) → ℝ≥0) where
  toFun := translateWeights z; invFun := translateWeights (-z)
  left_inv τ := by simp
  right_inv τ := by simp
  measurable_toFun := Measurable.of_eval fun e ↦ by
    simpa only [Equiv.coe_fn_mk, translateWeights_apply] using
      measurable_pi_apply (X := fun _ : ι × (ι → ℤ) ↦ ℝ≥0) (e.fst, e.snd + z)
  measurable_invFun := Measurable.of_eval fun e ↦ by
    simpa only [Equiv.coe_fn_symm_mk, translateWeights_apply] using
      measurable_pi_apply (X := fun _ : ι × (ι → ℤ) ↦ ℝ≥0) (e.fst, e.snd + -z)

private theorem integral_comp_translateWeights (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (z : ι → ℤ) (g : (ι × (ι → ℤ) → ℝ≥0) → ℝ) :
    ∫ τ, g (translateWeights z τ) ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) =
      ∫ τ, g τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) :=
  MeasurePreserving.integral_comp' (f := translateWeightsEquiv z)
    (measurePreserving_translateWeights ν z) g

variable [DecidableEq ι]

private theorem integrable_passageTime_of_mean_lt_top [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    Integrable (fun τ ↦ (passageTime τ 0 z : ℝ)) (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) :=
  ⟨(measurable_passageTime 0 z).coe_nnreal_real.aestronglyMeasurable,
    hasFiniteIntegral_iff_ofNNReal.2 (by simpa only [meanPassageTime_def] using hz)⟩

/-- On a lattice with countably many directions, the Bochner expectation of `T(0, z)` equals the
real value of `meanPassageTime ν z`. -/
theorem integral_passageTime_eq_toReal_meanPassageTime [Countable ι] (ν : Measure ℝ≥0) (z : ι → ℤ) :
    ∫ τ, (passageTime τ 0 z : ℝ) ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) =
      (meanPassageTime ν z).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ NNReal.coe_nonneg _)
    (measurable_passageTime 0 z).coe_nnreal_real.aestronglyMeasurable, meanPassageTime_def]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal)

/-- On a lattice with countably many directions, if `meanPassageTime ν z < ∞` then the normalized
Bochner expectations `∫ T(0, n z) / n` converge to `(timeConstantAt ν z).toReal`. -/
theorem tendsto_integral_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    Tendsto (fun n : ℕ ↦ ∫ τ, (passageTime τ 0 (n • z) : ℝ) / n
        ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 (timeConstantAt ν z).toReal) := by
  obtain ⟨hfin, htend⟩ := tendsto_meanPassageTime_nsmul_div ν hz
  refine ((ENNReal.tendsto_toReal hfin.ne).comp htend).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [integral_div, integral_passageTime_eq_toReal_meanPassageTime, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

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
    · rw [infinitePi_weights_eq_zero hprob]; simp

/-- **Directional `L¹` convergence (Bochner integral form).** On a lattice with countably many
directions, if `meanPassageTime ν z < ∞` then `T(0, n z) / n` converges to
`(timeConstantAt ν z).toReal` in `L¹`. -/
theorem tendsto_integral_abs_passageTime_nsmul_div_sub [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal|
        ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim z 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · simpa only [Real.norm_eq_abs] using tendsto_integral_norm_sub_of_tendsto_integral
        (f := fun (n : ℕ) τ ↦ (passageTime τ 0 (n • z) : ℝ) / n)
        (g := fun _ ↦ (timeConstantAt ν z).toReal)
        (μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        (fun n ↦ (integrable_passageTime_nsmul ν hz n).div_const (n : ℝ)) (integrable_const _)
        (fun n ↦ .of_forall fun _ ↦ div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg n))
        (ae_tendsto_passageTime_nsmul_div_toReal ν hz)
        (by simpa [integral_const] using tendsto_integral_passageTime_nsmul_div ν hz)
    · rw [infinitePi_weights_eq_zero hprob]; simp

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
    · have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          (∫ τ, |(passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal|
            ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν))) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_integral_abs_passageTime_nsmul_div_sub ν hz)
      refine hof.congr fun n ↦ ?_
      have hint : Integrable
          (fun τ ↦ (passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal) _ :=
        ((integrable_passageTime_nsmul ν hz n).div_const (n : ℝ)).sub (integrable_const _)
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
      simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hint
    · rw [infinitePi_weights_eq_zero hprob]; simp

/-- **Convergence in probability along a direction.** Under `meanPassageTime ν z < ∞`,
`T(0, n z) / n` converges in measure to `(timeConstantAt ν z).toReal`. -/
theorem tendstoInMeasure_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    TendstoInMeasure (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
      (fun (n : ℕ) τ ↦ (passageTime τ 0 (n • z) : ℝ) / n) atTop
      (fun _ ↦ (timeConstantAt ν z).toReal) :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ ((measurable_passageTime 0
    (n • z)).coe_nnreal_real.div_const (n : ℝ)).aestronglyMeasurable)
    (ae_tendsto_passageTime_nsmul_div_toReal ν hz)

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
    · rw [infinitePi_weights_eq_zero hprob]; simp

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
        (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 0) :=
  ⟨ae_forall_tendsto_passageTime_nsmul_div ν (meanPassageTime_lt_top ν hi₀),
    fun x ↦ tendsto_integral_abs_passageTime_nsmul_div_sub ν (meanPassageTime_lt_top ν hi₀ x)⟩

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

/-- Simultaneous almost sure and `L¹` convergence in every lattice direction on `ℤ^d` when the edge
weights have finite first moment. -/
theorem tendsto_passageTime_div_timeConstantAt_of_lintegral_lt_top {d : ℕ} [NeZero d]
    (ν : Measure ℝ≥0) (hν : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞) :
    (∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ x : Fin d → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal)) ∧
    ∀ x : Fin d → ℤ, Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (n • x) : ℝ) / n -
        (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν))
      atTop (𝓝 0) := by
  by_cases hprob : IsProbabilityMeasure ν
  · exact tendsto_passageTime_div_timeConstantAt ν ((meanPassageTime_single_le ν 0).trans_lt hν)
  · rw [infinitePi_weights_eq_zero hprob]; simp

end Simultaneous

/-! ### Shifted starting points -/

section Shifted

variable {ι : Type*} [DecidableEq ι]

private theorem abs_passageTime_sub_le_of_exists_pathEnd (τ : ι × (ι → ℤ) → ℝ≥0) {x y : ι → ℤ}
    (hxy : ∃ p, pathEnd x p = y) (z : ι → ℤ) :
    |(passageTime τ y z : ℝ) - (passageTime τ x z : ℝ)| ≤ (passageTime τ x y : ℝ) := by
  obtain ⟨p, rfl⟩ := hxy
  have h1 : (passageTime τ x z : ℝ) ≤
      passageTime τ x (pathEnd x p) + passageTime τ (pathEnd x p) z := by
    exact_mod_cast passageTime_le_add_of_exists_pathEnd τ ⟨p, rfl⟩ z
  have h2 : (passageTime τ (pathEnd x p) z : ℝ) ≤
      passageTime τ (pathEnd x p) x + passageTime τ x z := by
    exact_mod_cast passageTime_le_add_of_exists_pathEnd τ ⟨_, pathEnd_reverse x p⟩ z
  rw [passageTime_comm τ (pathEnd x p) x] at h2; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Changing the starting point to any reachable site `y` does not change the almost sure limit of
`T(y, n x) / n`, simultaneously for all reachable `y` and all `x`. -/
theorem ae_forall_tendsto_passageTime_from_nsmul_div [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∀ y : ι → ℤ, (∃ p, pathEnd 0 p = y) → ∀ x : ι → ℤ,
        Tendsto (fun n : ℕ ↦ (passageTime τ y (n • x) : ℝ) / n) atTop
          (𝓝 (timeConstantAt ν x).toReal) := by
  filter_upwards [ae_forall_tendsto_passageTime_nsmul_div ν hmean] with τ hτ y hy x
  have hdiff : Tendsto (fun n : ℕ ↦ (passageTime τ y (n • x) : ℝ) / n -
      (passageTime τ 0 (n • x) : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (passageTime τ 0 y : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (abs_passageTime_sub_le_of_exists_pathEnd τ hy _) (Nat.cast_nonneg n)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hτ x)

/-- Changing the starting point to a reachable site `y` preserves `L¹` convergence of
`T(y, n x) / n` to `(timeConstantAt ν x).toReal`. -/
theorem tendsto_integral_abs_passageTime_from_nsmul_div_sub [Countable ι] (ν : Measure ℝ≥0)
    {y x : ι → ℤ} (hy : ∃ p, pathEnd 0 p = y) (hmy : meanPassageTime ν y < ∞)
    (hmx : meanPassageTime ν x < ∞) :
    Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ y (n • x) : ℝ) / n - (timeConstantAt ν x).toReal|
        ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        (by simpa only [zero_add] using
          ((tendsto_const_nhds (x := (meanPassageTime ν y).toReal)).div_atTop
            tendsto_natCast_atTop_atTop).add (tendsto_integral_abs_passageTime_nsmul_div_sub ν hmx))
      have h1 := (integrable_passageTime_of_mean_lt_top ν hmy).div_const (n : ℝ)
      have h2 : Integrable (fun τ ↦
          |(passageTime τ 0 (n • x) : ℝ) / n - (timeConstantAt ν x).toReal|) _ :=
        (((integrable_passageTime_nsmul ν hmx n).div_const _).sub (integrable_const _)).abs
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (h1.add h2)
        (.of_forall fun τ ↦ ?_)).trans_eq (by
          simp only [Pi.add_apply]
          rw [integral_add h1 h2, integral_div, integral_passageTime_eq_toReal_meanPassageTime])
      have habs : |(passageTime τ y (n • x) : ℝ) / n - (passageTime τ 0 (n • x) : ℝ) / n| ≤
          (passageTime τ 0 y : ℝ) / n := by
        rw [← sub_div, abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right
          (abs_passageTime_sub_le_of_exists_pathEnd τ hy _) (Nat.cast_nonneg n)
      simpa only [Pi.add_apply] using (abs_sub_le ((passageTime τ y (n • x) : ℝ) / n)
        ((passageTime τ 0 (n • x) : ℝ) / n) (timeConstantAt ν x).toReal).trans
          (add_le_add habs le_rfl)
    · rw [infinitePi_weights_eq_zero hprob]; simp

/-- Almost sure convergence along a ray starting at any site `y : ι → ℤ`:
`T(y, y + n x) / n → (timeConstantAt ν x).toReal`. -/
theorem ae_tendsto_passageTime_add_nsmul_div [Countable ι] (ν : Measure ℝ≥0) (y : ι → ℤ)
    {x : ι → ℤ} (hx : meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ y (y + n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .of_forall fun _ ↦ tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim x 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · exact ((measurePreserving_translateWeights ν y).quasiMeasurePreserving.ae
        (ae_tendsto_passageTime_nsmul_div_toReal ν hx)).mono fun _ hτ ↦
          hτ.congr fun _ ↦ by rw [passageTime_translate, zero_add, add_comm (_ • x) y]
    · rw [infinitePi_weights_eq_zero hprob]; simp

/-- `L¹` convergence along a ray starting at any site `y : ι → ℤ`:
`∫ |T(y, y + n x) / n - (timeConstantAt ν x).toReal| → 0`. -/
theorem tendsto_integral_abs_passageTime_add_nsmul_div_sub [Countable ι] (ν : Measure ℝ≥0)
    (y : ι → ℤ) {x : ι → ℤ} (hx : meanPassageTime ν x < ∞) :
    Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ y (y + n • x) : ℝ) / n -
          (timeConstantAt ν x).toReal| ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν))
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim x 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · refine (tendsto_integral_abs_passageTime_nsmul_div_sub ν hx).congr fun n ↦ ?_
      rw [← integral_comp_translateWeights ν y (fun τ ↦
        |(passageTime τ 0 (n • x) : ℝ) / n - (timeConstantAt ν x).toReal|)]
      exact integral_congr_ae (.of_forall fun τ ↦ by
        dsimp only; rw [passageTime_translate, zero_add, add_comm (n • x) y])
    · rw [infinitePi_weights_eq_zero hprob]; simp

/-- On a finite-dimensional lattice, almost surely `T(y, y + n x) / n → (timeConstantAt ν x).toReal`
simultaneously for all starting points `y` and directions `x`. -/
theorem ae_forall_tendsto_passageTime_add_nsmul_div [Finite ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ y x : ι → ℤ,
      Tendsto (fun n : ℕ ↦ (passageTime τ y (y + n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal) := ae_all_iff.2 fun y ↦ by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .of_forall fun _ x ↦ tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim x 0]; simp
  · by_cases hprob : IsProbabilityMeasure ν
    · exact ((measurePreserving_translateWeights ν y).quasiMeasurePreserving.ae
        (ae_forall_tendsto_passageTime_nsmul_div ν hmean)).mono fun _ hτ x ↦
          (hτ x).congr fun _ ↦ by rw [passageTime_translate, zero_add, add_comm (_ • x) y]
    · rw [infinitePi_weights_eq_zero hprob]; simp

end Shifted

/-! ### Rational-direction convergence -/

section RationalDirections

variable {ι : Type*}

private theorem tsum_indicator_natSucc_le (y : ℝ≥0∞) :
    (∑' k : ℕ, if ((k + 1 : ℕ) : ℝ≥0∞) ≤ y then (1 : ℝ≥0∞) else 0) ≤ y := by
  rcases eq_or_ne y ∞ with rfl | hy
  · exact le_top
  · set N : ℕ := ⌊y.toReal⌋₊
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right_iff.2 fun hle ↦ False.elim (by
      rw [Finset.mem_range, not_lt] at hk
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ y.toReal := by
        simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hy hle
      have h2 : y.toReal < (N : ℝ) + 1 := Nat.lt_floor_add_one y.toReal
      have h3 : (N : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
      linarith)]
    calc (∑ k ∈ Finset.range N, if ((k + 1 : ℕ) : ℝ≥0∞) ≤ y then (1 : ℝ≥0∞) else 0)
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
      _ = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ ENNReal.ofReal y.toReal := ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
      _ = y := ENNReal.ofReal_toReal hy

private theorem floor_natMul_div_eq (a : ι → ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) =
      (n / m) • a + fun i ↦ ((n % m : ℕ) * a i) / (m : ℤ) := by
  funext i
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hdiv : ((n : ℝ) * (a i : ℝ)) / m =
      (((n / m : ℕ) * a i : ℤ) : ℝ) + ((((n % m : ℕ) * a i : ℤ) : ℝ) / m) := by
    have hnm : (n : ℝ) = (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    rw [hnm, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]; field_simp [hm0.ne']
  have hfl : ⌊((((n % m : ℕ) * a i : ℤ) : ℝ) / m)⌋ = ((n % m : ℕ) * a i) / (m : ℤ) := by
    set z : ℤ := (n % m : ℕ) * a i; have hmZ : (0 : ℤ) < m := Int.natCast_pos.2 hm
    have heq := Int.mul_ediv_add_emod z (m : ℤ); have hlo := Int.emod_nonneg z hmZ.ne'
    have hhi := Int.emod_lt_of_pos z hmZ
    refine Int.floor_eq_iff.2 ⟨(le_div_iff₀ hm0).2 (by exact_mod_cast (by linarith :
      (z / (m : ℤ)) * (m : ℤ) ≤ z)), (div_lt_iff₀ hm0).2 (by exact_mod_cast (by linarith :
      z < (z / (m : ℤ) + 1) * (m : ℤ)))⟩
  simp only [hdiv, Int.floor_intCast_add, hfl, Pi.add_apply, Pi.smul_apply]; rw [nsmul_eq_mul]

private theorem support_subset_floor_natMul_div (a : ι → ℤ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Function.support a ⊆ Function.support (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) := fun i hi ↦ by
  simp only [Function.mem_support] at hi ⊢
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have ha : (a i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have : ⌊((n : ℝ) * (a i : ℝ)) / m⌋ ≤ -1 :=
      Int.floor_le_iff.2 (by linarith [(div_le_iff₀ hm0).2 (by nlinarith : (n : ℝ) * a i ≤ -1 * m)])
    omega
  · have ha : (1 : ℝ) ≤ a i := by exact_mod_cast Int.add_one_le_of_lt hpos
    have : (1 : ℤ) ≤ ⌊((n : ℝ) * (a i : ℝ)) / m⌋ :=
      Int.le_floor.2 (by exact_mod_cast (le_div_iff₀ hm0).2 (by nlinarith : (1 : ℝ) * m ≤ n * a i))
    omega

private theorem tendsto_natDiv_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
  tendsto_atTop_atTop.2 fun k ↦ ⟨k * m, fun _ hn ↦ (Nat.le_div_iff_mul_le hm).2 hn⟩

private theorem tendsto_natDiv_cast_div (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (𝓝 ((m : ℝ)⁻¹)) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hnm : (n : ℝ) = (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    have hrem : ((n % m : ℕ) : ℝ) < m := Nat.cast_lt.2 (Nat.mod_lt n hm)
    rw [Real.norm_eq_abs, show ((n / m : ℕ) : ℝ) / n - (m : ℝ)⁻¹ =
      -(((n % m : ℕ) : ℝ) / ((m : ℝ) * n)) by field_simp [hm0.ne', hn0.ne']; linarith,
      abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (mul_pos hm0 hn0) hn0]
    nlinarith

variable [DecidableEq ι]

private theorem ae_eventually_passageTime_shift_lt [Countable ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (a b : ι → ℤ) (hb : meanPassageTime ν b < ∞) (j : ℕ) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∀ᶠ k : ℕ in atTop,
        (passageTime τ (k • a) (k • a + b) : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) := by
  set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν; set M : ℕ := j + 1
  set E : ℕ → Set (ι × (ι → ℤ) → ℝ≥0) := fun k ↦
    {τ | (M : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ≤ (passageTime τ (k • a) (k • a + b) : ℝ)}
  set A : ℕ → Set (ι × (ι → ℤ) → ℝ≥0) := fun k ↦
    {τ | ((k + 1 : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) * (passageTime τ 0 b : ℝ≥0∞)}
  have hmeasA (k : ℕ) : MeasurableSet (A k) := measurableSet_le measurable_const
    (measurable_const.mul (measurable_passageTime 0 b).coe_nnreal_ennreal)
  have hpre (k : ℕ) : E k = translateWeights (k • a) ⁻¹' (A k) := by
    ext τ; simp only [E, A, Set.mem_preimage, Set.mem_ofPred_eq, passageTime_translate, zero_add,
      add_comm b (k • a)]
    rw [inv_mul_le_iff₀ (Nat.cast_pos.2 (Nat.succ_pos j)),
      ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  have hsum : (∑' k : ℕ, μ (E k)) ≠ ∞ := by
    have hle : ∑' k : ℕ, μ (E k) ≤ (M : ℝ≥0∞) * meanPassageTime ν b := by
      simp_rw [show ∀ k : ℕ, μ (E k) = ∫⁻ τ, Set.indicator (A k) (fun _ ↦ (1 : ℝ≥0∞)) τ ∂μ from
        fun k ↦ by rw [hpre k, (measurePreserving_translateWeights ν (k • a)).measure_preimage
          (hmeasA k).nullMeasurableSet, lintegral_indicator_const (hmeasA k) 1, one_mul]]
      rw [← lintegral_tsum fun k ↦ (measurable_const.indicator (hmeasA k)).aemeasurable,
        meanPassageTime_def,
        ← lintegral_const_mul _ (measurable_passageTime 0 b).coe_nnreal_ennreal]
      refine lintegral_mono fun τ ↦ ?_
      simpa only [Set.indicator_apply, A, Set.mem_ofPred_eq] using
        tsum_indicator_natSucc_le ((M : ℝ≥0∞) * (passageTime τ 0 b : ℝ≥0∞))
    exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) hb)).ne
  have hae : ∀ᵐ τ ∂μ, ∀ᶠ k : ℕ in atTop, τ ∉ E k := by
    rw [ae_iff, show {τ | ¬ ∀ᶠ k : ℕ in atTop, τ ∉ E k} = limsup E atTop from by
      ext τ; simp [limsup_eq_iInf_iSup_of_nat]]
    exact measure_limsup_atTop_eq_zero hsum
  exact hae.mono fun _ hτ ↦ hτ.mono fun _ hk ↦ lt_of_not_ge hk

private theorem ae_tendsto_passageTime_shift_div_zero [Countable ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (a b : ι → ℤ) (hb : meanPassageTime ν b < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      Tendsto (fun k : ℕ ↦ (passageTime τ (k • a) (k • a + b) : ℝ) / k) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 (ae_eventually_passageTime_shift_lt ν a b hb)] with τ hτ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hτ j)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_of_max_le_right hk; have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hk0.le)]
  have hrat : ((k + 1 : ℕ) : ℝ) / k ≤ 2 := by
    rw [div_le_iff₀ hk0, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.one_le_cast.2 hk1 : (1 : ℝ) ≤ k)]
  have hj' : ((j + 1 : ℕ) : ℝ)⁻¹ < ε / 2 := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using hj
  calc (passageTime τ (k • a) (k • a + b) : ℝ) / k
      < ((j + 1 : ℕ) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) / k) := by
        rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (hN k (le_of_max_le_left hk)) hk0
    _ ≤ ((j + 1 : ℕ) : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hrat (by positivity)
    _ < ε := by linarith

private theorem exists_pathEnd_rem {a : ι → ℤ} (ha : ∃ p, pathEnd 0 p = a) (m r : ℕ) :
    ∃ p, pathEnd 0 p = fun i ↦ ((r : ℤ) * a i) / (m : ℤ) := by
  rw [exists_pathEnd_eq_iff, sub_zero] at ha ⊢
  exact ha.subset fun i hi ↦ by
    simp only [Function.mem_support] at hi ⊢; intro h0; exact hi (by simp [h0])

private theorem tendsto_div_of_tendsto_natDiv {u : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {c : ℝ}
    (hu : Tendsto (fun k : ℕ ↦ u k / k) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ u (n / m) / n) atTop (𝓝 (c / m)) := by
  have hprod := (hu.comp (tendsto_natDiv_atTop hm)).mul (tendsto_natDiv_cast_div m)
  rw [← div_eq_mul_inv] at hprod
  refine hprod.congr' ((eventually_ge_atTop m).mono fun n hnm ↦ ?_)
  have hq0 : ((n / m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.div_pos hnm hm).ne'
  dsimp only [Function.comp_apply]; field_simp [hq0]

private theorem tendsto_passageTime_floor_div_of_ae {a : ι → ℤ} (ha : ∃ p, pathEnd 0 p = a)
    {m : ℕ} (hm : 0 < m) {τ : ι × (ι → ℤ) → ℝ≥0} {c : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (passageTime τ 0 (k • a) : ℝ) / k) atTop (𝓝 c))
    (hrem : ∀ r < m, Tendsto (fun k : ℕ ↦ (passageTime τ (k • a)
      (k • a + fun i ↦ ((r : ℤ) * a i) / (m : ℤ)) : ℝ) / k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n)
      atTop (𝓝 (c / m)) := by
  set b : ℕ → ι → ℤ := fun r i ↦ ((r : ℤ) * a i) / (m : ℤ)
  have hsum_rem : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range m,
      (passageTime τ ((n / m) • a) ((n / m) • a + b r) : ℝ) / (n / m : ℕ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_def] using tendsto_finsetSum (Finset.range m)
      fun r hr ↦ (hrem r (Finset.mem_range.1 hr)).comp (tendsto_natDiv_atTop hm)
  have hdiff : Tendsto (fun n : ℕ ↦
      (passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n -
        (passageTime τ 0 ((n / m) • a) : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop m).mono fun n hnm ↦ ?_)
      (by simpa only [zero_mul] using hsum_rem.mul (tendsto_natDiv_cast_div m))
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (hm.trans_le hnm)
    have hq0 : (0 : ℝ) < (n / m : ℕ) := Nat.cast_pos.2 (Nat.div_pos hnm hm)
    obtain ⟨p, hp⟩ := exists_pathEnd_rem ha m (n % m)
    have hsh : ∃ p, pathEnd ((n / m) • a) p = (n / m) • a + b (n % m) :=
      ⟨p, by have h := pathEnd_add 0 ((n / m) • a) p; rw [zero_add, hp, add_comm] at h; exact h⟩
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, floor_natMul_div_eq a hm n]
    have htri := abs_passageTime_sub_le_of_exists_pathEnd τ hsh 0
    rw [passageTime_comm τ _ 0, passageTime_comm τ _ 0] at htri
    refine (div_le_div_of_nonneg_right htri hn0.le).trans ?_
    rw [show (passageTime τ ((n / m) • a) ((n / m) • a + b (n % m)) : ℝ) / n =
        ((passageTime τ ((n / m) • a) ((n / m) • a + b (n % m)) : ℝ) / (n / m : ℕ)) *
          (((n / m : ℕ) : ℝ) / n) by field_simp [hq0.ne', hn0.ne']]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun r : ℕ ↦ (passageTime τ ((n / m) • a) ((n / m) • a + b r) : ℝ) / (n / m : ℕ))
      (fun _ _ ↦ div_nonneg (NNReal.coe_nonneg _) hq0.le)
      (Finset.mem_range.2 (Nat.mod_lt n hm))) (by positivity)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_div_of_tendsto_natDiv hm hlim)

private theorem abs_toReal_meanPassageTime_add_sub_le [Countable ι] (ν : Measure ℝ≥0)
    {x b : ι → ℤ} (hx : ∃ p, pathEnd 0 p = x) (hb : ∃ p, pathEnd 0 p = b)
    (hmx : meanPassageTime ν x < ∞) (hmb : meanPassageTime ν b < ∞) :
    |(meanPassageTime ν (x + b)).toReal - (meanPassageTime ν x).toReal| ≤
      (meanPassageTime ν b).toReal := by
  have h1 := meanPassageTime_add_le_of_exists_pathEnd ν hx b
  have hxb_fin : meanPassageTime ν (x + b) < ∞ := h1.trans_lt (ENNReal.add_lt_top.2 ⟨hmx, hmb⟩)
  obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hb
  have hxb : ∃ r, pathEnd 0 r = x + b := ⟨p ++ q, by
    rw [pathEnd_append, hp]; have h := pathEnd_add 0 x q; rw [zero_add, hq, add_comm] at h; exact h⟩
  have h2 : meanPassageTime ν x ≤ meanPassageTime ν (x + b) + meanPassageTime ν b := by
    simpa only [add_neg_cancel_right, meanPassageTime_neg] using
      meanPassageTime_add_le_of_exists_pathEnd ν hxb (-b)
  have h1r := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hmx.ne, hmb.ne⟩) h1).trans_eq
    (ENNReal.toReal_add hmx.ne hmb.ne)
  have h2r := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxb_fin.ne, hmb.ne⟩) h2).trans_eq
    (ENNReal.toReal_add hxb_fin.ne hmb.ne)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem not_exists_pathEnd_floor_natMul_div {a : ι → ℤ} (ha : ¬ ∃ p, pathEnd 0 p = a)
    {m n : ℕ} (hm : 0 < m) (hnm : m ≤ n) :
    ¬ ∃ p, pathEnd 0 p = fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋ := by
  rw [exists_pathEnd_eq_iff, sub_zero] at ha ⊢
  exact fun hfin ↦ ha (hfin.subset (support_subset_floor_natMul_div a hm hnm))

/-- **Simultaneous almost sure convergence along all rational directions.** On a lattice with
countably many axes, if every direction has finite mean passage time, then almost surely, for every
`a : ι → ℤ` and `m : ℕ` at once, `T(0, ⌊n a / m⌋) / n` converges to
`(timeConstantAt ν a).toReal / m`. -/
theorem ae_forall_tendsto_passageTime_floor_div [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ (a : ι → ℤ) (m : ℕ),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n)
        atTop (𝓝 ((timeConstantAt ν a).toReal / m)) := by
  have hzeroFun : (fun _ : ι ↦ (0 : ℤ)) = 0 := rfl
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .of_forall fun _ a _ ↦ tendsto_const_nhds.congr fun _ ↦ by
      rw [Subsingleton.elim a 0]; simp [hzeroFun]
  · by_cases hprob : IsProbabilityMeasure ν
    · have hrem := (ae_ball_iff (Set.countable_range (pathEnd (0 : ι → ℤ)))).2 fun a _ ↦
        ae_all_iff.2 fun m ↦ ae_all_iff.2 fun r ↦
          ae_tendsto_passageTime_shift_div_zero ν a (fun i ↦ ((r : ℤ) * a i) / (m : ℤ)) (hmean _)
      filter_upwards [ae_forall_tendsto_passageTime_nsmul_div ν hmean, hrem] with τ hτ hrem a m
      rcases m.eq_zero_or_pos with rfl | hm
      · simp [hzeroFun]
      · by_cases ha : ∃ p, pathEnd 0 p = a
        · exact tendsto_passageTime_floor_div_of_ae ha hm (hτ a) fun r _ ↦ hrem a ha m r
        · rw [timeConstantAt_eq_zero_of_not_exists_pathEnd ν ha, ENNReal.toReal_zero, zero_div]
          exact tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hnm ↦ by
            simp [passageTime_eq_zero_of_not_exists_pathEnd _
              (not_exists_pathEnd_floor_natMul_div ha hm hnm)])
    · rw [infinitePi_weights_eq_zero hprob]; simp

private theorem tendsto_integral_passageTime_floor_div [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) {a : ι → ℤ} (ha : ∃ p, pathEnd 0 p = a)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ ∫ τ, (passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n
        ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν))
      atTop (𝓝 ((timeConstantAt ν a).toReal / m)) := by
  set b : ℕ → ι → ℤ := fun r i ↦ ((r : ℤ) * a i) / (m : ℤ)
  have hmain := tendsto_div_of_tendsto_natDiv hm (by
    simpa only [integral_div, integral_passageTime_eq_toReal_meanPassageTime] using
      tendsto_integral_passageTime_nsmul_div ν (hmean a))
  have hdiff : Tendsto (fun n : ℕ ↦
      (meanPassageTime ν (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋)).toReal / n -
        (meanPassageTime ν ((n / m) • a)).toReal / n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop m).mono fun n hnm ↦ ?_)
      ((tendsto_const_nhds (x := ∑ r ∈ Finset.range m,
        (meanPassageTime ν (b r)).toReal)).div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, floor_natMul_div_eq a hm n]
    exact div_le_div_of_nonneg_right ((abs_toReal_meanPassageTime_add_sub_le ν
      ((exists_pathEnd_zero_nsmul_iff (Nat.div_pos hnm hm).ne').2 ha)
      (exists_pathEnd_rem ha m (n % m)) (hmean _) (hmean _)).trans
      (Finset.single_le_sum (f := fun r ↦ (meanPassageTime ν (b r)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.2 (Nat.mod_lt n hm))))
      (Nat.cast_nonneg n)
  exact ((by simpa only [sub_add_cancel, zero_add] using hdiff.add hmain :
    Tendsto (fun n : ℕ ↦ (meanPassageTime ν (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋)).toReal / n)
      atTop (𝓝 ((timeConstantAt ν a).toReal / m))).congr fun _ ↦ by
        rw [integral_div, integral_passageTime_eq_toReal_meanPassageTime])

/-- **`L¹` convergence along rational directions.** For any lattice vector `a : ι → ℤ` and natural
`m : ℕ`, `T(0, ⌊n a / m⌋) / n` converges to `(timeConstantAt ν a).toReal / m` in `L¹`. -/
theorem tendsto_integral_abs_passageTime_floor_div_sub [Countable ι] (ν : Measure ℝ≥0)
    (hmean : ∀ x : ι → ℤ, meanPassageTime ν x < ∞) (a : ι → ℤ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ τ, |(passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n -
          (timeConstantAt ν a).toReal / m|
        ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop (𝓝 0) := by
  have hzeroFun : (fun _ : ι ↦ (0 : ℤ)) = 0 := rfl
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [hzeroFun]
  · rcases isEmpty_or_nonempty ι with _ | _
    · exact tendsto_const_nhds.congr fun _ ↦ by rw [Subsingleton.elim a 0]; simp [hzeroFun]
    · by_cases hprob : IsProbabilityMeasure ν
      · by_cases ha : ∃ p, pathEnd 0 p = a
        · simpa only [Real.norm_eq_abs] using tendsto_integral_norm_sub_of_tendsto_integral
            (f := fun (n : ℕ) τ ↦
              (passageTime τ 0 (fun i ↦ ⌊((n : ℝ) * (a i : ℝ)) / m⌋) : ℝ) / n)
            (g := fun _ ↦ (timeConstantAt ν a).toReal / m)
            (μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
            (fun n ↦ (integrable_passageTime_of_mean_lt_top ν (hmean _)).div_const _)
            (integrable_const _)
            (fun n ↦ .of_forall fun _ ↦ div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg n))
            ((ae_forall_tendsto_passageTime_floor_div ν hmean).mono fun _ h ↦ h a m)
            (by simpa [integral_const] using tendsto_integral_passageTime_floor_div ν hmean ha hm)
        · rw [timeConstantAt_eq_zero_of_not_exists_pathEnd ν ha, ENNReal.toReal_zero, zero_div]
          exact tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hnm ↦ by
            simp [passageTime_eq_zero_of_not_exists_pathEnd _
              (not_exists_pathEnd_floor_natMul_div ha hm hnm)])
      · rw [infinitePi_weights_eq_zero hprob]; simp

end RationalDirections

/-! ### Exact one-dimensional formulas -/

section DimensionOne

private theorem sum_Ico_le_pathWeight_finOne (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) (x : Fin 1 → ℤ)
    (p : List (Fin 1 × Bool)) :
    ∑ k ∈ Finset.Ico (x 0) (pathEnd x p 0), τ (0, fun _ ↦ k) ≤ pathWeight τ x p := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨i, b⟩; obtain rfl : i = 0 := Fin.eq_zero i
    have htail := ih (x + stepVec (0 : Fin 1) b); rw [pathEnd_cons, pathWeight_cons]
    cases b
    · exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by simp))).trans
        (htail.trans le_add_self)
    · rcases lt_or_ge (x 0) (pathEnd (x + stepVec (0 : Fin 1) true) p 0) with hlt | hge
      · dsimp only
        have hins : Finset.Ico (x 0) (pathEnd (x + stepVec (0 : Fin 1) true) p 0) =
            insert (x 0) (Finset.Ico (x 0 + 1) (pathEnd (x + stepVec (0 : Fin 1) true) p 0)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp),
          show (fun _ : Fin 1 ↦ x 0) = x from funext fun j ↦ by rw [Fin.eq_zero j],
          show x 0 + 1 = (x + stepVec (0 : Fin 1) true) 0 by simp]
        simpa using add_le_add_left htail (τ (0, x))
      · dsimp only; rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty]; exact zero_le

/-- In dimension `1`, the passage time from `0` to `n e₀` is the sum of the `n` edge weights
between them. -/
theorem passageTime_finOne_zero_nsmul_single (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) (n : ℕ) :
    passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) =
      ∑ k ∈ Finset.range n, τ (0, k • Pi.single (0 : Fin 1) 1) := by
  have hpath (m : ℕ) (x : Fin 1 → ℤ) : pathWeight τ x (List.replicate m (0, true)) =
      ∑ k ∈ Finset.range m, τ (0, x + k • Pi.single (0 : Fin 1) 1) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, pathWeight_cons, Finset.sum_range_succ', ih, add_comm]
      simp only [stepVec_true, zero_smul, add_zero, ↓reduceIte, add_assoc]
      exact congrArg (· + τ (0, x)) (Finset.sum_congr rfl fun _ _ ↦ by rw [← succ_nsmul'])
  refine le_antisymm ((passageTime_le_pathWeight (p := List.replicate n (0, true))
    (by simp [pathEnd_def])).trans_eq (by simpa using hpath n 0))
    (le_passageTime τ (exists_pathEnd_eq 0 _) fun p hp ↦ ?_)
  have hIco : Finset.Ico (0 : ℤ) (n : ℤ) = (Finset.range n).map Nat.castEmbedding := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨fun ⟨h0, _⟩ ↦ ⟨k.toNat, by omega, Int.toNat_of_nonneg h0⟩, fun ⟨_, _, h⟩ ↦ by omega⟩
  have hlow := sum_Ico_le_pathWeight_finOne τ 0 p; rw [hp] at hlow
  have hfun (k : ℕ) : (fun _ : Fin 1 ↦ (k : ℤ)) = k • Pi.single (0 : Fin 1) (1 : ℤ) :=
    funext fun j ↦ by rw [Fin.eq_zero j]; simp
  simpa only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, hIco,
    Finset.sum_map, Nat.castEmbedding_apply, hfun] using hlow

/-- In dimension `1`, the expected passage time to `n e₀` is `n` times the mean edge weight. -/
theorem meanPassageTime_finOne_zero_nsmul_single (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (n : ℕ) :
    meanPassageTime ν (n • Pi.single (0 : Fin 1) 1) = (n : ℝ≥0∞) * ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  rw [meanPassageTime_def]
  simp_rw [passageTime_finOne_zero_nsmul_single, ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum (Finset.range n) fun k _ ↦
    (measurable_pi_apply (0, k • Pi.single (0 : Fin 1) 1)).coe_nnreal_ennreal]
  simp_rw [show ∀ k : ℕ, (∫⁻ τ, (τ (0, k • Pi.single (0 : Fin 1) 1) : ℝ≥0∞)
      ∂Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν) = ∫⁻ t, (t : ℝ≥0∞) ∂ν from fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν)
      (0, k • Pi.single (0 : Fin 1) (1 : ℤ))).lintegral_comp measurable_coe_nnreal_ennreal,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end DimensionOne

/-! ### Concrete checks and sharpness -/

section Examples

private noncomputable def stPetersburgLaw : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ≥0) ^ n)

private theorem isProbabilityMeasure_stPetersburgLaw : IsProbabilityMeasure stPetersburgLaw := ⟨by
  rw [stPetersburgLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [show (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1))) = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ pow_succ' _ n,
    ENNReal.tsum_geometric]; norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private theorem lintegral_stPetersburgLaw : ∫⁻ t, (t : ℝ≥0∞) ∂stPetersburgLaw = ∞ := by
  rw [stPetersburgLaw, lintegral_sum_measure, tsum_congr fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ measurable_coe_nnreal_ennreal, smul_eq_mul,
      ENNReal.coe_pow, ENNReal.coe_ofNat, pow_succ', mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

private theorem ae_one_le_stPetersburgLaw : ∀ᵐ t ∂stPetersburgLaw, (1 : ℝ≥0) ≤ t := by
  have hIio : MeasurableSet {a : ℝ≥0 | a < 1} := measurableSet_Iio
  rw [ae_iff, stPetersburgLaw]; simp only [not_le]
  rw [Measure.sum_apply _ hIio]; simp only [smul_apply, smul_eq_mul]
  exact tsum_eq_zero_iff.2 fun n ↦ by
    simp [Measure.dirac_apply' _ hIio, not_lt.2 (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))]

private theorem not_tendsto_finOne_of_lintegral_top (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hinf : ∫⁻ t, (t : ℝ≥0∞) ∂ν = ∞) (hge1_ν : ∀ᵐ t ∂ν, (1 : ℝ≥0) ≤ t) :
    meanPassageTime ν (Pi.single (0 : Fin 1) 1) = ∞ ∧
    (¬ ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν (Pi.single (0 : Fin 1) 1)).toReal)) ∧
    (¬ Tendsto (fun n : ℕ ↦ eLpNorm (fun τ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) : ℝ) /
        n - (timeConstantAt ν (Pi.single (0 : Fin 1) 1)).toReal) 1
        (Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν)) atTop (𝓝 0)) := by
  set μ := Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν
  have htc0 : (timeConstantAt ν (Pi.single (0 : Fin 1) 1)).toReal = 0 := by
    rw [show timeConstantAt ν (Pi.single (0 : Fin 1) 1) = ∞ from by
      rw [timeConstantAt_def, eq_top_iff, le_iInf₂_iff]; intro n hn
      rw [meanPassageTime_finOne_zero_nsmul_single ν n, hinf,
        ENNReal.mul_top (Nat.cast_ne_zero.2 hn.ne'),
        ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)], ENNReal.toReal_top]
  have hge1 : ∀ᵐ τ ∂μ, ∀ n : ℕ, 0 < n →
      (1 : ℝ) ≤ (passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) : ℝ) / n := by
    filter_upwards [ae_all_iff.2 fun k : ℕ ↦
      (measurePreserving_eval_infinitePi (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν)
        (0, k • Pi.single (0 : Fin 1) (1 : ℤ))).quasiMeasurePreserving.ae hge1_ν] with τ hτ n hn
    rw [passageTime_finOne_zero_nsmul_single, le_div_iff₀ (Nat.cast_pos.2 hn), one_mul]
    exact_mod_cast (by simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hτ k :
      (n : ℝ≥0) ≤ ∑ k ∈ Finset.range n, τ (0, k • Pi.single (0 : Fin 1) 1))
  refine ⟨by simpa [hinf] using meanPassageTime_finOne_zero_nsmul_single ν 1, fun hae ↦ ?_,
    fun hlp ↦ ?_⟩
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

-- Zero direction: the `L¹` error vanishes identically for every law `ν` and every `n`.
example {d : ℕ} (ν : Measure ℝ≥0) (n : ℕ) : ∫ τ, |(passageTime τ 0 (n • (0 : Fin d → ℤ)) : ℝ) / n -
    (timeConstantAt ν (0 : Fin d → ℤ)).toReal|
    ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = 0 := by simp

-- Constant weights `c ≥ 0`: along the first axis, the `L¹` error vanishes for every `n > 0`.
example {d : ℕ} [NeZero d] (c : ℝ≥0) {n : ℕ} (hn : 0 < n) : ∫ τ,
    |(passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ) / n -
      (timeConstant (d := d) (Measure.dirac c)).toReal|
    ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ Measure.dirac c) = 0 := by
  rw [Measure.infinitePi_dirac (fun _ ↦ c), integral_dirac, passageTime_const_zero_nsmul_single,
    timeConstant_dirac, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self, abs_zero]

-- Sharpness of `[IsProbabilityMeasure ν]` in `meanPassageTime_finOne_zero_nsmul_single`.
example : let ν : Measure ℝ≥0 := (2 : ℝ≥0∞) • Measure.dirac 1
    meanPassageTime ν (1 • Pi.single (0 : Fin 1) 1) ≠ (1 : ℝ≥0∞) * ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  intro ν
  have hpi : Measure.infinitePi (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν) = 0 :=
    infinitePi_weights_eq_zero fun h ↦ by have h1 := h.measure_univ; simp [ν] at h1
  simp [meanPassageTime_def, hpi, ν]

-- Sharpness of reachability `∃ p, pathEnd 0 p = y` in
-- `ae_forall_tendsto_passageTime_from_nsmul_div` when `ι = ℕ`.
example : let ν : Measure ℝ≥0 := Measure.dirac 1; let y : ℕ → ℤ := fun _ ↦ 1
    let x : ℕ → ℤ := Pi.single 0 1
    ¬ ∀ᵐ τ ∂(Measure.infinitePi fun _ : ℕ × (ℕ → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ y (n • x) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν x).toReal) := by
  intro ν y x hae
  have hmean (n : ℕ) : meanPassageTime ν (n • x) = n := by
    rw [meanPassageTime_def, Measure.infinitePi_dirac (fun _ ↦ (1 : ℝ≥0)),
      lintegral_dirac' _ (measurable_passageTime 0 _).coe_nnreal_ennreal,
      passageTime_const_zero_nsmul_single, mul_one, ENNReal.coe_natCast]
  have htc : timeConstantAt ν x = 1 := by
    simp only [timeConstantAt_def, hmean]
    exact le_antisymm ((iInf₂_le 1 one_pos).trans_eq (by simp)) (le_iInf₂ fun n hn ↦ by
      rw [ENNReal.div_self (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)])
  rw [Measure.infinitePi_dirac (fun _ ↦ (1 : ℝ≥0)), ae_dirac_iff (measurableSet_tendsto _
    fun n : ℕ ↦ (measurable_passageTime y (n • x)).coe_nnreal_real.div_const (n : ℝ))] at hae
  have hun (n : ℕ) : ¬ ∃ p, pathEnd y p = n • x := by
    rw [exists_pathEnd_eq_iff]; intro hfin
    exact (Set.finite_singleton (0 : ℕ)).infinite_compl (hfin.subset fun k hk ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hk
      simp [Function.mem_support, x, y, hk])
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (by
    simpa only [htc, ENNReal.toReal_one, passageTime_eq_zero_of_not_exists_pathEnd _ (hun _),
      NNReal.coe_zero, zero_div] using hae))

-- Sharpness of `meanPassageTime ν (Pi.single 0 1) < ∞` via the St. Petersburg law in `d = 1`.
example : ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
    meanPassageTime ν (Pi.single (0 : Fin 1) 1) = ∞ ∧
    (¬ ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) : ℝ) / n) atTop
        (𝓝 (timeConstantAt ν (Pi.single (0 : Fin 1) 1)).toReal)) ∧
    (¬ Tendsto (fun n : ℕ ↦ eLpNorm (fun τ ↦ (passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) : ℝ) /
        n - (timeConstantAt ν (Pi.single (0 : Fin 1) 1)).toReal) 1
        (Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν)) atTop (𝓝 0)) := by
  have := isProbabilityMeasure_stPetersburgLaw
  exact ⟨stPetersburgLaw, isProbabilityMeasure_stPetersburgLaw,
    not_tendsto_finOne_of_lintegral_top stPetersburgLaw lintegral_stPetersburgLaw
      ae_one_le_stPetersburgLaw⟩

end Examples

end TauCeti.FirstPassage
