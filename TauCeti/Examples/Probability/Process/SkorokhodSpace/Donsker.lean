/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Donsker
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional

/-!
# Examples: Donsker's theorem in the Skorokhod space

Worked instances of Donsker's theorem for a walk whose steps `ω j` are the coordinates of the
infinite product of a law `ρ` on `ℝ`
(`MeasureTheory.MemLp.tendstoInDistribution_stepPath_infinitePi`). Its rescaled step path is
`t ↦ (ω 0 + ⋯ + ω (⌊n t⌋ - 1)) / √n`.

* For Rademacher steps, the limit is Brownian motion itself.
* For steps equal to `0`, both the rescaled step paths and the limit are the zero path.
* For square-integrable steps of mean `m ≠ 0`, the laws at time `1` of the rescaled step paths do
  not form a tight set, so the mean has to be subtracted.
* For centred square-integrable steps, the largest jump on `[0, T]` of the rescaled step path tends
  to `0` in probability, since the limit is continuous. This jump is `max {|ω j| / √n : j < ⌊n T⌋}`:
  for `n = 1` only `ω 0` counts if `T = 3 / 2`, and no step counts if `T = 1 / 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Cadlag TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagDonsker

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {W : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure W]

/-! ### Rademacher steps -/

/-- The rescaled step paths of the simple symmetric random walk converge in distribution to
Brownian motion. -/
example (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i) atTop
      (fun ω : C(ℝ≥0, ℝ) ↦ ofContinuous ω)
      (fun _ ↦ Measure.infinitePi fun _ ↦ rademacherMeasure) W := by
  have h2 : MemLp id 2 rademacherMeasure := HasLaw.id.memLp_rademacherMeasure 2
  simpa using h2.tendstoInDistribution_stepPath_infinitePi_of_integral_eq_zero
    integral_id_rademacherMeasure hW

/-! ### Zero steps -/

/-- If the steps are `0`, the rescaled step paths are almost surely the zero path. -/
example : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (0 : ℝ), ∀ n : ℕ,
    (stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i) = const 0 := by
  have h (i : ℕ) : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (0 : ℝ), ω i = 0 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))
      i).quasiMeasurePreserving.ae (p := (· = 0)) (by simp [ae_dirac_eq])
  filter_upwards [ae_all_iff.2 h] with ω hω n
  simp [hω]

/-- If the steps are `0`, the limit in Donsker's theorem is the zero path. -/
example (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i) atTop
      (fun _ : C(ℝ≥0, ℝ) ↦ const 0)
      (fun _ ↦ Measure.infinitePi fun _ ↦ Measure.dirac (0 : ℝ)) W := by
  have h := (memLp_dirac (f := id) (p := 2) (a := (0 : ℝ))
    (by simp)).tendstoInDistribution_stepPath_infinitePi_of_integral_eq_zero (by simp) hW
  have hzero (ω : C(ℝ≥0, ℝ)) : ofContinuous (√(Var[id; Measure.dirac (0 : ℝ)]) • ω) = const 0 := by
    ext t
    simp
  simpa only [hzero] using h

/-! ### Steps with nonzero mean -/

/-- **The mean has to be subtracted.** If the steps have mean `m ≠ 0`, the laws of `S n / √n`, the
value at time `1` of the uncentred rescaled step path, do not form a tight set. Indeed Donsker's
theorem at time `1` keeps `S n / √n - √n m` bounded in probability, while `√n m` is unbounded. -/
example (h2 : MemLp id 2 ρ) (hm : ∫ x, x ∂ρ ≠ 0) :
    ¬ IsTightMeasureSet (range fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ ρ).map fun ω ↦
      stepPath n (fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i) 1) := by
  intro htight
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ ρ
  let m : ℝ := ∫ x, x ∂ρ
  let Y (n : ℕ) (ω : ℕ → ℝ) : ℝ := (√n)⁻¹ * ∑ i ∈ Finset.range n, ω i
  -- Uniformly in `n`, the variable `Y n` is at most `R` up to an event of probability `1 / 3`.
  obtain ⟨K, hK, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight 3⁻¹
    (by simp)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hY (n : ℕ) : P {ω | R < ‖Y n ω‖} ≤ 3⁻¹ := by
    have hle := hKle _ (mem_range_self n)
    rw [Measure.map_apply (by simp only [stepPath_apply]; fun_prop) hK.measurableSet.compl] at hle
    refine le_trans (measure_mono fun ω hω ↦ ?_) hle
    exact fun hωK ↦ (hR _ hωK).not_gt (by simpa [Y] using hω)
  -- By Donsker's theorem, so is `Y n - √n m`, for large `n`.
  have hconv := ((h2.tendstoInDistribution_stepPath_infinitePi
    isBrownianReal_eval_wienerMeasure).cadlag_eval (J := {1}) fun t _ ↦ .of_forall fun ω ↦
      (mem_range_ofContinuous.1 (mem_range_self _)).continuousAt).continuous_comp
        (continuous_apply ⟨1, Finset.mem_singleton_self 1⟩)
  obtain ⟨R', hR'⟩ := hconv.exists_measure_nnnorm_ge_le (ε := 3⁻¹) (by simp)
  have hgrow : Tendsto (fun n : ℕ ↦ √n * |m|) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.2 hm)
  obtain ⟨n, hn, hn0, hnR⟩ :=
    (hR'.and ((eventually_gt_atTop 0).and (hgrow.eventually_gt_atTop (R + R')))).exists
  -- One of the two events has to occur once `√n |m| > R + R'`.
  have hcover : (univ : Set (ℕ → ℝ)) ⊆ {ω | R < ‖Y n ω‖} ∪
      {ω | R' ≤ ‖(√n)⁻¹ * (∑ i ∈ Finset.range n, ω i - n * m)‖₊} := by
    intro ω _
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, ← NNReal.coe_lt_coe,
      coe_nnNorm, Real.norm_eq_abs] at h
    have hs : √n ≠ 0 := by positivity
    have hsub : √n * m = Y n ω - (√n)⁻¹ * (∑ i ∈ Finset.range n, ω i - n * m) := by
      have hsq : (n : ℝ) = √n * √n := (Real.mul_self_sqrt n.cast_nonneg).symm
      simp only [Y]
      nth_rw 4 [hsq]
      field_simp
      ring
    have habs : √n * |m| = |√n * m| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [habs, hsub] at hnR
    linarith [abs_sub (Y n ω) ((√n)⁻¹ * (∑ i ∈ Finset.range n, ω i - n * m))]
  have hone : (1 : ℝ≥0∞) ≤ 3⁻¹ + 3⁻¹ := by
    rw [← measure_univ (μ := P)]
    exact (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add (hY n) (by simpa using hn)))
  have h23 : (3⁻¹ + 3⁻¹ : ℝ≥0∞).toReal = 2 / 3 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have := ENNReal.toReal_mono (by simp) hone
  norm_num [h23] at this

/-! ### The largest jump -/

/-- For centred steps, the largest jump of the rescaled step path on `[0, T]` tends to `0` in
probability, since the limit in Donsker's theorem is continuous. -/
example (h2 : MemLp id 2 ρ) (h0 : ∫ x, x ∂ρ = 0) (T : ℝ≥0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (fun (n : ℕ) ω ↦ (stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i).maxJump T)
      atTop (fun _ ↦ 0) := by
  have hlim (ω : C(ℝ≥0, ℝ)) : (ofContinuous (√(Var[id; ρ]) • ω)).maxJump T = 0 :=
    maxJump_eq_zero_iff.2 fun t _ ↦
      (mem_range_ofContinuous.1 (mem_range_self _)).continuousAt
  have hD := h2.tendstoInDistribution_stepPath_infinitePi_of_integral_eq_zero h0
    isBrownianReal_eval_wienerMeasure
  have hconv := hD.comp_of_ae_continuousAt (g := fun x : Cadlag ℝ ↦ x.maxJump T)
    (fun _ ↦ (measurable_maxJump T).aemeasurable) <| by
      refine (ae_map_iff hD.aemeasurable_limit (measurableSet_of_continuousAt _)).2
        (.of_forall fun ω ↦ continuousAt_maxJump_apply ?_)
      exact (mem_range_ofContinuous.1 (mem_range_self _)).continuousAt
  refine tendstoInMeasure_iff_dist.2 fun ε hε ↦ ?_
  have h := hconv.tendsto_measure_preimage_of_null_frontier (s := Ici ε) (by
    simp [preimage, hlim, hε.ne])
  simpa [preimage, hlim, hε.not_ge, abs_of_nonneg (maxJump_nonneg _ _)] using h

/-- The largest jump of the rescaled step path on `[0, T]` is `max {|ω j| / √n : j < ⌊n T⌋}`. -/
example (n : ℕ) (ω : ℕ → ℝ) (T : ℝ≥0) :
    (stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i).maxJump T =
      ((Finset.range ⌊n * T⌋₊).sup fun j ↦ ‖(√n)⁻¹ * ω j‖₊ : ℝ≥0) := by
  simp only [Finset.mul_sum, maxJump_stepPath_sum_range]

/-- For `n = 1` and `T = 3 / 2`, only the first step counts. -/
example (ω : ℕ → ℝ) : (stepPath (1 : ℕ) fun j ↦
    (√(1 : ℕ))⁻¹ * ∑ i ∈ Finset.range j, ω i).maxJump (3 / 2) = |ω 0| := by
  have h : ⌊(3 / 2 : ℝ≥0)⌋₊ = 1 :=
    (Nat.floor_eq_iff zero_le).2 (by norm_num [div_lt_iff₀, le_div_iff₀])
  simp only [Finset.mul_sum, maxJump_stepPath_sum_range]
  simp [h, -one_div]

/-- For `n = 1` and `T = 1 / 2`, no step counts. -/
example (ω : ℕ → ℝ) : (stepPath (1 : ℕ) fun j ↦
    (√(1 : ℕ))⁻¹ * ∑ i ∈ Finset.range j, ω i).maxJump (1 / 2) = 0 := by
  have h : ⌊(1 / 2 : ℝ≥0)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num [div_lt_iff₀])
  simp only [Finset.mul_sum, maxJump_stepPath_sum_range]
  simp [h, -one_div]

end TauCeti.Examples.CadlagDonsker
