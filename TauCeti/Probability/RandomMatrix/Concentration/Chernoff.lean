/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.Concentration.LaplaceTransform

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Exponential.Order
import TauCeti.Analysis.Matrix.Exponential.Trace

/-!
# The matrix Chernoff inequality

For independent random Hermitian `d × d` matrices `Yₖ` with `0 ≤ Yₖ ≤ L` (in the Loewner order),
the extreme eigenvalues of the sum `∑ₖ Yₖ` concentrate around those of its mean `∑ₖ E Yₖ`. Write
`μ_max` and `μ_min` for upper and lower bounds on the eigenvalues of `∑ₖ E Yₖ`. Tropp's matrix
Chernoff inequality states, for `L > 0`,

`P(λ_max(∑ₖ Yₖ) ≥ (1 + δ) μ_max) ≤ d [e^δ / (1 + δ)^(1 + δ)]^(μ_max / L)` for `δ ≥ 0`, and

`P(λ_min(∑ₖ Yₖ) ≤ (1 - δ) μ_min) ≤ d [e^(-δ) / (1 - δ)^(1 - δ)]^(μ_min / L)` for `0 ≤ δ ≤ 1`.

At `δ = 1` the second bound, `d e^{-μ_min / L}`, controls the probability that `∑ₖ Yₖ` is singular;
for `L > 0` it is the limit `θ → ∞` of the Laplace-transform bound. The theorems also allow
`L = 0`, where every `Yₖ` vanishes almost surely: Lean's convention `x / 0 = 0` makes the exponent
`μ / L` zero, so both right-hand sides are `d`.

The proof feeds a semidefinite bound on each matrix cumulant generating function into the master
tail bound `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le`. The chord bound
`Matrix.exp_smul_le_one_add_smul`, `exp (θ Y) ≤ 1 + g(θ) Y` with `g(θ) = (e^{θ L} - 1) / L`, is the
matrix Chernoff moment generating function bound of Ahlswede and Winter (Tropp's Lemma 5.8).
Taking expectations and using `1 + A ≤ exp A` and the operator monotonicity of the logarithm gives
`log E exp (θ Y) ≤ g(θ) E Y`. This is the route of Tropp's Remark 5.9 to his Corollary 5.2.

As in the master tail bound, `λ_max(Y) ≥ t` is written as the existence of an eigenvalue
`x ∈ spectrum ℝ Y` with `t ≤ x`, and `λ_min(Y) ≤ t` as the existence of one with `x ≤ t`. The
bounds `μ_max` and `μ_min` are hypotheses on the spectrum of `∑ₖ E Yₖ`, so the extreme eigenvalues
themselves are the sharpest choices.

## Main results

* `TauCeti.Probability.cfc_log_integral_exp_smul_le`: the **matrix Chernoff cumulant bound**
  `log E exp (θ Y) ≤ ((e^{θ L} - 1) / L) E Y` for a random matrix with `0 ≤ Y ≤ L`.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le_card_mul_exp` and
  `ProbabilityTheory.iIndepFun.measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp`: the
  upper and lower tails `d exp (-θ t + g(θ) μ_max)` and `d exp (θ t + g(-θ) μ_min)` for every
  `θ ≥ 0`.
* `ProbabilityTheory.iIndepFun.measureReal_exists_one_add_mul_le_mem_spectrum_sum_le`: the
  **matrix Chernoff inequality** for the largest eigenvalue.
* `ProbabilityTheory.iIndepFun.measureReal_exists_mem_spectrum_sum_le_one_sub_mul_le`: the
  **matrix Chernoff inequality** for the least eigenvalue.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Theorem 1.1, Corollary 5.2 and its proof,
  Lemma 5.8 and Remark 5.9.
* R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*, IEEE
  Transactions on Information Theory **48** (2002), 569–579, Theorem 19.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]

namespace TauCeti.Probability

variable {Y : Ω → Matrix n n ℂ} {L : ℝ}

/-- An almost-everywhere measurable random matrix `Y` with `0 ≤ Y ≤ L` almost surely has an
integrable exponential `exp (θ Y)` for every real `θ`, under a finite measure. -/
theorem integrable_exp_smul [IsFiniteMeasure μ] (hYm : AEMeasurable Y μ)
    (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ L • 1) (θ : ℝ) :
    Integrable (fun ω ↦ NormedSpace.exp (θ • Y ω)) μ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine .of_bound (NormedSpace.exp_continuous.measurable.comp_aemeasurable
    (hYm.const_smul θ)).aestronglyMeasurable (Real.exp (|θ| * L)) (hY.mono fun ω h ↦ ?_)
  have hI := (Y ω).exp_smul_mem_Icc h.1 h.2 θ
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos _).le
    ((isStrictlyPositive_algebraMap (Real.exp_pos _)).nonneg.trans hI.1)).2 hI.2

/-- **The matrix Chernoff cumulant bound**, the logarithmic form of the moment generating function
bound of Tropp 2012, Lemma 5.8 (due to Ahlswede and Winter). If `0 ≤ Y ≤ L` almost surely, then
the matrix cumulant generating function satisfies `log E exp (θ Y) ≤ ((e^{θ L} - 1) / L) E Y` for
every real `θ`. -/
theorem cfc_log_integral_exp_smul_le [IsProbabilityMeasure μ] (hYm : AEMeasurable Y μ)
    (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ L • 1) (θ : ℝ) :
    cfc Real.log (∫ ω, NormedSpace.exp (θ • Y ω) ∂μ) ≤
      ((Real.exp (θ * L) - 1) / L) • ∫ ω, Y ω ∂μ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set c := (Real.exp (θ * L) - 1) / L
  rcases le_or_gt L 0 with hL | hL
  · -- If `L ≤ 0`, then `Y = 0` almost surely and both sides vanish.
    have hY0 : ∀ᵐ ω ∂μ, Y ω = 0 := hY.mono fun ω h ↦
      le_antisymm (h.2.trans (smul_nonpos_of_nonpos_of_nonneg hL zero_le_one)) h.1
    have h1 : ∫ ω, NormedSpace.exp (θ • Y ω) ∂μ = 1 := by
      rw [integral_congr_ae (g := fun _ ↦ (1 : Matrix n n ℂ))
        (hY0.mono fun ω h ↦ by rw [h, smul_zero, NormedSpace.exp_zero])]
      simp
    rw [h1, integral_eq_zero_of_ae hY0, smul_zero]
    exact CFC.log_one.le
  have hYi : Integrable Y μ := .of_bound hYm.aestronglyMeasurable L (hY.mono fun ω h ↦
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hL.le h.1).2
      (by rw [Algebra.algebraMap_eq_smul_one]; exact h.2))
  have hEi := integrable_exp_smul hYm hY θ
  have hcY : Integrable (fun ω ↦ c • Y ω) μ := hYi.smul c
  have hcE : IsSelfAdjoint (c • ∫ ω, Y ω ∂μ) :=
    (IsSelfAdjoint.all c).smul (IsSelfAdjoint.of_nonneg (integral_nonneg_of_ae (hY.mono
      fun ω h ↦ h.1)))
  -- `E exp (θ Y) ≤ 1 + c E Y ≤ exp (c E Y)`.
  have hle : ∫ ω, NormedSpace.exp (θ • Y ω) ∂μ ≤ NormedSpace.exp (c • ∫ ω, Y ω ∂μ) := by
    calc ∫ ω, NormedSpace.exp (θ • Y ω) ∂μ ≤ ∫ ω, (1 + c • Y ω) ∂μ :=
          integral_mono_ae hEi ((integrable_const 1).add hcY)
            (hY.mono fun ω h ↦ (Y ω).exp_smul_le_one_add_smul h.1 h.2 θ)
      _ = 1 + c • ∫ ω, Y ω ∂μ := by
          rw [integral_add (integrable_const 1) hcY, integral_smul]
          simp
      _ = cfc (fun x : ℝ ↦ 1 + x) (c • ∫ ω, Y ω ∂μ) := by
          rw [cfc_const_add .., cfc_id' .., map_one]
      _ ≤ cfc Real.exp (c • ∫ ω, Y ω ∂μ) :=
          cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]
      _ = NormedSpace.exp (c • ∫ ω, Y ω ∂μ) := CFC.real_exp_eq_normedSpace_exp hcE
  -- `E exp (θ Y) ≥ e^{-|θ| L}` is strictly positive, so the logarithm is monotone between them.
  have hpos : IsStrictlyPositive (∫ ω, NormedSpace.exp (θ • Y ω) ∂μ) := by
    refine IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap (Real.exp_pos (-(|θ| * L)))) ?_
    calc algebraMap ℝ (Matrix n n ℂ) (Real.exp (-(|θ| * L)))
        = ∫ _, algebraMap ℝ (Matrix n n ℂ) (Real.exp (-(|θ| * L))) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hEi
          (hY.mono fun ω h ↦ ((Y ω).exp_smul_mem_Icc h.1 h.2 θ).1)
  calc cfc Real.log (∫ ω, NormedSpace.exp (θ • Y ω) ∂μ)
      ≤ cfc Real.log (NormedSpace.exp (c • ∫ ω, Y ω ∂μ)) :=
        CFC.log_monotoneOn hpos (Matrix.isStrictlyPositive_iff_posDef.2
          (Matrix.isHermitian_iff_isSelfAdjoint.2 hcE).posDef_exp) hle
    _ = c • ∫ ω, Y ω ∂μ := (Matrix.isHermitian_iff_isSelfAdjoint.2 hcE).cfc_log_exp

/-- The scalar identity behind both Chernoff forms: for `0 < b`, the exponent of the
Laplace-transform tail at `θ = log b / L` and threshold `b m` is the Chernoff factor
`(e^{b - 1} / b^b)^(m / L)`. At `L = 0` both sides are `1`. -/
private theorem exp_neg_mul_add_div_mul_eq_rpow {b : ℝ} (hb : 0 < b) (L m : ℝ) :
    Real.exp (-(Real.log b / L) * (b * m) + (Real.exp (Real.log b / L * L) - 1) / L * m) =
      (Real.exp (b - 1) / b ^ b) ^ (m / L) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  have hbb : 0 < b ^ b := Real.rpow_pos_of_pos hb b
  rw [div_mul_cancel₀ _ hL, Real.exp_log hb, Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hbb),
    Real.log_div (Real.exp_pos _).ne' hbb.ne', Real.log_exp, Real.log_rpow hb]
  congr 1
  field_simp
  ring

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Y : ι → Ω → Matrix n n ℂ} {L : ℝ}

/-- The common part of both Laplace-transform tails: the master tail bound for the independent
matrices `k Yᵢ`, whose cumulants the Chernoff cumulant bound controls by `c E Yᵢ` with
`c = (e^{θ k L} - 1) / L`, together with the bound `c x ≤ c m` for every eigenvalue `x` of
`∑ᵢ E Yᵢ`. At `θ = 0` it is the trivial bound `d`. -/
private theorem measureReal_exists_le_mem_spectrum_sum_smul_le (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (s : Finset ι) (k : ℝ) {m θ : ℝ} (hθ : 0 ≤ θ)
    (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ),
      (Real.exp (θ * k * L) - 1) / L * x ≤ (Real.exp (θ * k * L) - 1) / L * m) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, k • Y i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (-θ * t + (Real.exp (θ * k * L) - 1) / L * m) := by
  have := hind.isProbabilityMeasure
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  have hindk : iIndepFun (fun i ω ↦ k • Y i ω) μ :=
    hind.comp (fun _ A ↦ k • A) fun _ ↦ measurable_const_smul k
  have hsmul (i : ι) (ω : Ω) : θ • k • Y i ω = (θ * k) • Y i ω := smul_smul θ k _
  have hH : (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • k • Y i ω) ∂μ)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.2 (isSelfAdjoint_sum s fun i _ ↦ cfc_predicate _ _)
  have hM : IsSelfAdjoint (∑ i ∈ s, ∫ ω, Y i ω ∂μ) := isSelfAdjoint_sum s fun i _ ↦
    IsSelfAdjoint.of_nonneg (integral_nonneg_of_ae ((hY i).mono fun ω h ↦ h.1))
  -- `∑ᵢ log E exp (θ k Yᵢ) ≤ c ∑ᵢ E Yᵢ ≤ c m`.
  have hsum : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • k • Y i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) ((Real.exp (θ * k * L) - 1) / L * m) := by
    calc ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • k • Y i ω) ∂μ)
        ≤ ∑ i ∈ s, ((Real.exp (θ * k * L) - 1) / L) • ∫ ω, Y i ω ∂μ :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [hsmul] using
              TauCeti.Probability.cfc_log_integral_exp_smul_le (hYm i) (hY i) (θ * k)
      _ = cfc (fun x ↦ (Real.exp (θ * k * L) - 1) / L * x) (∑ i ∈ s, ∫ ω, Y i ω ∂μ) := by
          rw [cfc_const_mul_id _ _ hM, Finset.smul_sum]
      _ ≤ _ := (cfc_le_algebraMap_iff _ _ _ (ha := hM)).2 hm
  refine (hindk.measureReal_exists_le_mem_spectrum_sum_le (fun i ↦ (hYm i).const_smul k)
    (fun i ↦ (hY i).mono fun ω h ↦ Matrix.isHermitian_iff_isSelfAdjoint.2
      ((IsSelfAdjoint.all k).smul (IsSelfAdjoint.of_nonneg h.1))) hθ
    (fun i ↦ by simpa only [hsmul] using
      TauCeti.Probability.integrable_exp_smul (hYm i) (hY i) (θ * k)) s t).trans ?_
  rw [Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hH.re_trace_exp_le_card_mul_exp
    ((le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).1 hsum)) (Real.exp_pos _).le

/-- **The matrix Chernoff bound for the largest eigenvalue**, in Laplace-transform form (Tropp 2012,
proof of Corollary 5.2). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, and
let `m` bound every eigenvalue of `∑ₖ E Yₖ` from above. Then for every `θ ≥ 0` and every `t`,
the probability that `∑ₖ Yₖ` has an eigenvalue at least `t` is at most
`d exp (-θ t + ((e^{θ L} - 1) / L) m)`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_card_mul_exp (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (s : Finset ι) {m : ℝ} (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), x ≤ m) {θ : ℝ}
    (hθ : 0 ≤ θ) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (-θ * t + (Real.exp (θ * L) - 1) / L * m) := by
  -- `(e^{θ L} - 1) / L` is the slope of the increasing function `x ↦ e^{θ x}` between `0` and `L`.
  have hc : 0 ≤ (Real.exp (θ * L) - 1) / L := by
    simpa [slope_def_field] using
      ((Real.exp_monotone.comp (monotone_mul_left_of_nonneg hθ)).monotoneOn
        Set.univ).slope_nonneg (Set.mem_univ 0) (Set.mem_univ L)
  simpa using hind.measureReal_exists_le_mem_spectrum_sum_smul_le hYm hY s 1 hθ
    (fun x hx ↦ by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hm x hx) hc) t

/-- **The matrix Chernoff bound for the least eigenvalue**, in Laplace-transform form (Tropp 2012,
proof of Corollary 5.2). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, and
let `m` bound every eigenvalue of `∑ₖ E Yₖ` from below. Then for every `θ ≥ 0` and every `t`,
the probability that `∑ₖ Yₖ` has an eigenvalue at most `t` is at most
`d exp (θ t + ((e^{-θ L} - 1) / L) m)`. -/
theorem measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (s : Finset ι) {m : ℝ} (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), m ≤ x) {θ : ℝ}
    (hθ : 0 ≤ θ) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), x ≤ t} ≤
      Fintype.card n * Real.exp (θ * t + (Real.exp (-θ * L) - 1) / L * m) := by
  -- `(e^{-θ L} - 1) / L` is the slope of the decreasing function `x ↦ e^{-θ x}` between `0`
  -- and `L`.
  have hc : (Real.exp (-θ * L) - 1) / L ≤ 0 := by
    simpa [slope_def_field] using
      (Real.exp_monotone.comp_antitone fun _ _ h ↦ mul_le_mul_of_nonpos_left h
        (neg_nonpos.2 hθ) : Antitone fun x ↦ Real.exp (-θ * x)).antitoneOn
        Set.univ |>.slope_nonpos (Set.mem_univ 0) (Set.mem_univ L)
  -- The event is the upper-tail event of the matrices `-Yₖ` at `-t`.
  have hevent : {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), x ≤ t} =
      {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, (-1 : ℝ) • Y i ω), -t ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, neg_one_smul, Finset.sum_neg_distrib, ← spectrum.neg_eq,
      Set.mem_neg]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨-x, by rwa [neg_neg], neg_le_neg hxt⟩,
      fun ⟨x, hx, hxt⟩ ↦ ⟨-x, hx, by linarith⟩⟩
  have hk : θ * -1 * L = -θ * L := by ring
  rw [hevent]
  refine (hind.measureReal_exists_le_mem_spectrum_sum_smul_le hYm hY s (-1) hθ
    (fun x hx ↦ by rw [hk]; exact mul_le_mul_of_nonpos_left (hm x hx) hc) (-t)).trans_eq ?_
  rw [hk, neg_mul_neg]

/-- **The matrix Chernoff inequality for the largest eigenvalue** (Tropp 2012, Theorem 1.1 and
Corollary 5.2). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, `L ≥ 0`, and let
`m` bound every eigenvalue of `∑ₖ E Yₖ` from above (for instance `m = λ_max(∑ₖ E Yₖ)`). Then for
every `δ ≥ 0`, `P(λ_max(∑ₖ Yₖ) ≥ (1 + δ) m) ≤ d [e^δ / (1 + δ)^(1 + δ)]^(m / L)`. At `L = 0` the
exponent `m / L` is `0` by Lean's convention `x / 0 = 0`, so the bound is `d`. -/
theorem measureReal_exists_one_add_mul_le_mem_spectrum_sum_le (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (hL : 0 ≤ L) (s : Finset ι) {m : ℝ}
    (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), x ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), (1 + δ) * m ≤ x} ≤
      Fintype.card n * (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (m / L) := by
  have := hind.isProbabilityMeasure
  rcases hL.eq_or_lt with rfl | hL
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  rcases hδ.eq_or_lt with rfl | hδ
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  refine (hind.measureReal_exists_le_mem_spectrum_sum_le_card_mul_exp hYm hY s hm
    (div_pos (Real.log_pos (by linarith : (1 : ℝ) < 1 + δ)) hL).le _).trans_eq ?_
  rw [TauCeti.Probability.exp_neg_mul_add_div_mul_eq_rpow (by linarith),
    add_sub_cancel_left]

/-- **The matrix Chernoff inequality for the least eigenvalue** (Tropp 2012, Theorem 1.1 and
Corollary 5.2). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, `L ≥ 0`, and let
`m` bound every eigenvalue of `∑ₖ E Yₖ` from below (for instance `m = λ_min(∑ₖ E Yₖ)`). Then for
`0 ≤ δ ≤ 1`, `P(λ_min(∑ₖ Yₖ) ≤ (1 - δ) m) ≤ d [e^(-δ) / (1 - δ)^(1 - δ)]^(m / L)`. At `δ = 1`,
where `0 ^ 0 = 1`, this bounds the probability that `∑ₖ Yₖ` is singular by `d e^{-m / L}`. At
`L = 0` the exponent `m / L` is `0` by Lean's convention `x / 0 = 0`, so the bound is `d`. -/
theorem measureReal_exists_mem_spectrum_sum_le_one_sub_mul_le (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (hL : 0 ≤ L) (s : Finset ι) {m : ℝ}
    (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), m ≤ x) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), x ≤ (1 - δ) * m} ≤
      Fintype.card n * (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ (m / L) := by
  have := hind.isProbabilityMeasure
  rcases hL.eq_or_lt with rfl | hL
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  rcases hδ₀.eq_or_lt with rfl | hδ₀
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  rcases hδ₁.lt_or_eq with hδ₁ | rfl
  swap
  · -- At `δ = 1`, let `θ → ∞` in the Laplace-transform bound at `t = 0`.
    have h0 : Filter.Tendsto (fun θ : ℝ ↦ Real.exp (-θ * L)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.atBot_mul_const hL)
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ θ * 0 + (Real.exp (-θ * L) - 1) / L * m)
        Filter.atTop (nhds (-1 * (m / L))) := by
      convert ((h0.sub_const 1).div_const L).mul_const m using 2
      · simp
      · ring
    rw [sub_self, zero_mul, Real.rpow_zero, div_one, ← Real.exp_mul]
    exact ge_of_tendsto ((Real.continuous_exp.tendsto _).comp hlim |>.const_mul _)
      ((Filter.eventually_ge_atTop 0).mono fun θ hθ ↦
        hind.measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp hYm hY s hm hθ 0)
  refine (hind.measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp hYm hY s hm
    (θ := -(Real.log (1 - δ) / L)) (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by linarith) (by linarith)) hL.le)) _).trans_eq ?_
  rw [neg_neg, TauCeti.Probability.exp_neg_mul_add_div_mul_eq_rpow (by linarith),
    sub_sub_cancel_left]

end ProbabilityTheory.iIndepFun
