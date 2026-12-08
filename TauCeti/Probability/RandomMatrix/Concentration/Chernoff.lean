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
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Exponential.Trace

/-!
# The matrix Chernoff inequality

For independent random Hermitian `d × d` matrices `Yₖ` with `0 ≤ Yₖ ≤ L` (in the Loewner order),
the extreme eigenvalues of the sum `∑ₖ Yₖ` concentrate around those of its mean `∑ₖ E Yₖ`. Write
`μ_max` and `μ_min` for upper and lower bounds on the eigenvalues of `∑ₖ E Yₖ`. Tropp's matrix
Chernoff inequality states

`P(λ_max(∑ₖ Yₖ) ≥ (1 + δ) μ_max) ≤ d [e^δ / (1 + δ)^(1 + δ)]^(μ_max / L)` for `δ ≥ 0`, and

`P(λ_min(∑ₖ Yₖ) ≤ (1 - δ) μ_min) ≤ d [e^(-δ) / (1 - δ)^(1 - δ)]^(μ_min / L)` for `0 ≤ δ ≤ 1`.

At `δ = 1` the second bound, `d e^{-μ_min / L}`, controls the probability that `∑ₖ Yₖ` is singular;
it is the limit `θ → ∞` of the Laplace-transform bound.

The proof feeds a semidefinite bound on each matrix cumulant generating function into the master
tail bound `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le`. By convexity,
`e^{θ x} ≤ 1 + g(θ) x` on `[0, L]` with `g(θ) = (e^{θ L} - 1) / L`, so the transfer rule gives
`exp (θ Y) ≤ 1 + g(θ) Y`. Taking expectations and using `1 + A ≤ exp A` and the operator
monotonicity of the logarithm gives `log E exp (θ Y) ≤ g(θ) E Y`.

As in the master tail bound, `λ_max(Y) ≥ t` is written as the existence of an eigenvalue
`x ∈ spectrum ℝ Y` with `t ≤ x`, and `λ_min(Y) ≤ t` as the existence of one with `x ≤ t`. The
bounds `μ_max` and `μ_min` are hypotheses on the spectrum of `∑ₖ E Yₖ`, so the extreme eigenvalues
themselves are the sharpest choices.

## Main results

* `Matrix.exp_smul_le_one_add_smul`: `exp (θ A) ≤ 1 + ((e^{θ L} - 1) / L) A` when `0 ≤ A ≤ L`.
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
  Computational Mathematics **12** (2012), 389–434, Theorem 1.1, Lemma 5.8 and Theorem 5.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]

namespace Matrix

/-- **Tropp's Chernoff bound on the matrix exponential.** If `0 ≤ A ≤ L` in the Loewner order,
then `exp (θ A) ≤ 1 + ((e^{θ L} - 1) / L) A` for every real `θ`. This is the transfer of the
convexity bound `e^{θ x} ≤ 1 + ((e^{θ L} - 1) / L) x` on `[0, L]`. -/
theorem exp_smul_le_one_add_smul {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} {L : ℝ}
    (hA₀ : 0 ≤ A) (hAL : A ≤ L • 1) (θ : ℝ) :
    NormedSpace.exp (θ • A) ≤ 1 + ((Real.exp (θ * L) - 1) / L) • A := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA₀
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ L := fun x hx ↦
    ⟨spectrum_nonneg_of_nonneg hA₀ hx, (le_algebraMap_iff_spectrum_le hA).1
      (by rwa [Algebra.algebraMap_eq_smul_one]) x hx⟩
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hA),
    ← cfc_comp_smul θ Real.exp A]
  calc cfc (fun x ↦ Real.exp (θ • x)) A
      ≤ cfc (fun x ↦ 1 + (Real.exp (θ * L) - 1) / L * x) A := by
        refine cfc_mono fun x hx ↦ ?_
        obtain ⟨hx₀, hxL⟩ := hspec x hx
        rcases hx₀.eq_or_lt with rfl | hx₀
        · simp
        have hL : 0 < L := hx₀.trans_le hxL
        have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (θ * L))
          (sub_nonneg.2 ((div_le_one hL).2 hxL)) (div_nonneg hx₀.le hL.le)
          (sub_add_cancel 1 (x / L))
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
        calc Real.exp (θ • x) = Real.exp (x / L * (θ * L)) := by
              rw [smul_eq_mul]; congr 1; field_simp
          _ ≤ 1 - x / L + x / L * Real.exp (θ * L) := h
          _ = 1 + (Real.exp (θ * L) - 1) / L * x := by ring
    _ = 1 + ((Real.exp (θ * L) - 1) / L) • A := by
        rw [cfc_add .., cfc_const_mul .., cfc_const .., cfc_id' ..]
        simp

/-- If `0 ≤ A ≤ L` in the Loewner order, then `e^{-|θ| L} ≤ exp (θ A) ≤ e^{|θ| L}` for every real
`θ`, since the eigenvalues of `θ A` lie in `[-|θ| L, |θ| L]`. -/
theorem exp_smul_mem_Icc {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} {L : ℝ} (hA₀ : 0 ≤ A)
    (hAL : A ≤ L • 1) (θ : ℝ) :
    NormedSpace.exp (θ • A) ∈ Set.Icc (algebraMap ℝ (Matrix n n 𝕜) (Real.exp (-(|θ| * L))))
      (algebraMap ℝ (Matrix n n 𝕜) (Real.exp (|θ| * L))) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA₀
  have hspec : ∀ x ∈ spectrum ℝ A, |θ • x| ≤ |θ| * L := fun x hx ↦ by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (spectrum_nonneg_of_nonneg hA₀ hx)]
    exact mul_le_mul_of_nonneg_left ((le_algebraMap_iff_spectrum_le hA).1
      (by rwa [Algebra.algebraMap_eq_smul_one]) x hx) (abs_nonneg θ)
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hA),
    ← cfc_comp_smul θ Real.exp A, ← cfc_const (Real.exp (-(|θ| * L))) A,
    ← cfc_const (Real.exp (|θ| * L)) A]
  exact ⟨cfc_mono fun x hx ↦ Real.exp_le_exp.2 (neg_le_of_abs_le (hspec x hx)),
    cfc_mono fun x hx ↦ Real.exp_le_exp.2 (le_of_abs_le (hspec x hx))⟩

end Matrix

namespace TauCeti.Probability

variable {Y : Ω → Matrix n n ℂ} {L : ℝ}

/-- A random matrix `Y` with `0 ≤ Y ≤ L` almost surely has an integrable exponential
`exp (θ Y)` for every real `θ`. -/
theorem integrable_exp_smul [IsFiniteMeasure μ] (hYm : AEMeasurable Y μ)
    (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ L • 1) (θ : ℝ) :
    Integrable (fun ω ↦ NormedSpace.exp (θ • Y ω)) μ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine .of_bound (NormedSpace.exp_continuous.measurable.comp_aemeasurable
    (hYm.const_smul θ)).aestronglyMeasurable (Real.exp (|θ| * L)) (hY.mono fun ω h ↦ ?_)
  have hI := Matrix.exp_smul_mem_Icc h.1 h.2 θ
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos _).le
    ((isStrictlyPositive_algebraMap (Real.exp_pos _)).nonneg.trans hI.1)).2 hI.2

/-- **The matrix Chernoff cumulant bound** (Tropp 2012, Lemma 5.8). If `0 ≤ Y ≤ L` almost surely,
then the matrix cumulant generating function satisfies
`log E exp (θ Y) ≤ ((e^{θ L} - 1) / L) E Y` for every real `θ`. -/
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
            (hY.mono fun ω h ↦ Matrix.exp_smul_le_one_add_smul h.1 h.2 θ)
      _ = cfc (fun x : ℝ ↦ 1 + x) (c • ∫ ω, Y ω ∂μ) := by
          rw [integral_add (integrable_const 1) hcY, integral_const, integral_smul,
            cfc_add .., cfc_const .., cfc_id' ..]
          simp
      _ ≤ cfc Real.exp (c • ∫ ω, Y ω ∂μ) :=
          cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]
      _ = NormedSpace.exp (c • ∫ ω, Y ω ∂μ) := CFC.real_exp_eq_normedSpace_exp hcE
  -- `E exp (θ Y) ≥ e^{-|θ| L}` is strictly positive, so the logarithm is monotone between them.
  have hpos : IsStrictlyPositive (∫ ω, NormedSpace.exp (θ • Y ω) ∂μ) := by
    refine IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap (Real.exp_pos (-(|θ| * L)))) ?_
    calc algebraMap ℝ (Matrix n n ℂ) (Real.exp (-(|θ| * L)))
        = ∫ _, algebraMap ℝ (Matrix n n ℂ) (Real.exp (-(|θ| * L))) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hEi
          (hY.mono fun ω h ↦ (Matrix.exp_smul_mem_Icc h.1 h.2 θ).1)
  calc cfc Real.log (∫ ω, NormedSpace.exp (θ • Y ω) ∂μ)
      ≤ cfc Real.log (NormedSpace.exp (c • ∫ ω, Y ω ∂μ)) :=
        CFC.log_monotoneOn hpos (Matrix.isStrictlyPositive_iff_posDef.2
          (Matrix.isHermitian_iff_isSelfAdjoint.2 hcE).posDef_exp) hle
    _ = c • ∫ ω, Y ω ∂μ := (Matrix.isHermitian_iff_isSelfAdjoint.2 hcE).cfc_log_exp

/-- The probability that a random `d × d` matrix has an eigenvalue in a given set is at most `d`:
it is at most `1`, and the spectrum is empty when `d = 0`. This is the bound that the Chernoff
inequalities reduce to at `δ = 0` or `L = 0`. -/
private theorem measureReal_exists_mem_spectrum_le_card [IsProbabilityMeasure μ]
    (Z : Ω → Matrix n n ℂ) (p : ℝ → Prop) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (Z ω), p x} ≤ Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [spectrum.of_subsingleton]
  · exact measureReal_le_one.trans (by exact_mod_cast Fintype.card_pos)

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Y : ι → Ω → Matrix n n ℂ} {L : ℝ}

/-- **The matrix Chernoff bound for the largest eigenvalue**, in Laplace-transform form (Tropp 2012,
proof of Theorem 5.1). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, and let
`m` bound every eigenvalue of `∑ₖ E Yₖ` from above. Then for every `θ ≥ 0` and every `t`,
the probability that `∑ₖ Yₖ` has an eigenvalue at least `t` is at most
`d exp (-θ t + ((e^{θ L} - 1) / L) m)`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_card_mul_exp (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (s : Finset ι) {m : ℝ} (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), x ≤ m) {θ : ℝ}
    (hθ : 0 ≤ θ) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (-θ * t + (Real.exp (θ * L) - 1) / L * m) := by
  have := hind.isProbabilityMeasure
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  set c := (Real.exp (θ * L) - 1) / L
  have hc : 0 ≤ c := by
    rcases lt_trichotomy L 0 with hL | rfl | hL
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 (by nlinarith))) hL.le
    · simp [c]
    · exact div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hL.le
  have hM : IsSelfAdjoint (∑ i ∈ s, ∫ ω, Y i ω ∂μ) := isSelfAdjoint_sum s fun i _ ↦
    IsSelfAdjoint.of_nonneg (integral_nonneg_of_ae ((hY i).mono fun ω h ↦ h.1))
  -- `∑ₖ log E exp (θ Yₖ) ≤ c ∑ₖ E Yₖ ≤ c m`.
  have hsum : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • Y i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) (c * m) := by
    calc ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • Y i ω) ∂μ)
        ≤ c • ∑ i ∈ s, ∫ ω, Y i ω ∂μ := by
          rw [Finset.smul_sum]
          exact Finset.sum_le_sum fun i _ ↦
            TauCeti.Probability.cfc_log_integral_exp_smul_le (hYm i) (hY i) θ
      _ ≤ c • algebraMap ℝ (Matrix n n ℂ) m :=
          smul_le_smul_of_nonneg_left (le_algebraMap_of_spectrum_le hm hM) hc
      _ = algebraMap ℝ (Matrix n n ℂ) (c * m) := by rw [map_mul, Algebra.smul_def]
  have hH : (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • Y i ω) ∂μ)).IsHermitian :=
    isSelfAdjoint_sum s fun i _ ↦ cfc_predicate Real.log _
  refine (hind.measureReal_exists_le_mem_spectrum_sum_le hYm
    (fun i ↦ (hY i).mono fun ω h ↦ IsSelfAdjoint.of_nonneg h.1) hθ
    (fun i ↦ TauCeti.Probability.integrable_exp_smul (hYm i) (hY i) θ) s t).trans ?_
  rw [Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hH.re_trace_exp_le_card_mul_exp
    ((le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).1 hsum)) (Real.exp_pos _).le

/-- **The matrix Chernoff bound for the least eigenvalue**, in Laplace-transform form (Tropp 2012,
proof of Theorem 5.1). Let `Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, and let
`m` bound every eigenvalue of `∑ₖ E Yₖ` from below. Then for every `θ ≥ 0` and every `t`,
the probability that `∑ₖ Yₖ` has an eigenvalue at most `t` is at most
`d exp (θ t + ((e^{-θ L} - 1) / L) m)`. -/
theorem measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ L • 1)
    (s : Finset ι) {m : ℝ} (hm : ∀ x ∈ spectrum ℝ (∑ i ∈ s, ∫ ω, Y i ω ∂μ), m ≤ x) {θ : ℝ}
    (hθ : 0 ≤ θ) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), x ≤ t} ≤
      Fintype.card n * Real.exp (θ * t + (Real.exp (-θ * L) - 1) / L * m) := by
  have := hind.isProbabilityMeasure
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using TauCeti.Probability.measureReal_exists_mem_spectrum_le_card _ _
  set c := (Real.exp (-θ * L) - 1) / L
  have hc : c ≤ 0 := by
    rcases lt_trichotomy L 0 with hL | rfl | hL
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.one_le_exp (by nlinarith))) hL.le
    · simp [c]
    · exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Real.exp_le_one_iff.2 (by nlinarith))) hL.le
  have hM : IsSelfAdjoint (∑ i ∈ s, ∫ ω, Y i ω ∂μ) := isSelfAdjoint_sum s fun i _ ↦
    IsSelfAdjoint.of_nonneg (integral_nonneg_of_ae ((hY i).mono fun ω h ↦ h.1))
  -- Apply the master tail bound to the independent matrices `-Yₖ`.
  have hind' : iIndepFun (fun i ω ↦ -Y i ω) μ :=
    hind.comp (fun _ A ↦ -A) fun _ ↦ measurable_neg
  have hneg (i : ι) (ω : Ω) : θ • -Y i ω = -θ • Y i ω := by rw [smul_neg, neg_smul]
  have hsum : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • -Y i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) (c * m) := by
    calc ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • -Y i ω) ∂μ)
        ≤ c • ∑ i ∈ s, ∫ ω, Y i ω ∂μ := by
          rw [Finset.smul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [hneg] using
            TauCeti.Probability.cfc_log_integral_exp_smul_le (hYm i) (hY i) (-θ)
      _ ≤ c • algebraMap ℝ (Matrix n n ℂ) m :=
          smul_le_smul_of_nonpos_left (algebraMap_le_of_le_spectrum hm hM) hc
      _ = algebraMap ℝ (Matrix n n ℂ) (c * m) := by rw [map_mul, Algebra.smul_def]
  have hH : (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • -Y i ω) ∂μ)).IsHermitian :=
    isSelfAdjoint_sum s fun i _ ↦ cfc_predicate Real.log _
  have hevent : {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, Y i ω), x ≤ t} =
      {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, -Y i ω), -t ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, ← spectrum.neg_eq, Set.mem_neg]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨-x, by rwa [neg_neg], neg_le_neg hxt⟩,
      fun ⟨x, hx, hxt⟩ ↦ ⟨-x, hx, by linarith⟩⟩
  rw [hevent]
  refine (hind'.measureReal_exists_le_mem_spectrum_sum_le (fun i ↦ (hYm i).neg)
    (fun i ↦ (hY i).mono fun ω h ↦ (IsSelfAdjoint.of_nonneg h.1).neg) hθ
    (fun i ↦ by simpa only [hneg] using
      TauCeti.Probability.integrable_exp_smul (hYm i) (hY i) (-θ)) s (-t)).trans ?_
  rw [Real.exp_add, mul_left_comm, neg_mul_neg]
  exact mul_le_mul_of_nonneg_left (hH.re_trace_exp_le_card_mul_exp
    ((le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).1 hsum)) (Real.exp_pos _).le

/-- **The matrix Chernoff inequality for the largest eigenvalue** (Tropp 2012, Theorem 1.1). Let
`Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, `L ≥ 0`, and let `m` bound every
eigenvalue of `∑ₖ E Yₖ` from above (for instance `m = λ_max(∑ₖ E Yₖ)`). Then for every `δ ≥ 0`,
`P(λ_max(∑ₖ Yₖ) ≥ (1 + δ) m) ≤ d [e^δ / (1 + δ)^(1 + δ)]^(m / L)`. -/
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
  have hδ' : 0 < 1 + δ := by linarith
  refine (hind.measureReal_exists_le_mem_spectrum_sum_le_card_mul_exp hYm hY s hm
    (div_pos (Real.log_pos (by linarith : (1 : ℝ) < 1 + δ)) hL).le _).trans_eq ?_
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos δ) (Real.rpow_pos_of_pos hδ' _)),
    Real.log_div (Real.exp_pos δ).ne' (Real.rpow_pos_of_pos hδ' _).ne', Real.log_exp,
    Real.log_rpow hδ', div_mul_cancel₀ _ hL.ne', Real.exp_log hδ']
  congr 2
  field_simp
  ring

/-- **The matrix Chernoff inequality for the least eigenvalue** (Tropp 2012, Theorem 1.1). Let
`Yₖ` be independent random `d × d` matrices with `0 ≤ Yₖ ≤ L`, `L ≥ 0`, and let `m` bound every
eigenvalue of `∑ₖ E Yₖ` from below (for instance `m = λ_min(∑ₖ E Yₖ)`). Then for `0 ≤ δ ≤ 1`,
`P(λ_min(∑ₖ Yₖ) ≤ (1 - δ) m) ≤ d [e^(-δ) / (1 - δ)^(1 - δ)]^(m / L)`. At `δ = 1`, where
`0 ^ 0 = 1`, this bounds the probability that `∑ₖ Yₖ` is singular by `d e^{-m / L}`. -/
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
  have hδ' : 0 < 1 - δ := by linarith
  refine (hind.measureReal_exists_mem_spectrum_sum_le_le_card_mul_exp hYm hY s hm
    (div_pos (neg_pos.2 (Real.log_neg hδ' (by linarith : 1 - δ < 1))) hL).le _).trans_eq ?_
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hδ' _)),
    Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hδ' _).ne', Real.log_exp,
    Real.log_rpow hδ', neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hL.ne', Real.exp_log hδ']
  congr 2
  field_simp
  ring

end ProbabilityTheory.iIndepFun
