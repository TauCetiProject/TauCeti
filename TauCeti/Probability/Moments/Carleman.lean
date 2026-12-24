/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Analysis.Calculus.DenjoyCarleman
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.IteratedDeriv
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Moments.SqrtSymmetrization

/-!
# Carleman's criteria for moment determinacy

Let `μ` be a measure on `ℝ` with finite moments `s n = ∫ x ^ n ∂μ`.

* **Hamburger.** If `∑_{n ≥ 1} s (2 n) ^ (-1 / (2 n)) = ∞`, then `μ` is the only measure on `ℝ`
  with the moments `s n`.
* **Stieltjes.** If `μ` is carried by `[0, ∞)` and `∑_{n ≥ 1} s n ^ (-1 / (2 n)) = ∞`, then `μ` is
  the only measure carried by `[0, ∞)` with the moments `s n`.

The sums are taken in `ℝ≥0∞`, where a vanishing moment `s (2 n)`, `n ≥ 1`, contributes
`0 ^ (-1 / (2 n)) = ∞`. So the criteria hold for `μ = 0` and for multiples of the Dirac measure
at `0`, whose even moments of positive order vanish.

If `ν` has the same moments as `μ`, the difference of the characteristic functions vanishes at `0`
with all its derivatives, and its `n`-th derivative is bounded by the sum of the absolute moments
of order `n` of `μ` and `ν`. The absolute moments are log-convex, and those of even order are the
moments, so the uniqueness half of the Denjoy–Carleman theorem applies. The Stieltjes form follows
from the Hamburger form for the image of `μ` under `x ↦ ±√x`, with equal weights
(`MeasureTheory.Measure.sqrtSymmetrization`).

## Main results

* `TauCeti.isMomentDeterminate_of_tsum_eq_top`: Carleman's criterion on the line.
* `TauCeti.eq_of_tsum_eq_top_stieltjes`: Carleman's criterion on the half-line.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 4.3, p. 80, and Propositions 3.18–3.19, p. 68, for the symmetrization.
* P. Koosis, *The Logarithmic Integral I*, Cambridge Studies in Advanced Mathematics 12, Cambridge
  University Press, 1988, Chapter V, §C.1.

The proofs are adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ}

/-! ### The Hamburger form -/

/-- Two measures with the same finite moments have the same characteristic function when those
moments satisfy Carleman's condition. -/
private theorem charFun_eq_of_tsum_eq_top (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∑' n : ℕ, ENNReal.ofReal (∫ x, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 / (2 * (n + 1) : ℝ))) = ∞)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : charFun ν = charFun μ := by
  have := isFiniteMeasure_of_forall_integrable_pow hμ
  have := isFiniteMeasure_of_forall_integrable_pow hν
  have hLp {η : Measure ℝ} (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) :
      MemLp id n η := by
    unfold id
    simpa only [pow_one] using memLp_pow_of_forall_integrable_pow
      (fun x _ _ ↦ norm_pow x _)
      (ENNReal.natCast_ne_top n) hη 1
  have habs {η : Measure ℝ} (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) :
      Integrable (fun x : ℝ ↦ |x| ^ n) η := by simpa using (hη n).norm
  have hsmooth {η : Measure ℝ} [IsFiniteMeasure η]
      (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) (t : ℝ) :
      HasDerivAt (iteratedDeriv n (charFun η)) (iteratedDeriv (n + 1) (charFun η) t) t :=
    (contDiff_charFun (hLp hη (n + 1))).hasDerivAt_iteratedDeriv
      (by exact_mod_cast n.lt_succ_self) t
  have hadd (n : ℕ) : ∫ x, |x| ^ n ∂(ν + μ) = ∫ x, |x| ^ n ∂ν + ∫ x, |x| ^ n ∂μ :=
    integral_add_measure (habs hν n) (habs hμ n)
  have hzero := Convex.eqOn_zero_of_tsum_rpow_eq_top_of_hasDerivWithinAt
    (s := univ) (a := 0) (C := 2)
    (F := fun n t ↦ iteratedDeriv n (charFun ν) t - iteratedDeriv n (charFun μ) t)
    (M := fun n ↦ (∫ x, |x| ^ n ∂(ν + μ)) / 2) convex_univ
    (fun n t _ ↦ ((hsmooth hν n t).sub (hsmooth hμ n t)).hasDerivWithinAt) (fun n t _ ↦ ?_)
    (fun n ↦ ?_) ?_ (mem_univ _) (fun n ↦ ?_)
  · funext t
    simpa [sub_eq_zero] using hzero (mem_univ t)
  · rw [hadd, NNReal.coe_ofNat, mul_div_cancel₀ _ two_ne_zero]
    exact (norm_sub_le _ _).trans (add_le_add (norm_iteratedDeriv_charFun_le (hLp hν n) t)
      (norm_iteratedDeriv_charFun_le (hLp hμ n) t))
  · have hsq := sq_integral_norm_pow_succ_le (f := id)
      ((habs hν n).add_measure (habs hμ n)) ((habs hν (n + 2)).add_measure (habs hμ (n + 2)))
    simp only [id, Real.norm_eq_abs] at hsq
    linarith
  · refine top_le_iff.1 (h.ge.trans ?_)
    have hinj : Function.Injective fun n : ℕ ↦ 2 * n + 1 := fun m n hmn ↦ by lia
    refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) (tsum_comp_le_tsum_of_injective hinj _)
    have hexp : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [hexp, hadd]
    simp only [(even_two_mul (n + 1)).pow_abs, hmom]
    congr 2 <;> push_cast <;> ring
  · rw [iteratedDeriv_charFun_zero (hLp hν n), iteratedDeriv_charFun_zero (hLp hμ n), hmom,
      sub_self]

/-- **Carleman's criterion for the Hamburger moment problem.** If `μ` is a measure on `ℝ` with
finite moments `s n = ∫ x ^ n ∂μ` and `∑_{n ≥ 1} s (2 n) ^ (-1 / (2 n)) = ∞`, then `μ` is the only
measure on `ℝ` with these moments. The sum is taken in `ℝ≥0∞`, so that a vanishing moment
`s (2 n)`, as for `μ = 0` or the Dirac measure at `0`, contributes the term `∞`. -/
theorem isMomentDeterminate_of_tsum_eq_top (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (h : ∑' n : ℕ, ENNReal.ofReal (∫ x, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 / (2 * (n + 1) : ℝ))) = ∞) :
    μ.IsMomentDeterminate where
  integrable_pow := hμ
  eq_of_forall_integral_pow_eq hν hmom := by
    have := isFiniteMeasure_of_forall_integrable_pow hμ
    have := isFiniteMeasure_of_forall_integrable_pow hν
    exact Measure.ext_of_charFun (charFun_eq_of_tsum_eq_top hμ hν h hmom)

/-! ### The Stieltjes form -/

/-- **Carleman's criterion for the Stieltjes moment problem.** If `μ` is a measure on `ℝ` carried
by `[0, ∞)`, with finite moments `s n = ∫ x ^ n ∂μ`, and `∑_{n ≥ 1} s n ^ (-1 / (2 n)) = ∞`, then
`μ` is the only measure carried by `[0, ∞)` with these moments. The sum is taken in `ℝ≥0∞`, so
that a vanishing moment, as for `μ = 0` or the Dirac measure at `0`, contributes the term `∞`. -/
theorem eq_of_tsum_eq_top_stieltjes (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∑' n : ℕ, ENNReal.ofReal (∫ x, x ^ (n + 1) ∂μ) ^ (-(1 / (2 * (n + 1) : ℝ))) = ∞)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : ν = μ := by
  have := isFiniteMeasure_of_forall_integrable_pow hμ
  have := isFiniteMeasure_of_forall_integrable_pow hν
  have hμ0' := ae_le_of_measure_Iio_eq_zero hμ0
  have hν0' := ae_le_of_measure_Iio_eq_zero hν0
  have hdet : μ.sqrtSymmetrization.IsMomentDeterminate :=
    isMomentDeterminate_of_tsum_eq_top
      (fun n ↦ Measure.integrable_pow_sqrtSymmetrization (hμ n))
      (by simpa only [Measure.integral_pow_two_mul_sqrtSymmetrization hμ0'] using h)
  have heq : ν.sqrtSymmetrization = μ.sqrtSymmetrization :=
    hdet.eq_of_forall_integral_pow_eq
      (fun n ↦ Measure.integrable_pow_sqrtSymmetrization (hν n)) fun n ↦ by
        rcases n.even_or_odd with hn | hn
        · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hn
          rw [Measure.integral_pow_two_mul_sqrtSymmetrization hν0',
            Measure.integral_pow_two_mul_sqrtSymmetrization hμ0', hmom]
        · simp only [Measure.integral_pow_sqrtSymmetrization, hn.neg_one_pow, add_neg_cancel,
            zero_div, zero_mul]
  rw [← ν.map_sq_sqrtSymmetrization hν0', heq, μ.map_sq_sqrtSymmetrization hμ0']

end TauCeti
