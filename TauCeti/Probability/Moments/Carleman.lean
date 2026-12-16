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
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.IteratedDeriv
import TauCeti.Probability.Moments.LogConvex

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
from the Hamburger form for the image of `μ` under `x ↦ ±√x`, with equal weights.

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

/-- A measure with finite moments is finite: the moment of order `0` is the total mass. -/
private theorem isFiniteMeasure_of_integrable_pow
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hμ 0)

/-! ### The Hamburger form -/

/-- The moments of even order of `μ` are its absolute moments. -/
private theorem integral_abs_pow_two_mul (μ : Measure ℝ) (n : ℕ) :
    ∫ x, |x| ^ (2 * n) ∂μ = ∫ x, x ^ (2 * n) ∂μ := by
  simp only [(even_two_mul n).pow_abs]

/-- Two measures with the same finite moments have the same characteristic function when those
moments satisfy Carleman's condition. -/
private theorem charFun_eq_of_tsum_eq_top (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∑' n : ℕ, ENNReal.ofReal (∫ x, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 / (2 * (n + 1) : ℝ))) = ∞)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : charFun ν = charFun μ := by
  have := isFiniteMeasure_of_integrable_pow hμ
  have := isFiniteMeasure_of_integrable_pow hν
  have hLp {η : Measure ℝ} (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) :
      MemLp id n η := by
    have h : MemLp (fun x : ℝ ↦ x) n η := by
      simpa using memLp_pow_of_forall_integrable_pow (fun x _ _ ↦ norm_pow x _)
        (ENNReal.natCast_ne_top n) hη 1
    exact h
  have habs {η : Measure ℝ} (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) :
      Integrable (fun x : ℝ ↦ |x| ^ n) η := by simpa using (hη n).norm
  have hsmooth {η : Measure ℝ} [IsFiniteMeasure η]
      (hη : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) η) (n : ℕ) (t : ℝ) :
      HasDerivAt (iteratedDeriv n (charFun η)) (iteratedDeriv (n + 1) (charFun η) t) t :=
    (contDiff_charFun (hLp hη (n + 1))).hasDerivAt_iteratedDeriv
      (by exact_mod_cast n.lt_succ_self) t
  have hadd (n : ℕ) : ∫ x, |x| ^ n ∂(ν + μ) = ∫ x, |x| ^ n ∂ν + ∫ x, |x| ^ n ∂μ :=
    integral_add_measure (habs hν n) (habs hμ n)
  have hzero := eqOn_zero_of_tsum_rpow_eq_top_of_hasDerivWithinAt (s := univ) (a := 0) (C := 2)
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
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, hadd, integral_abs_pow_two_mul,
      integral_abs_pow_two_mul, hmom, add_self_div_two]
    congr 2
    push_cast
    rw [one_div]
    ring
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
    have := isFiniteMeasure_of_integrable_pow hμ
    have := isFiniteMeasure_of_integrable_pow hν
    exact Measure.ext_of_charFun (charFun_eq_of_tsum_eq_top hμ hν h hmom)

/-! ### The Stieltjes form -/

/-- The image of `μ` under `x ↦ ±√x`, with equal weights. -/
private noncomputable def sqrtSymmetrization (μ : Measure ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (μ.map Real.sqrt + μ.map fun x ↦ -√x)

/-- The powers of `±√x` are integrable when those of `x` are. -/
private theorem integrable_mul_sqrt_pow (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    {ε : ℝ} (hε : |ε| = 1) (n : ℕ) : Integrable (fun x ↦ (ε * √x) ^ n) μ := by
  refine ((hμ 0).norm.add (hμ n).norm).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ √x := Real.sqrt_nonneg x
  simp only [norm_pow, norm_mul, Real.norm_eq_abs, hε, one_mul, abs_of_nonneg h0, pow_zero,
    Pi.add_apply]
  rcases le_total √x 1 with h1 | h1
  · rw [abs_one]
    exact (pow_le_one₀ h0 h1).trans (le_add_of_nonneg_right (by positivity))
  · have hx : √x ≤ |x| := by
      nlinarith [Real.sq_sqrt (Real.sqrt_pos.1 (one_pos.trans_le h1)).le, le_abs_self x]
    exact (pow_le_pow_left₀ h0 hx n).trans (le_add_of_nonneg_left (abs_nonneg 1))

/-- The symmetrization has finite moments. -/
private theorem integrable_pow_sqrtSymmetrization
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (sqrtSymmetrization μ) := by
  refine Integrable.smul_measure (.add_measure ?_ ?_) (by simp)
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using integrable_mul_sqrt_pow hμ abs_one n
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using integrable_mul_sqrt_pow (ε := -1) hμ (by simp) n

/-- The moments of the symmetrization, in terms of those of `√x`. -/
private theorem integral_pow_sqrtSymmetrization
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) (n : ℕ) :
    ∫ x, x ^ n ∂(sqrtSymmetrization μ) = (1 + (-1) ^ n) / 2 * ∫ x, √x ^ n ∂μ := by
  have h := integrable_pow_sqrtSymmetrization hμ n
  rw [sqrtSymmetrization, integrable_smul_measure (by simp) (by simp),
    integrable_add_measure] at h
  rw [sqrtSymmetrization, integral_smul_measure, integral_add_measure h.1 h.2,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [neg_pow √_ n, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- The moments of even order of the symmetrization of a measure on `[0, ∞)` are its moments. -/
private theorem integral_pow_two_mul_sqrtSymmetrization (hμ0 : μ (Iio 0) = 0)
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂(sqrtSymmetrization μ) = ∫ x, x ^ n ∂μ := by
  rw [integral_pow_sqrtSymmetrization hμ, (even_two_mul n).neg_one_pow, one_add_one_eq_two,
    div_self two_ne_zero, one_mul]
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Iio] using hμ0
  exact integral_congr_ae (hae.mono fun x hx ↦ by simp only [pow_mul, Real.sq_sqrt hx])

/-- A measure on `[0, ∞)` is the image of its symmetrization under `x ↦ x ^ 2`. -/
private theorem map_sq_sqrtSymmetrization (hμ0 : μ (Iio 0) = 0) :
    (sqrtSymmetrization μ).map (fun x ↦ x ^ 2) = μ := by
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Iio] using hμ0
  have hmap {g : ℝ → ℝ} (hg : Measurable g) (h : ∀ x, g x ^ 2 = √x ^ 2) :
      (μ.map g).map (fun x ↦ x ^ 2) = μ := by
    rw [Measure.map_map (by fun_prop) hg]
    refine (Measure.map_congr (hae.mono fun x hx ↦ ?_)).trans Measure.map_id
    simp only [Function.comp_apply, h, Real.sq_sqrt hx, id]
  rw [sqrtSymmetrization, Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
    hmap (by fun_prop) fun x ↦ rfl, hmap (by fun_prop) fun x ↦ neg_sq _, ← two_smul ℝ≥0∞ μ,
    smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

/-- **Carleman's criterion for the Stieltjes moment problem.** If `μ` is a measure on `ℝ` carried
by `[0, ∞)`, with finite moments `s n = ∫ x ^ n ∂μ`, and `∑_{n ≥ 1} s n ^ (-1 / (2 n)) = ∞`, then
`μ` is the only measure carried by `[0, ∞)` with these moments. The sum is taken in `ℝ≥0∞`, so
that a vanishing moment, as for `μ = 0` or the Dirac measure at `0`, contributes the term `∞`. -/
theorem eq_of_tsum_eq_top_stieltjes (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∑' n : ℕ, ENNReal.ofReal (∫ x, x ^ (n + 1) ∂μ) ^ (-(1 / (2 * (n + 1) : ℝ))) = ∞)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : ν = μ := by
  have hdet : (sqrtSymmetrization μ).IsMomentDeterminate :=
    isMomentDeterminate_of_tsum_eq_top (integrable_pow_sqrtSymmetrization hμ)
      (by simpa only [integral_pow_two_mul_sqrtSymmetrization hμ0 hμ] using h)
  have heq : sqrtSymmetrization ν = sqrtSymmetrization μ :=
    hdet.eq_of_forall_integral_pow_eq (integrable_pow_sqrtSymmetrization hν) fun n ↦ by
      rcases n.even_or_odd with hn | hn
      · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hn
        rw [integral_pow_two_mul_sqrtSymmetrization hν0 hν,
          integral_pow_two_mul_sqrtSymmetrization hμ0 hμ, hmom]
      · simp only [integral_pow_sqrtSymmetrization hν, integral_pow_sqrtSymmetrization hμ,
          hn.neg_one_pow, add_neg_cancel, zero_div, zero_mul]
  rw [← map_sq_sqrtSymmetrization hν0, heq, map_sq_sqrtSymmetrization hμ0]

end TauCeti
