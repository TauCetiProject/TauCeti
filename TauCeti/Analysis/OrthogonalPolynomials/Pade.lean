/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.JFraction
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.Support.Bounded
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Pade

/-!
# The convergents of the J-fraction as Padé approximants

Let `μ` be a measure on `ℝ` with finite moments `m_j = ∫ x^j dμ`, whose support has at least `n`
points, with monic orthogonal polynomials `p_n = monic μ n`. For large `z` the Stieltjes transform
`∫ (z - x)⁻¹ dμ(x)` has the expansion `Σ_j m_j z^(-j-1)`. The `n`-th convergent `μ(ℝ) F_n(z)` of the
J-fraction of `μ` is the Stieltjes transform of the `n`-point Gauss rule, which has the same moments
of degree less than `2n`. So the two expansions agree through the power `z^(-2n)`: the convergent
is the Padé approximant of type `[n - 1/n]` at infinity. This file proves that in three forms.

* **Formal.** In the variable `w = 1/z` the expansion is `w Σ_j m_j w^j`, and the convergent is
  `w A(w) / B(w)`, where `B` is the reversed polynomial of `p_n` and `A` is `μ(ℝ)` times that of the
  corecursive polynomial `p_n^{(0)}`. The pair `(A, B)` is the Baker approximant `[n - 1/n]` of the
  power series `Σ_j m_j w^j`. This is the case of the moment functional of `μ` in the algebraic
  statement `Polynomial.isBakerPade_reverse_monicThreeTerm`. The first coefficient at which
  `B Σ_j m_j w^j` and `A` can differ is that of `w^(2n)`, where the difference is
  `h_n = ∫ p_n² dμ`. It is positive if the support has more than `n` points.
* **Exact.** The error at `z` is `∫ (z - x)⁻¹ (p_n(x) / p_n(z))² dμ(x)`.
* **Asymptotic.** If the support is bounded, `z^(2n+1)` times the error tends to `h_n` as `z → ∞`.

## Main results

* `TauCeti.OrthogonalPolynomials.convs_jFraction_eq_inv_mul_aeval_reverse_div_of_le_encard`: the
  convergent in the variable `w = 1/z`.
* `TauCeti.OrthogonalPolynomials.isBakerPade_moment_of_le_encard`: the Baker approximant
  `[n/n + 1]` of the moment series.
* `TauCeti.OrthogonalPolynomials.coeff_moment_mul_reverse_monic_sub`: the first free coefficient of
  its residual.
* `TauCeti.OrthogonalPolynomials.integral_inv_sub_sub_convs_of_le_encard`: the exact error of the
  convergent.
* `TauCeti.OrthogonalPolynomials.tendsto_pow_mul_integral_inv_sub_sub_convs_of_le_encard`: its
  leading term at infinity.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., Cambridge University Press, 1996,
  Chapter 5.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.47, p. 23.
-/

public section

open MeasureTheory Polynomial Filter Topology Bornology

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-! ### The formal Padé property -/

/-- **The convergents of the J-fraction in the variable `1/z`.** If `μ` has finite moments and at
least `n` points in its support, then at every nonzero point `z` of a field containing `ℝ` the
`n`-th convergent of the J-fraction of `μ` is `w A(w) / B(w)` with `w = z⁻¹`, for the reversed
polynomials `A` of the corecursive polynomial `p_n^{(0)}` and `B` of `monic μ n`. This is
`TauCeti.convs_jFraction_eq_inv_mul_eval_reverse_div` for the recurrence coefficients of `μ`. -/
theorem convs_jFraction_eq_inv_mul_aeval_reverse_div_of_le_encard {K : Type*} [Field K]
    [Algebra ℝ K] {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {z : K} (hz : z ≠ 0) :
    (jFraction (fun k ↦ algebraMap ℝ K (alpha μ k)) (fun k ↦ algebraMap ℝ K (beta μ k)) z).convs n =
      z⁻¹ * (aeval z⁻¹ (corecursive (alpha μ) (beta μ) n).reverse /
        aeval z⁻¹ (monic μ n).reverse) := by
  have hrev (p : ℝ[X]) : aeval z⁻¹ p.reverse = (p.map (algebraMap ℝ K)).reverse.eval z⁻¹ := by
    rw [reverse_map_of_natDegree_eq _ (natDegree_map _), eval_map_algebraMap]
  rw [convs_jFraction_eq_inv_mul_eval_reverse_div _ _ hz, hrev, hrev, map_corecursive,
    monic_eq_monicThreeTerm_of_le_encard hint hn, map_monicThreeTerm]
  simp only [Function.comp_def]

/-- **The convergents of the J-fraction are Padé approximants.** Let `μ` have finite moments
`m_j = ∫ x^j dμ` and at least `n + 1` points in its support. The reversed polynomials `A` of
`μ(ℝ) p_{n+1}^{(0)}` and `B` of `p_{n+1} = monic μ (n + 1)` form the Baker approximant `[n/n + 1]`
of the moment series `Σ_j m_j w^j`: `B(0) = 1`, `deg A ≤ n`, `deg B ≤ n + 1` and
`A - B Σ_j m_j w^j = O(w^(2n+2))`. By `convs_jFraction_eq_inv_mul_aeval_reverse_div_of_le_encard`,
`w A(w) / B(w)` at `w = 1/z` is `μ(ℝ)` times the `(n + 1)`-st convergent at `z` of the J-fraction of
`μ`. -/
theorem isBakerPade_moment_of_le_encard {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    PowerSeries.IsBakerPade (PowerSeries.mk fun j ↦ ∫ x, x ^ j ∂μ) n (n + 1)
      (C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) (n + 1)).reverse)
      (monic μ (n + 1)).reverse := by
  have hmon {j : ℕ} (hj : j ≤ n + 1) : monicThreeTerm (alpha μ) (beta μ) j = monic μ j :=
    (monic_eq_monicThreeTerm_of_le_encard hint ((Nat.cast_le.2 hj).trans hn)).symm
  have h := isBakerPade_reverse_monicThreeTerm (α := alpha μ) (β := beta μ) (n := n)
    (rieszFunctional (ProbabilityTheory.moment id · μ)) (fun j hj hjn ↦ ?_) fun k hk ↦ ?_
  · simpa [hmon le_rfl, ProbabilityTheory.moment_def] using h
  · rw [hmon (by omega), ← mul_one (monic μ j), ← pairing_eq_rieszFunctional_moment hint,
      pairing_monic_eq_zero hint (by simpa using hj)]
  · rw [hmon le_rfl, mul_comm, ← pairing_eq_rieszFunctional_moment hint,
      pairing_monic_X_pow_eq_zero hint (by omega)]

/-- **The order of contact of the convergent is exact.** Let `μ` have finite moments
`m_j = ∫ x^j dμ`. For the reversed polynomials `B` of `p_n = monic μ n` and `A` of `μ(ℝ) p_n^{(0)}`,
the coefficient of `w^(2n)` in the residual `B Σ_j m_j w^j - A` is the squared norm `h_n` of `p_n`.
For the Baker approximant `[n - 1/n]` of `isBakerPade_moment_of_le_encard` this is the first
coefficient that `PowerSeries.IsBakerPade` leaves free. By `normSq_monic_pos_iff` it is positive if
and only if the support of `μ` has more than `n` points. -/
theorem coeff_moment_mul_reverse_monic_sub (n : ℕ) :
    PowerSeries.coeff (2 * n) (PowerSeries.mk (fun j ↦ ∫ x, x ^ j ∂μ) *
        ((monic μ n).reverse : PowerSeries ℝ) -
      ((C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) n).reverse : ℝ[X]) :
        PowerSeries ℝ)) = normSq μ (monic μ) n := by
  -- the numerator has degree less than `2n`
  have hA : (C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) n).reverse).coeff (2 * n) =
      0 := by
    rcases n with _ | n
    · simp
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt ?_)
      refine (reverse_natDegree_le _).trans_lt ?_
      rw [natDegree_corecursive_succ]
      omega
  -- `h_n = ⟨p_n, X^n⟩`, by orthogonality
  have hX : pairing μ (monic μ n) (X ^ n) = normSq μ (monic μ) n := by
    rw [X_pow_eq_monic_add_sum μ n, pairing_add_right hint, pairing_sum_right hint,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [pairing_smul_right, pairing_monic_monic_eq_zero hint k.isLt, mul_zero],
      add_zero, normSq_def]
  -- the coefficient of `w^(2n)` in `B Σ_j m_j w^j` is `∫ x^n p_n dμ`
  have h := coeff_mk_mul_reverse (rieszFunctional (ProbabilityTheory.moment id · μ)) X (monic μ n) n
  rw [natDegree_monic, aeval_X_left_apply, mul_comm (X ^ n),
    ← pairing_eq_rieszFunctional_moment hint, hX, ← two_mul] at h
  rw [map_sub, Polynomial.coeff_coe, hA, sub_zero, ← h]
  simp [ProbabilityTheory.moment_def]

/-! ### The error of the convergents -/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The error of a convergent of the J-fraction.** Let `μ` have finite moments and at least `n`
points in its support, and let the real or complex number `z` be neither an atom of `μ` nor a zero
of `p_n = monic μ n`. If `(z - x)⁻¹` is integrable, the Stieltjes transform of `μ` differs at `z`
from `μ(ℝ)` times the `n`-th convergent of the J-fraction of `μ` by
`∫ (z - x)⁻¹ (p_n(x) / p_n(z))² dμ(x)`. -/
theorem integral_inv_sub_sub_convs_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {z : 𝕜}
    (hμz : μ {x : ℝ | (x : 𝕜) = z} = 0) (hi : Integrable (fun x : ℝ ↦ (z - (x : 𝕜))⁻¹) μ)
    (hz : aeval z (monic μ n) ≠ 0) :
    (∫ x : ℝ, (z - (x : 𝕜))⁻¹ ∂μ) - (μ.real Set.univ : 𝕜) *
        (jFraction (fun k ↦ (alpha μ k : 𝕜)) (fun k ↦ (beta μ k : 𝕜)) z).convs n =
      ∫ x : ℝ, (z - (x : 𝕜))⁻¹ *
        ((((monic μ n).eval x : ℝ) : 𝕜) / aeval z (monic μ n)) ^ 2 ∂μ := by
  have hneg (x : ℝ) : (z - (x : 𝕜))⁻¹ = -((x : 𝕜) - z)⁻¹ := by rw [← inv_neg, neg_sub]
  simp only [hneg] at hi ⊢
  have h := integral_inv_sub_sub_sum_christoffelNumber_div_of_le_encard hint hn hμz
    (by simpa using hi.neg) hz
  have hconv := sum_christoffelNumber_div_eq_convs_of_le_encard hint hn hz
  simp only [RCLike.algebraMap_eq_ofReal] at hconv
  simp only [neg_mul, integral_neg]
  rw [← hconv, ← h, neg_sub', ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← div_neg, neg_sub]

/-- **The leading term of the error of a convergent at infinity.** If `μ` has finite moments,
bounded support and at least `n` points in its support, then `z^(2n+1)` times the difference between
the Stieltjes transform `∫ (z - x)⁻¹ dμ(x)` and `μ(ℝ)` times the `n`-th convergent of the J-fraction
of `μ` tends, as `z → ∞` in `ℝ` or `ℂ`, to the squared norm `h_n = ∫ p_n² dμ` of `p_n = monic μ n`.
In the expansion in powers of `1/z` the difference has no term in `z^(-j-1)` for `j < 2n`. -/
theorem tendsto_pow_mul_integral_inv_sub_sub_convs_of_le_encard (hs : IsBounded μ.support) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    Tendsto (fun z : 𝕜 ↦ z ^ (2 * n + 1) * ((∫ x : ℝ, (z - (x : 𝕜))⁻¹ ∂μ) - (μ.real Set.univ : 𝕜) *
        (jFraction (fun k ↦ (alpha μ k : 𝕜)) (fun k ↦ (beta μ k : 𝕜)) z).convs n))
      (cobounded 𝕜) (𝓝 (normSq μ (monic μ) n : 𝕜)) := by
  obtain ⟨R, hR⟩ := Measure.exists_ae_norm_le_of_isBounded_support hs
  simp only [Real.norm_eq_abs] at hR
  have hsupp : μ.support ⊆ {x | |x| ≤ R} :=
    Measure.support_subset_of_isClosed (isClosed_le continuous_abs continuous_const) hR
  have hfin : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_of_forall_integrable_pow (g := id) hint
  -- `z^n / p_n(z) → 1`
  have hp : Tendsto (fun z : 𝕜 ↦ aeval z (monic μ n) / z ^ n) (cobounded 𝕜) (𝓝 1) := by
    simpa [natDegree_map, eval_map_algebraMap, (monic_monic μ n).leadingCoeff] using
      ((monic μ n).map (algebraMap ℝ 𝕜)).tendsto_eval_div_pow_natDegree_cobounded
  -- `z ∫ (z - x)⁻¹ p_n(x)² dμ → ∫ p_n² dμ`
  have hlim := tendsto_mul_integral_inv_sub_mul_cobounded hR
    fun x ↦ (((monic μ n).eval x ^ 2 : ℝ) : 𝕜)
  rw [integral_ofReal, show ∫ x, (monic μ n).eval x ^ 2 ∂μ = normSq μ (monic μ) n by
    simp [normSq_def, pairing_def, sq]] at hlim
  have hprod := ((hp.inv₀ one_ne_zero).pow 2).mul hlim
  rw [inv_one, one_pow, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R,
    hp.eventually_ne one_ne_zero, eventually_ne_cobounded (0 : 𝕜)] with z hz hpz _hz0
  have hpz' : aeval z (monic μ n) ≠ 0 := fun h ↦ hpz (by rw [h, zero_div])
  have hzs : z ∉ algebraMap ℝ 𝕜 '' μ.support := by
    rintro ⟨x, hx, rfl⟩
    rw [norm_algebraMap', Real.norm_eq_abs] at hz
    exact hz.not_ge (hsupp hx)
  have hμz : μ {x : ℝ | (x : 𝕜) = z} = 0 :=
    measure_mono_null (t := μ.supportᶜ)
      (fun x hx hxs ↦ hzs ⟨x, hxs, by rwa [RCLike.algebraMap_eq_ofReal]⟩)
      Measure.measure_compl_support
  have hi : Integrable (fun x : ℝ ↦ (z - (x : 𝕜))⁻¹) μ :=
    (integrable_resolvent hzs).neg.congr <| .of_forall fun x ↦ by
      simp [resolvent, Ring.inverse_eq_inv', ← inv_neg]
  rw [integral_inv_sub_sub_convs_of_le_encard hint hn hμz hi hpz', ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.ofReal_pow]
  field_simp
  ring

end TauCeti.OrthogonalPolynomials
