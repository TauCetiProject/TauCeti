/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.JFraction
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.Support.Bounded
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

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
  power series `Σ_j m_j w^j`. The first coefficient at which `B Σ_j m_j w^j` and `A` can differ is
  that of `w^(2n)`, where the difference is `h_n = ∫ p_n² dμ`. It is positive if the support has
  more than `n` points.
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

/-- The moment series of the Gauss rule with `n + 1` points, times the reversed orthogonal
polynomial, is `μ(ℝ)` times the reversed corecursive polynomial. -/
private theorem mk_sum_christoffelNumber_mul_reverse_monic {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    PowerSeries.mk (fun j ↦ ∑ i, christoffelNumber μ (n + 1) i * zeros μ (n + 1) i ^ j) *
        ((monic μ (n + 1)).reverse : PowerSeries ℝ) =
      ((C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) (n + 1)).reverse : ℝ[X]) :
        PowerSeries ℝ) := by
  set q : Fin (n + 1) → ℝ[X] := fun i ↦ monic μ (n + 1) /ₘ (X - C (zeros μ (n + 1) i)) with hq
  -- reversing `p_{n+1} = (X - x_i) q_i`
  have hrev (i : Fin (n + 1)) :
      (monic μ (n + 1)).reverse = (1 - C (zeros μ (n + 1) i) * X) * reflect n (q i) := by
    have hdeg : (q i).natDegree ≤ n := by
      simp [hq, natDegree_divByMonic _ (monic_X_sub_C _)]
    have hmul := reflect_mul _ _ (natDegree_X_sub_C_le (zeros μ (n + 1) i)) hdeg
    rw [mul_divByMonic_eq_iff_isRoot.2 (eval_monic_zeros_of_le_encard hint hn i),
      add_comm 1 n] at hmul
    rw [reverse, natDegree_monic, hmul]
    simp [reflect_sub]
  have hnum : C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) (n + 1)).reverse =
      ∑ i, C (christoffelNumber μ (n + 1) i) * reflect n (q i) := by
    rw [reverse, corecursive_succ_eq_monicThreeTerm, natDegree_monicThreeTerm,
      ← corecursive_succ_eq_monicThreeTerm, ← reflect_C_mul,
      ← sum_christoffelNumber_mul_divByMonic_of_le_encard hint hn, reflect_sum]
    simp only [reflect_C_mul, hq]
  have hmk : PowerSeries.mk (fun j ↦ ∑ i, christoffelNumber μ (n + 1) i * zeros μ (n + 1) i ^ j) =
      ∑ i, PowerSeries.C (christoffelNumber μ (n + 1) i) *
        PowerSeries.mk (fun j ↦ zeros μ (n + 1) i ^ j) := by
    ext j
    simp
  rw [hnum, hmk, Finset.sum_mul,
    ← Polynomial.coeToPowerSeries.ringHom_apply (φ := ∑ i, _), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrev i, Polynomial.coeToPowerSeries.ringHom_apply]
  push_cast
  linear_combination (PowerSeries.C (christoffelNumber μ (n + 1) i) *
    (reflect n (q i) : PowerSeries ℝ)) *
      powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (zeros μ (n + 1) i)

/-- The residual `B Σ_j m_j w^j - A`, for the reversed polynomials `B` of `p_{n+1}` and `A` of
`μ(ℝ) p_{n+1}^{(0)}`, is `B` times the series of the errors of the Gauss rule on the monomials. -/
private theorem moment_mul_reverse_monic_sub {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    PowerSeries.mk (fun j ↦ ∫ x, x ^ j ∂μ) * ((monic μ (n + 1)).reverse : PowerSeries ℝ) -
        ((C (μ.real Set.univ) * (corecursive (alpha μ) (beta μ) (n + 1)).reverse : ℝ[X]) :
          PowerSeries ℝ) =
      PowerSeries.mk (fun j ↦ (∫ x, x ^ j ∂μ) -
        ∑ i, christoffelNumber μ (n + 1) i * zeros μ (n + 1) i ^ j) *
          ((monic μ (n + 1)).reverse : PowerSeries ℝ) := by
  rw [← mk_sum_christoffelNumber_mul_reverse_monic hint hn, ← sub_mul]
  refine congrArg (· * _) ?_
  ext j
  simp

/-- The moments of degree less than `2n` of `μ` and of its `n`-point Gauss rule agree. -/
private theorem X_pow_dvd_mk_moment_sub {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    PowerSeries.X ^ (2 * n) ∣ PowerSeries.mk (fun j ↦ (∫ x, x ^ j ∂μ) -
      ∑ i, christoffelNumber μ n i * zeros μ n i ^ j) := by
  refine PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_
  have h := integral_eq_sum_christoffelNumber_of_le_encard hint hn (q := X ^ j) (by simpa)
  simpa [sub_eq_zero] using h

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
  refine PowerSeries.isBakerPade_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((reverse_natDegree_le _).trans ?_)
    rw [corecursive_succ_eq_monicThreeTerm, natDegree_monicThreeTerm]
  · exact (reverse_natDegree_le _).trans (natDegree_monic μ (n + 1)).le
  · rw [eval_zero_reverse, (monic_monic μ (n + 1)).leadingCoeff]
  · rw [← dvd_neg, neg_sub, moment_mul_reverse_monic_sub hint hn,
      show n + (n + 1) + 1 = 2 * (n + 1) by ring]
    exact (X_pow_dvd_mk_moment_sub hint hn).mul_right _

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
      rw [corecursive_succ_eq_monicThreeTerm, natDegree_monicThreeTerm]
      omega
  -- `h_n = ⟨p_n, X^n⟩`, by orthogonality
  have hX : pairing μ (monic μ n) (X ^ n) = normSq μ (monic μ) n := by
    rw [X_pow_eq_monic_add_sum μ n, pairing_add_right hint, pairing_sum_right hint,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [pairing_smul_right, pairing_monic_monic_eq_zero hint k.isLt, mul_zero],
      add_zero, normSq_def]
  rw [map_sub, Polynomial.coeff_coe, hA, sub_zero, ← hX,
    PowerSeries.coeff_mul_coe_eq_sum_coeffZ _
      ((reverse_natDegree_le _).trans (natDegree_monic μ n).le), ← Finset.sum_range_reflect]
  conv_rhs => rw [(monic μ n).as_sum_range_C_mul_X_pow, natDegree_monic, pairing_sum_left hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := Finset.mem_range_succ_iff.1 hk
  rw [show n + 1 - 1 - k = n - k by omega, coeff_reverse, natDegree_monic, revAt_le (n.sub_le k),
    Nat.sub_sub_self hk, show ((2 * n : ℕ) : ℤ) - (n - k : ℕ) = (k + n : ℕ) by omega,
    PowerSeries.coeffZ_natCast, PowerSeries.coeff_mk, pairing_C_mul_left, mul_comm]
  simp [pairing_def, pow_add]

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
    measure_mono_null (t := μ.supportᶜ) (fun x hx hxs ↦ hzs ⟨x, hxs, hx⟩)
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
