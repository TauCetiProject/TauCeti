/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Pade.Baker

/-!
# Stieltjes series and their Padé approximants

Let `μ` be a measure on `[0, ∞)`, given as a measure on `ℝ` for which almost every point is
nonnegative. Its *Stieltjes function* and its *Stieltjes series* are

`f(z) = ∫ dμ(u) / (1 + z u)` and `∑ⱼ (-1)ʲ μⱼ zʲ`, where `μⱼ = ∫ uʲ dμ(u)`.

If `μ` is finite, then `f` is analytic on the plane cut along `(-∞, 0]`. The series need not
converge, but its sections approximate `f` with an explicit remainder,

`f(z) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`.

If `μ` has finite moments, then the Baker approximant `[L/M]` of the series exists whenever
`M ≤ L + 1`. Its Hankel determinant is, up to sign, the Hankel determinant of size `M` of the
moments of the measure `u^(L + 1 - M) dμ(u)`. This is positive if the support of that measure has at
least `M` points, in particular if the support of `μ` is infinite. Otherwise `f` is a rational
function, and it is its own approximant.

The kernel `1 / (1 + z u)` is that of Baker and Graves-Morris. The functions of
`TauCeti.IsStieltjesFunction` are defined on `(0, ∞)` with the kernel `1 / (w + u)`; the two are
related by `w = 1 / z` (`stieltjesFun_eq_inv_mul_integral`). Neither is related to Mathlib's
`StieltjesFunction`, a right-continuous monotone function.

## Main definitions

* `TauCeti.OrthogonalPolynomials.stieltjesFun`: the Stieltjes function of a measure.
* `TauCeti.OrthogonalPolynomials.stieltjesSeries`: the Stieltjes series of a measure.

## Main results

* `TauCeti.OrthogonalPolynomials.analyticOnNhd_slitPlane_stieltjesFun`: the Stieltjes function of a
  finite measure is analytic off the cut.
* `TauCeti.OrthogonalPolynomials.stieltjesFun_eq_sum_add`: the expansion with its remainder.
* `TauCeti.OrthogonalPolynomials.analyticOnNhd_stieltjesFun`: both, for an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.det_padeHankel_stieltjesSeries`: the Hankel determinants of the
  series in terms of the moments.
* `TauCeti.OrthogonalPolynomials.hankelDet_shifted_moment_pos_iff`: when the Hankel determinants of
  the shifted moments are positive.
* `TauCeti.OrthogonalPolynomials.exists_isBakerPade_of_stieltjes`: existence of the Baker
  approximants.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §5.1, (1.1)–(1.2),
  p. 193, and Theorem 5.1.2, Corollary 1, p. 199.
-/

public section

open Complex MeasureTheory Polynomial
open scoped NNReal

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {z : ℂ}

/-- The *Stieltjes function* `z ↦ ∫ dμ(u) / (1 + z u)` of a measure `μ`, meant for measures on
`[0, ∞)`. -/
noncomputable def stieltjesFun (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ u, (1 + z * u)⁻¹ ∂μ

/-- The *Stieltjes series* `∑ⱼ (-1)ʲ μⱼ Xʲ` of a measure `μ`, where `μⱼ = ∫ uʲ dμ(u)` are the
moments of `μ`. -/
noncomputable def stieltjesSeries (μ : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j ↦ (-1) ^ j * ∫ u, u ^ j ∂μ

/-- The defining formula of the Stieltjes function. -/
theorem stieltjesFun_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesFun μ z = ∫ u, (1 + z * u)⁻¹ ∂μ := (rfl)

/-- The coefficients of the Stieltjes series. -/
@[simp]
theorem coeff_stieltjesSeries (μ : Measure ℝ) (j : ℕ) :
    PowerSeries.coeff j (stieltjesSeries μ) = (-1) ^ j * ∫ u, u ^ j ∂μ :=
  PowerSeries.coeff_mk _ _

/-- The constant coefficient of the Stieltjes series is the total mass. -/
@[simp]
theorem constantCoeff_stieltjesSeries (μ : Measure ℝ) :
    PowerSeries.constantCoeff (stieltjesSeries μ) = μ.real Set.univ := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The value of the Stieltjes function at `0` is the total mass. -/
@[simp]
theorem stieltjesFun_zero (μ : Measure ℝ) : stieltjesFun μ 0 = μ.real Set.univ := by
  simp [stieltjesFun_def]

/-! ## Analyticity and the remainder -/

private theorem inv_one_add_mul_eq (hz : z ≠ 0) (u : ℂ) :
    (1 + z * u)⁻¹ = z⁻¹ * (z⁻¹ + u)⁻¹ := by
  rw [← mul_inv, mul_add, mul_inv_cancel₀ hz]

/-- The Stieltjes function in terms of the kernel `1 / (w + u)`, at `w = 1 / z`. -/
theorem stieltjesFun_eq_inv_mul_integral (μ : Measure ℝ) (hz : z ≠ 0) :
    stieltjesFun μ z = z⁻¹ * ∫ u, (z⁻¹ + (u : ℂ))⁻¹ ∂μ := by
  simp only [stieltjesFun_def, inv_one_add_mul_eq hz, integral_const_mul]

/-- **The Stieltjes function is analytic off the cut.** For a finite measure `μ` on `[0, ∞)`, the
Stieltjes function is analytic on the complement of `(-∞, 0]`. -/
theorem analyticOnNhd_slitPlane_stieltjesFun [IsFiniteMeasure μ] (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
    AnalyticOnNhd ℂ (stieltjesFun μ) slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
  -- Transport the integral to `ℝ≥0`, where the kernel `1 / (w + x)` is known to be holomorphic.
  have hmap (w : ℂ) : ∫ x : ℝ≥0, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ.map Real.toNNReal =
      ∫ u, (w + (u : ℂ))⁻¹ ∂μ := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with u hu using by rw [Real.coe_toNNReal u hu]
  have hd := hasDerivAt_integral_inv_add (integrable_stieltjesWeight (μ.map Real.toNNReal))
    (inv_mem_slitPlane_iff.2 hz)
  simp only [hmap] at hd
  have hz0 := slitPlane_ne_zero hz
  have hinv := (hasDerivAt_inv hz0).differentiableAt
  refine ((hinv.mul (hd.differentiableAt.comp z hinv)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using stieltjesFun_eq_inv_mul_integral μ hw

/-- Off the cut, a function integrable against a measure on `[0, ∞)` stays integrable when divided
by `1 + z u`. -/
theorem integrable_mul_inv_one_add_mul (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (hz : z ∈ slitPlane) {g : ℝ → ℂ}
    (hg : Integrable g μ) : Integrable (fun u ↦ g u * (1 + z * u)⁻¹) μ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_inv_ofReal_add_le (inv_mem_slitPlane_iff.2 hz)
  refine hg.mul_bdd (c := ‖z⁻¹‖ * C) (by fun_prop) ?_
  filter_upwards [hpos] with u hu
  rw [inv_one_add_mul_eq (slitPlane_ne_zero hz), norm_mul, add_comm z⁻¹]
  gcongr
  exact (hbound u hu).trans (mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ (by linarith)))

/-- **The Stieltjes series with its remainder.** If `μ` is a measure on `[0, ∞)` with finite moments
of the orders `j < N` and `z` is not in `(-∞, 0]`, then
`∫ dμ(u) / (1 + z u) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`. -/
theorem stieltjesFun_eq_sum_add (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (hz : z ∈ slitPlane) {N : ℕ}
    (hint : ∀ j < N, Integrable (fun u : ℝ ↦ u ^ j) μ) :
    stieltjesFun μ z = ∑ j ∈ Finset.range N, (-z) ^ j * ((∫ u, u ^ j ∂μ : ℝ) : ℂ) +
      (-z) ^ N * ∫ u, (u : ℂ) ^ N * (1 + z * u)⁻¹ ∂μ := by
  induction N with
  | zero => simp [stieltjesFun_def]
  | succ N ih =>
    have hN : Integrable (fun u : ℝ ↦ (u : ℂ) ^ N) μ := by
      simpa using (hint N N.lt_succ_self).ofReal (𝕜 := ℂ)
    have hstep : ∫ u, (u : ℂ) ^ N * (1 + z * u)⁻¹ ∂μ =
        ((∫ u, u ^ N ∂μ : ℝ) : ℂ) + -z * ∫ u, (u : ℂ) ^ (N + 1) * (1 + z * u)⁻¹ ∂μ := by
      rw [← sub_eq_iff_eq_add', ← integral_complex_ofReal, ← integral_const_mul]
      simp only [ofReal_pow]
      rw [← integral_sub (integrable_mul_inv_one_add_mul hpos hz hN) hN]
      refine integral_congr_ae ?_
      filter_upwards [hpos] with u hu
      have hne : 1 + z * u ≠ 0 := by
        have hz0 := slitPlane_ne_zero hz
        have h := slitPlane_ne_zero (ofReal_add_mem_slitPlane (inv_mem_slitPlane_iff.2 hz) hu)
        rwa [← mul_ne_zero_iff_left hz0, mul_add, mul_inv_cancel₀ hz0, add_comm] at h
      field_simp
      ring
    rw [ih fun j hj ↦ hint j (hj.trans N.lt_succ_self), hstep, Finset.sum_range_succ]
    ring

/-- **Stieltjes functions of orthogonality measures.** For an orthogonality measure `μ` on
`[0, ∞)`, the Stieltjes function is analytic off `(-∞, 0]`, and there it equals each section of the
Stieltjes series plus the remainder `(-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`. -/
theorem analyticOnNhd_stieltjesFun (hμ : IsOrthogonalityMeasure μ) (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
    AnalyticOnNhd ℂ (stieltjesFun μ) slitPlane ∧
      ∀ z ∈ slitPlane, ∀ N : ℕ, stieltjesFun μ z =
        ∑ j ∈ Finset.range N, (-z) ^ j * ((∫ u, u ^ j ∂μ : ℝ) : ℂ) +
          (-z) ^ N * ∫ u, (u : ℂ) ^ N * (1 + z * u)⁻¹ ∂μ := by
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hμ.integrable_pow 0)
  exact ⟨analyticOnNhd_slitPlane_stieltjesFun hpos,
    fun _ hz _ ↦ stieltjesFun_eq_sum_add hpos hz fun j _ ↦ hμ.integrable_pow j⟩

/-! ## Existence of the Baker approximants -/

/-- **The Hankel determinants of a Stieltjes series.** For `M ≤ L + 1`, the Hankel determinant of
type `(L, M)` of the Stieltjes series of `μ` is, up to the sign `(-1)^((L + 1 - M) M)`, the Hankel
determinant of the moments `∫ u^(L + 1 - M + k) dμ(u)`. -/
theorem det_padeHankel_stieltjesSeries (μ : Measure ℝ) {L M : ℕ} (hLM : M ≤ L + 1) :
    (PowerSeries.padeHankel (stieltjesSeries μ) L M).det =
      (-1) ^ ((L + 1 - M) * M) * hankelDet (fun k ↦ ∫ u, u ^ (L + 1 - M + k) ∂μ) M := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLM
  have hd' : L + 1 - M = d := by omega
  -- The signs `(-1)^(d + i + j)` factor into a scalar, a row and a column scaling.
  have h : PowerSeries.padeHankel (stieltjesSeries μ) L M = ((-1 : ℝ) ^ d) •
      (Matrix.diagonal (fun i : Fin M ↦ (-1 : ℝ) ^ (i : ℕ)) *
        hankelMatrix (fun k ↦ ∫ u, u ^ (d + k) ∂μ) M *
          Matrix.diagonal fun i : Fin M ↦ (-1 : ℝ) ^ (i : ℕ)) := by
    ext i j
    have hk : (L : ℤ) - M + i + j + 1 = ((d + (i + j) : ℕ) : ℤ) := by push_cast; omega
    rw [PowerSeries.padeHankel_apply, hk, PowerSeries.coeffZ_natCast, coeff_stieltjesSeries,
      Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hankelMatrix_apply, smul_eq_mul]
    ring
  have hsq : (∏ i : Fin M, (-1 : ℝ) ^ (i : ℕ)) * ∏ i : Fin M, (-1 : ℝ) ^ (i : ℕ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← mul_pow]; norm_num
  rw [h, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_hankelMatrix,
    Fintype.card_fin, ← pow_mul, hd', mul_right_comm, hsq, one_mul]

/-- The moments of `u^d dμ(u)` are the shifted moments of `μ`. -/
private theorem moment_withDensity_pow (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (d k : ℕ) :
    ProbabilityTheory.moment id k (μ.withDensity fun u ↦ ENNReal.ofReal (u ^ d)) =
      ∫ u, u ^ (d + k) ∂μ := by
  simp only [ProbabilityTheory.moment_def, Pi.pow_apply, id_eq]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae ?_
  filter_upwards [hpos] with u hu
  rw [ENNReal.toReal_ofReal (pow_nonneg hu d), smul_eq_mul, pow_add]

/-- For a measure `μ` on `[0, ∞)` with finite moments, the Hankel determinant of size `n` of the
shifted moments `∫ u^(d + k) dμ(u)` is positive if and only if the support of the measure
`u^d dμ(u)` has at least `n` points. -/
theorem hankelDet_shifted_moment_pos_iff (hint : ∀ n : ℕ, Integrable (fun u : ℝ ↦ u ^ n) μ)
    (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (d : ℕ) {n : ℕ} :
    0 < hankelDet (fun k ↦ ∫ u, u ^ (d + k) ∂μ) n ↔
      (n : ℕ∞) ≤ (μ.withDensity fun u ↦ ENNReal.ofReal (u ^ d)).support.encard := by
  rw [← hankelDet_moment_pos_iff fun k ↦ ?_]
  · simp only [moment_withDensity_pow hpos]
  · rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    refine (hint (d + k)).congr ?_
    filter_upwards [hpos] with u hu
    rw [ENNReal.toReal_ofReal (pow_nonneg hu d), smul_eq_mul, pow_add]

/-- For a finite measure on `[0, ∞)` carried by a finite set `T`, the Stieltjes function is a
rational function. It is the Baker approximant `[L/M]` when `T` has at most `min L M` nonzero
points. -/
private theorem exists_isBakerPade_of_ae_mem_finset [IsFiniteMeasure μ] {T : Finset ℝ}
    (hT : ∀ᵐ u ∂μ, u ∈ T) {L M : ℕ} (hL : (T.erase 0).card ≤ L) (hM : (T.erase 0).card ≤ M) :
    ∃ A B : ℝ[X], PowerSeries.IsBakerPade (stieltjesSeries μ) L M A B := by
  have hdeg (U : Finset ℝ) (hU : U ⊆ T) :
      (∏ t ∈ U, (1 + C t * X : ℝ[X])).natDegree ≤ (T.erase 0).card := by
    have h0 : ∏ t ∈ U.erase 0, (1 + C t * X : ℝ[X]) = ∏ t ∈ U, (1 + C t * X) :=
      Finset.prod_erase _ (by simp)
    rw [← h0, ← mul_one (T.erase 0).card]
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun t _ ↦ ?_).trans
      (Nat.mul_le_mul_right 1 (Finset.card_le_card (Finset.erase_subset_erase 0 hU))))
    rw [add_comm, ← C_1]
    exact natDegree_linear_le
  have hf : stieltjesSeries μ = ∑ t ∈ T, PowerSeries.C (μ.real {t}) *
      PowerSeries.mk (fun j ↦ (-t) ^ j) := by
    ext j
    rw [coeff_stieltjesSeries, ← Measure.restrict_eq_self_of_ae_mem hT,
      setIntegral_finset _ IntegrableOn.finset, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Measure.restrict_eq_self_of_ae_mem hT, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      smul_eq_mul, neg_pow]
    ring
  refine ⟨∑ t ∈ T, C (μ.real {t}) * ∏ s ∈ T.erase t, (1 + C s * X), ∏ t ∈ T, (1 + C t * X),
    PowerSeries.isBakerPade_iff.2 ⟨natDegree_sum_le_of_forall_le _ _ fun t _ ↦
      (natDegree_C_mul_le _ _).trans ((hdeg _ (T.erase_subset t)).trans hL),
      (hdeg T subset_rfl).trans hM, by simp [eval_prod], ?_⟩⟩
  -- The numerator is the product of the series and the denominator, term by term.
  convert dvd_zero _
  rw [sub_eq_zero, hf, Finset.sum_mul, ← coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.mul_prod_erase T _ ht]
  simp only [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
  have hgeom := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-t)
  rw [map_neg, neg_mul, sub_neg_eq_add] at hgeom
  linear_combination (-PowerSeries.C (μ.real {t}) *
    ((∏ s ∈ T.erase t, (1 + C s * X) : ℝ[X]) : PowerSeries ℝ)) * hgeom

/-- **Existence of the Padé approximants of a Stieltjes series.** For a measure `μ` on `[0, ∞)`
with finite moments, the Baker approximant `[L/M]` of the Stieltjes series of `μ` exists whenever
`M ≤ L + 1`. -/
theorem exists_isBakerPade_of_stieltjes (hint : ∀ n : ℕ, Integrable (fun u : ℝ ↦ u ^ n) μ)
    (hpos : ∀ᵐ u ∂μ, 0 ≤ u) {L M : ℕ} (hLM : M ≤ L + 1) :
    ∃ A B : ℝ[X], PowerSeries.IsBakerPade (stieltjesSeries μ) L M A B := by
  set ν := μ.withDensity fun u ↦ ENNReal.ofReal (u ^ (L + 1 - M)) with hν
  by_cases hM : (M : ℕ∞) ≤ ν.support.encard
  · refine PowerSeries.exists_isBakerPade_of_det_ne_zero ?_
    rw [det_padeHankel_stieltjesSeries μ hLM]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((hankelDet_shifted_moment_pos_iff hint hpos _).2 hM).ne'
  -- Otherwise `μ` is carried by `0` and fewer than `M` other points.
  rw [not_le] at hM
  have hfin : ν.support.Finite := Set.encard_lt_top_iff.1 (hM.trans (ENat.natCast_lt_top M))
  have hcard : hfin.toFinset.card < M := by
    rwa [← Nat.cast_lt (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0)
  have hle : ((insert 0 hfin.toFinset).erase 0).card ≤ hfin.toFinset.card := by
    rw [Finset.erase_insert_eq_erase]
    exact Finset.card_erase_le
  refine exists_isBakerPade_of_ae_mem_finset (T := insert 0 hfin.toFinset) ?_ (by omega) (by omega)
  have hae := (ae_withDensity_iff (by fun_prop)).1 (hν ▸ Measure.support_mem_ae (μ := ν))
  filter_upwards [hae, hpos] with u hu hu0
  rcases hu0.eq_or_lt with rfl | hu0
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hfin.mem_toFinset.2 (hu (by simpa using pow_pos hu0 _)))

end TauCeti.OrthogonalPolynomials
