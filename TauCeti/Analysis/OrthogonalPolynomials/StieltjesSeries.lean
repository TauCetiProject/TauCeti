/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Algebra.Field.Basic
import all TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.RingTheory.PowerSeries.MomentSeries
import TauCeti.RingTheory.PowerSeries.Pade.Baker

/-!
# Stieltjes series and their Padé approximants

Let `μ` be a measure on `[0, ∞)`, given as a measure on `ℝ` for which almost every point is
nonnegative. Its *Stieltjes function* and its *Stieltjes series* are

`f(z) = ∫ dμ(u) / (1 + z u)` and `∑ⱼ (-1)ʲ μⱼ zʲ`, where `μⱼ = ∫ uʲ dμ(u)`.

The function is analytic off `(-∞, 0]`. The series need not converge. For `z` off the cut and
finite moments of every order `j < N`, its section of order `N` has the explicit remainder

`f(z) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`.

If `μ` has finite moments through order `L + M`, the Baker approximant `[L/M]` exists for
`M ≤ L + 1`. Its Hankel determinant is, up to sign, the Hankel determinant of size `M` of the
moments of the measure `u^(L + 1 - M) dμ(u)`. This is positive if the support of that measure has at
least `M` points. Otherwise a finite set carries `μ`. Multiplying
the formal series by the common denominator gives zero coefficients above degree `L`, yielding
a Baker pair in this case too.

The kernel `1 / (1 + z u)` is that of Baker and Graves-Morris. The functions of
`TauCeti.IsStieltjesFunction` are defined on `(0, ∞)` with the kernel `1 / (w + u)`; the two are
related by `w = 1 / z` (`stieltjesFun_eq_inv_mul_integral`). Neither is related to Mathlib's
`StieltjesFunction`, a right-continuous monotone function.

## Main definitions

* `MeasureTheory.Measure.stieltjesFun`: the Stieltjes function of a measure.
* `MeasureTheory.Measure.stieltjesSeries`: the Stieltjes series of a measure.

## Main results

* `TauCeti.OrthogonalPolynomials.analyticOnNhd_slitPlane_stieltjesFun`: the Stieltjes function of a
  measure on `[0, ∞)` is analytic off the cut.
* `TauCeti.OrthogonalPolynomials.stieltjesFun_eq_sum_add`: the expansion with its remainder.
* `TauCeti.OrthogonalPolynomials.analyticOnNhd_stieltjesFun`: both, for an orthogonality measure.
* `MeasureTheory.Measure.det_padeHankel_stieltjesSeries`: the Hankel determinants of the
  series in terms of the moments.
* `TauCeti.OrthogonalPolynomials.hankelDet_shifted_moment_pos_iff`: when the Hankel determinants of
  the shifted moments are positive.
* `TauCeti.OrthogonalPolynomials.exists_isBakerPade_of_stieltjes`: existence of the Baker
  approximants.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §5.1, (1.1)–(1.2),
  p. 193, and Theorem 5.1.2, Corollary 1, p. 199.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC),
  `NASC/Approximation/RationalAndPade.lean`, `exists_padePair_of_stieltjes`, formalizes the
  infinite-support case using orthogonal polynomials. Here we use Hankel determinants.
-/

public section

open Complex MeasureTheory Polynomial
open scoped NNReal

namespace MeasureTheory.Measure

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

/-- The constant coefficient of the Stieltjes series is `μ.real Set.univ`,
the total mass for a finite measure and zero otherwise. -/
@[simp]
theorem constantCoeff_stieltjesSeries (μ : Measure ℝ) :
    PowerSeries.constantCoeff (stieltjesSeries μ) = μ.real Set.univ := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The value of the Stieltjes function at `0` is `μ.real Set.univ`,
the total mass for a finite measure and zero otherwise. -/
@[simp]
theorem stieltjesFun_zero (μ : Measure ℝ) : stieltjesFun μ 0 = μ.real Set.univ := by
  simp [stieltjesFun_def]

/-! ## Analyticity and the remainder -/

/-- The Stieltjes function in terms of the kernel `1 / (w + u)`, at `w = 1 / z`. -/
theorem stieltjesFun_eq_inv_mul_integral (μ : Measure ℝ) (hz : z ≠ 0) :
    stieltjesFun μ z = z⁻¹ * ∫ u, (z⁻¹ + (u : ℂ))⁻¹ ∂μ := by
  simp only [stieltjesFun_def, TauCeti.inv_one_add_mul_eq hz, integral_const_mul]

end MeasureTheory.Measure

namespace TauCeti.OrthogonalPolynomials

open MeasureTheory.Measure

variable {μ : Measure ℝ} {z : ℂ}

/-- For a measure on `[0, ∞)`, the Stieltjes function is analytic off `(-∞, 0]`.
If the kernel is not integrable, the integral is identically zero off the cut. -/
theorem analyticOnNhd_slitPlane_stieltjesFun (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
    AnalyticOnNhd ℂ (stieltjesFun μ) slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
  -- Transport the integral to `ℝ≥0`, where the kernel `1 / (w + x)` is known to be holomorphic.
  have hmap (w : ℂ) : ∫ x : ℝ≥0, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ.map Real.toNNReal =
      ∫ u, (w + (u : ℂ))⁻¹ ∂μ := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with u hu using by rw [Real.coe_toNNReal u hu]
  have hd := analyticOnNhd_stieltjesExtension (μ := μ.map Real.toNNReal) (a := 0) (b := 0)
    _ (inv_mem_slitPlane_iff.2 hz)
  have hz0 := slitPlane_ne_zero hz
  have hinv := (hasDerivAt_inv hz0).differentiableAt
  refine ((hinv.mul (hd.differentiableAt.comp z hinv)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  simp [Function.comp_def, stieltjesFun_eq_inv_mul_integral μ hw, stieltjesExtension, hmap]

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
  exact ⟨analyticOnNhd_slitPlane_stieltjesFun hpos,
    fun _ hz _ ↦ stieltjesFun_eq_sum_add hpos hz fun j _ ↦ hμ.integrable_pow j⟩

/-! ## Existence of the Baker approximants -/

end TauCeti.OrthogonalPolynomials

namespace MeasureTheory.Measure

open TauCeti TauCeti.OrthogonalPolynomials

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
    rw [PowerSeries.padeHankel_apply, hk, PowerSeries.coeffZ_natCast]
    simp [smul_eq_mul]
    ring
  have hsq : (∏ i : Fin M, (-1 : ℝ) ^ (i : ℕ)) * ∏ i : Fin M, (-1 : ℝ) ^ (i : ℕ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← mul_pow]; norm_num
  simp only [h, Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal, det_hankelMatrix,
    Fintype.card_fin, ← pow_mul, hd']
  rw [mul_right_comm, hsq, one_mul]

end MeasureTheory.Measure

namespace TauCeti.OrthogonalPolynomials

open MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- A finite real measure carried by a finite set `T` admits a formal Baker pair of type
`[L/M]` if at most `min L M` points of `T` are nonzero. The common denominator annihilates
all coefficients above degree `L` in the product with the Stieltjes series. -/
theorem exists_isBakerPade_of_stieltjes_of_ae_mem_finset [IsFiniteMeasure μ] {T : Finset ℝ}
    (hT : ∀ᵐ u ∂μ, u ∈ T) {L M : ℕ} (hL : (T.erase 0).card ≤ L) (hM : (T.erase 0).card ≤ M) :
    ∃ A B : ℝ[X], PowerSeries.IsBakerPade (stieltjesSeries μ) L M A B := by
  let β : T → ℝ := fun t ↦ -t.val
  let c : T → ℝ := fun t ↦ μ.real {t.val}
  have hdeg : (momentDenominator β).natDegree ≤ M := by
    have h0 : ∏ t ∈ T.erase 0, (1 + C t * X : ℝ[X]) = ∏ t ∈ T, (1 + C t * X) :=
      Finset.prod_erase _ (by simp)
    simp only [momentDenominator_def, β, map_neg, neg_mul, sub_neg_eq_add,
      Finset.prod_coe_sort T (fun t ↦ 1 + C t * X), ← h0]
    refine le_trans ?_ hM
    rw [← mul_one (T.erase 0).card]
    refine (natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun t _ ↦ ?_)
    rw [add_comm, ← C_1]
    exact natDegree_linear_le
  have hf (j : ℕ) : PowerSeries.coeff j (stieltjesSeries μ) = ∑ t, c t * β t ^ j := by
    simp only [c, β, Finset.sum_coe_sort T (fun t ↦ μ.real {t} * (-t) ^ j), coeff_stieltjesSeries]
    rw [← Measure.restrict_eq_self_of_ae_mem hT, setIntegral_finset _ IntegrableOn.finset,
      Finset.mul_sum, Measure.restrict_eq_self_of_ae_mem hT]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_eq_mul, neg_pow]
    ring
  have hp : PowerSeries.IsPadePair (stieltjesSeries μ) L M
      (PowerSeries.trunc (L + 1) (stieltjesSeries μ * (momentDenominator β : PowerSeries ℝ)))
      (momentDenominator β) := by
    refine PowerSeries.isPadePair_iff_eq_trunc.2
      ⟨hdeg, momentDenominator_ne_zero β, rfl, fun k hk _ ↦ ?_⟩
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, hf]
    apply sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero
    rw [Fintype.card_coe]
    have := Finset.card_sub_one_le_card_erase (s := T) (a := 0)
    omega
  exact ⟨_, _, hp.isBakerPade_C_mul (by simp)⟩

/-- **Existence of the Padé approximants of a Stieltjes series.** For `M ≤ L + 1`, finite moments
through `L + M` and an almost everywhere nonnegative weight `u^(L + 1 - M)` suffice. This includes
measures on `[0, ∞)` and allows arbitrary real support for even shifts. -/
theorem exists_isBakerPade_of_stieltjes {L M : ℕ}
    (hint : ∀ n ≤ L + M, Integrable (fun u : ℝ ↦ u ^ n) μ)
    (hpos : ∀ᵐ u ∂μ, 0 ≤ u ^ (L + 1 - M)) (hLM : M ≤ L + 1) :
    ∃ A B : ℝ[X], PowerSeries.IsBakerPade (stieltjesSeries μ) L M A B := by
  set ν := μ.withDensity fun u ↦ ENNReal.ofReal (u ^ (L + 1 - M)) with hν
  by_cases hM : (M : ℕ∞) ≤ ν.support.encard
  · refine PowerSeries.exists_isBakerPade_of_det_ne_zero ?_
    rw [det_padeHankel_stieltjesSeries μ hLM]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((hankelDet_shifted_moment_pos_iff (n := M) hpos fun k hk ↦ hint _ (by omega)).2 hM).ne'
  -- Otherwise `μ` is carried by `0` and fewer than `M` other points.
  rw [not_le] at hM
  have hfin : ν.support.Finite := Set.encard_lt_top_iff.1 (hM.trans (ENat.natCast_lt_top M))
  have hcard : hfin.toFinset.card < M := by
    rwa [← Nat.cast_lt (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0 (Nat.zero_le _))
  have hle : ((insert 0 hfin.toFinset).erase 0).card ≤ hfin.toFinset.card := by
    rw [Finset.erase_insert_eq_erase]
    exact Finset.card_erase_le
  refine exists_isBakerPade_of_stieltjes_of_ae_mem_finset (T := insert 0 hfin.toFinset)
    ?_ (by omega) (by omega)
  have hae := (ae_withDensity_iff (by fun_prop)).1 (hν ▸ Measure.support_mem_ae (μ := ν))
  filter_upwards [hae, hpos] with u hu hu0
  by_cases h : u = 0
  · simp [h]
  · have hp := hu0.lt_of_ne (pow_ne_zero _ h).symm
    exact Finset.mem_insert_of_mem (hfin.mem_toFinset.2 (hu (by simpa using hp)))

end TauCeti.OrthogonalPolynomials
