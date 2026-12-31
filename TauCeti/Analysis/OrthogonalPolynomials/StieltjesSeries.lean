/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.RingTheory.PowerSeries.Pade.Baker

/-!
# Stieltjes series and their Padé approximants

Let `μ` be a measure on `[0, ∞)`, given as a measure on `ℝ` for which almost every point is
nonnegative. Its *Stieltjes function* and its *Stieltjes series* are

`f(z) = ∫ dμ(u) / (1 + z u)` and `∑ⱼ (-1)ʲ μⱼ zʲ`, where `μⱼ = ∫ uʲ dμ(u)`.

The function is analytic off `(-∞, 0]`. The series need not converge. For `z` off the cut and
finite moments of every order `j < N`, its section of order `N` has the explicit remainder

`f(z) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`.

If `μ` has finite moments of all orders below `L + M`, the Baker approximant `[L/M]` exists for
`M ≤ L + 1`. Its Hankel determinant is, up to sign, the Hankel determinant of size `M` of the
moments of the measure `u^(L + 1 - M) dμ(u)`. This is positive if the support of that measure has at
least `M` points. Otherwise a finite set carries `μ`. Multiplying
the formal series by the common denominator gives zero coefficients above degree `L`, yielding
a Baker pair in this case too.

The kernel `1 / (1 + z u)` is that of Baker and Graves-Morris. The functions of
`TauCeti.IsStieltjesFunction` are defined on `(0, ∞)` with the kernel `1 / (w + u)`; the two are
related by `w = 1 / z`. In terms of Mathlib's `MeasureTheory.resolventTransform`, we have
`f(z) = z⁻¹ * resolventTransform μ (-z⁻¹)` for nonzero `z`
(`stieltjesFun_eq_inv_mul_resolventTransform`). Neither function is Mathlib's
`StieltjesFunction`, a right-continuous monotone function.

## Main definitions

* `MeasureTheory.Measure.stieltjesFun`: the Stieltjes function of a measure.
* `MeasureTheory.Measure.stieltjesSeries`: the Stieltjes series of a measure.

## Main results

* `MeasureTheory.Measure.analyticOnNhd_slitPlane_stieltjesFun`: the Stieltjes function of a
  measure on `[0, ∞)` is analytic off the cut.
* `MeasureTheory.Measure.stieltjesFun_eq_sum_add`: the expansion with its remainder.
* `TauCeti.OrthogonalPolynomials.analyticOnNhd_stieltjesFun`: both, for an orthogonality measure.
* `MeasureTheory.Measure.det_padeHankel_stieltjesSeries`: the Hankel determinants of the
  series in terms of the moments.
* `MeasureTheory.Measure.exists_isBakerPade_of_stieltjes_of_ae_mem_finset`: existence
  for finite measures carried by a finite set with at most `min L M` nonzero points.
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

/-- The Stieltjes function in terms of the resolvent transform at `-1 / z`. -/
theorem stieltjesFun_eq_inv_mul_resolventTransform (μ : Measure ℝ) (hz : z ≠ 0) :
    stieltjesFun μ z = z⁻¹ * resolventTransform μ (-z⁻¹) := by
  simp only [stieltjesFun_def, TauCeti.inv_one_add_mul_eq hz, integral_const_mul,
    resolventTransform_apply, Complex.resolvent_real_eq_inv, sub_neg_eq_add, add_comm z⁻¹]

open TauCeti

/-- For a measure on `[0, ∞)`, the Stieltjes function is analytic off `(-∞, 0]`.
If the kernel is not integrable, the integral is identically zero off the cut. -/
theorem analyticOnNhd_slitPlane_stieltjesFun (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
    AnalyticOnNhd ℂ (stieltjesFun μ) slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
  -- Transport the integral to `ℝ≥0`, where the kernel `1 / (w + x)` is known to be holomorphic.
  have hmap (w : ℂ) : ∫ x : ℝ≥0, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ.map Real.toNNReal =
      ∫ u, (w + (u : ℂ))⁻¹ ∂μ :=
    integral_map_toNNReal_of_ae_nonneg hpos fun u : ℝ ↦ (w + (u : ℂ))⁻¹
  have hd := analyticOnNhd_stieltjesExtension (μ := μ.map Real.toNNReal) (a := 0) (b := 0)
    _ (inv_mem_slitPlane_iff.2 hz)
  have hz0 := slitPlane_ne_zero hz
  have hinv := (hasDerivAt_inv hz0).differentiableAt
  refine ((hinv.mul (hd.differentiableAt.comp z hinv)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  simp [Function.comp_def, stieltjesFun_eq_inv_mul_resolventTransform μ hw, stieltjesExtension_def,
    hmap, resolventTransform_apply, Complex.resolvent_real_eq_inv, sub_neg_eq_add, add_comm]

/-- **The Stieltjes series with its remainder.** If `μ` is a measure on `[0, ∞)` with finite moments
of the orders `j < N` and `z` is not in `(-∞, 0]`, then
`∫ dμ(u) / (1 + z u) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`. -/
theorem stieltjesFun_eq_sum_add (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (hz : z ∈ slitPlane) {N : ℕ}
    (hint : ∀ j < N, Integrable (fun u : ℝ ↦ u ^ j) μ) :
    stieltjesFun μ z = ∑ j ∈ Finset.range N, (-z) ^ j * ((∫ u, u ^ j ∂μ : ℝ) : ℂ) +
      (-z) ^ N * ∫ u, (u : ℂ) ^ N * (1 + z * u)⁻¹ ∂μ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [stieltjesFun_def]
  have hz0 := slitPlane_ne_zero hz
  have hne : ∀ᵐ u : ℝ ∂μ, (u : ℂ) ≠ -z⁻¹ := by
    filter_upwards [hpos] with u hu
    exact sub_ne_zero.mp (by
      rw [sub_neg_eq_add]
      exact slitPlane_ne_zero (ofReal_add_mem_slitPlane (inv_mem_slitPlane_iff.2 hz) hu))
  have hk (u : ℝ) : (1 + z * u)⁻¹ = z⁻¹ * resolvent (-z⁻¹) u := by
    rw [inv_one_add_mul_eq hz0, resolvent_real_eq_inv, sub_neg_eq_add, add_comm z⁻¹]
  have hi : Integrable (resolvent (-z⁻¹)) μ := by
    have h := integrable_mul_inv_one_add_mul hpos hz ((hint 0 hN).ofReal (𝕜 := ℂ))
    simpa [hk, hz0] using h.const_mul z
  have h := resolventTransform_add_sum_eq_of_integrable (neg_ne_zero.mpr (inv_ne_zero hz0))
    hne hi hint
  rw [inv_neg, inv_inv, ← eq_sub_iff_add_eq] at h
  rw [stieltjesFun_eq_inv_mul_resolventTransform μ hz0, h, mul_sub, Finset.mul_sum,
    sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    field_simp
  · simp_rw [hk, mul_left_comm _ z⁻¹, integral_const_mul]
    exact mul_left_comm _ _ _

end MeasureTheory.Measure

namespace TauCeti.OrthogonalPolynomials

open MeasureTheory.Measure

variable {μ : Measure ℝ}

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
  let a := fun j : ℕ ↦ ∫ u, u ^ j ∂μ
  have hmat : PowerSeries.padeHankel (PowerSeries.mk a) L M =
      hankelMatrix (fun k ↦ a (L + 1 - M + k)) M := by
    ext i j
    have hk : (L : ℤ) - M + i + j + 1 = ((L + 1 - M + (i + j) : ℕ) : ℤ) := by omega
    rw [PowerSeries.padeHankel_apply, hk, PowerSeries.coeffZ_natCast, PowerSeries.coeff_mk,
      hankelMatrix_apply]
  have hexp : L * M = (L + 1 - M) * M + M * (M - 1) := by
    cases M with
    | zero => simp
    | succ M =>
      rw [mul_comm (M + 1), ← add_mul]
      congr 1
      omega
  rw [stieltjesSeries, ← PowerSeries.rescale_mk, PowerSeries.det_padeHankel_rescale,
    hmat, det_hankelMatrix, hexp, pow_add, (Nat.even_mul_pred_self M).neg_one_pow, mul_one]

variable {μ : Measure ℝ}

/-- A finite real measure carried by a finite set `T` admits a formal Baker pair of type
`[L/M]` if at most `min L M` points of `T` are nonzero. The kernel at zero is constant. -/
theorem exists_isBakerPade_of_stieltjes_of_ae_mem_finset [IsFiniteMeasure μ] {T : Finset ℝ}
    (hT : ∀ᵐ u ∂μ, u ∈ T) {L M : ℕ} (hL : (T.erase 0).card ≤ L) (hM : (T.erase 0).card ≤ M) :
    ∃ A B : ℝ[X], PowerSeries.IsBakerPade (stieltjesSeries μ) L M A B := by
  refine PowerSeries.exists_isBakerPade_of_coeff_eq_sum_mul_pow
    (fun t : T.erase 0 ↦ -t.val) (fun t ↦ μ.real {t.val}) ?_ (by simpa) (by simpa)
  intro j hj _
  rw [Finset.sum_coe_sort (T.erase 0) (fun t ↦ μ.real {t} * (-t) ^ j),
    Finset.sum_erase _ (by simp [zero_pow hj.ne']), coeff_stieltjesSeries]
  rw [← Measure.restrict_eq_self_of_ae_mem hT, setIntegral_finset _ IntegrableOn.finset,
    Finset.mul_sum, Measure.restrict_eq_self_of_ae_mem hT]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_eq_mul, neg_pow]
  ring

end MeasureTheory.Measure

namespace TauCeti.OrthogonalPolynomials

open MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- **Existence of the Padé approximants of a Stieltjes series.** For `M ≤ L + 1`, finite moments
below `L + M` and an almost everywhere nonnegative weight `u^(L + 1 - M)` suffice. This includes
measures on `[0, ∞)` and allows arbitrary real support for even shifts. -/
theorem exists_isBakerPade_of_stieltjes {L M : ℕ}
    (hint : ∀ n < L + M, Integrable (fun u : ℝ ↦ u ^ n) μ)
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
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0 (by omega))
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
