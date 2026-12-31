/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.StieltjesSeries
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.RingTheory.PowerSeries.Pade.Baker

/-!
# Stieltjes series and their Padé approximants

Let `μ` be a measure on `[0, ∞)`, given as a measure on `ℝ` for which almost every point is
nonnegative. Its *Stieltjes function* and its *Stieltjes series* are

`f(z) = ∫ dμ(u) / (1 + z u)` and `∑ⱼ (-1)ʲ μⱼ zʲ`, where `μⱼ = ∫ uʲ dμ(u)`.

If `μ` has finite moments of all orders below `L + M`, the Baker approximant `[L/M]` exists for
`M ≤ L + 1`. Its Hankel determinant is, up to sign, the Hankel determinant of size `M` of the
moments of the measure `u^(L + 1 - M) dμ(u)`. This is positive if the support of that measure has at
least `M` points. Otherwise a finite set carries `μ`. Multiplying
the formal series by the common denominator gives zero coefficients above degree `L`, yielding
a Baker pair in this case too.

## Main results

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

namespace TauCeti.OrthogonalPolynomials

open MeasureTheory.Measure

variable {μ : Measure ℝ}

-- For an orthogonality measure on [0, ∞), the Stieltjes function is analytic on the slit plane
-- and satisfies the remainder formula at every order.
example (hμ : IsOrthogonalityMeasure μ) (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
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
  have hseries : stieltjesSeries μ = PowerSeries.rescale (-1) (PowerSeries.mk a) := by
    ext j
    rw [coeff_stieltjesSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  rw [hseries, PowerSeries.det_padeHankel_rescale,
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
