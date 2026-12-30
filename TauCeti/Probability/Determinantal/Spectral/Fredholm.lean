/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.FiniteRank
public import TauCeti.Probability.Determinantal.Spectral.Form
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Fredholm determinants of spectral forms

The Fredholm determinant of a truncation `∑_{k < n} λₖ φₖ(x) conj (φₖ(y))` is the determinant of
a diagonal matrix, by orthonormality; by the Cauchy–Schwarz inequality the truncations are
dominated by `√(re K x x) √(re K y y)`, whose square is integrable, so the Fredholm determinants
of the truncations converge to that of `K`.

## Main results

* `TauCeti.SpectralForm.fredholmDet_mul_eq_tprod`: `det(I - a K) = ∏ₖ (1 - a λₖ)` on `W`, as
  Fredholm's series with respect to `μ` restricted to `W`.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.5.3 (p. 67).
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. B 77 (2015), Theorem 2 and (2.10) (p. 859).
-/

public section

noncomputable section

open MeasureTheory Matrix Set Filter Topology ComplexConjugate
open scoped ENNReal NNReal

namespace TauCeti

namespace SpectralForm

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S] {K : S → S → 𝕜} {μ : Measure S}
  {W : Set S} (F : SpectralForm K μ W)

variable [SigmaFinite (μ.restrict W)]

/-- **The Fredholm determinant of a truncated spectral form**: for every scalar `a`,
`det(I - a ∑_{k < n} λₖ φₖ ⊗ conj φₖ) = ∏_{k < n} (1 - a λₖ)`, as Fredholm's series with respect
to `μ` restricted to `W`. -/
theorem fredholmDet_mul_sum_range (a : 𝕜) (n : ℕ) :
    fredholmDet (fun x y ↦ a * ∑ k ∈ Finset.range n,
        (F.eigenvalue k : 𝕜) * F.eigenfunction k x * conj (F.eigenfunction k y))
      (μ.restrict W) = ∏ k ∈ Finset.range n, (1 - a * F.eigenvalue k) := by
  classical
  -- Factor the truncation as `∑ₖ φ'ₖ(x) ψₖ(y)`, with `ψₖ = 0` when `λₖ = 0`.
  set φ' : Fin n → S → 𝕜 := fun k x ↦ a * F.eigenvalue k * F.eigenfunction k x
  set ψ : Fin n → S → 𝕜 := fun k y ↦ if F.eigenvalue k = 0 then 0 else conj (F.eigenfunction k y)
  have hK : (fun x y ↦ a * ∑ k ∈ Finset.range n,
      (F.eigenvalue k : 𝕜) * F.eigenfunction k x * conj (F.eigenfunction k y)) =
      fun x y ↦ ∑ k, φ' k x * ψ k y := by
    ext x y
    rw [Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : F.eigenvalue k = 0 <;> simp [φ', ψ, hk, mul_assoc]
  have hint (i j : Fin n) : Integrable (fun x ↦ φ' i x * ψ j x) (μ.restrict W) := by
    by_cases hj : F.eigenvalue j = 0
    · simp [ψ, hj]
    · simpa [φ', ψ, hj, mul_assoc, RCLike.inner_apply] using
        ((F.memLp_eigenfunction j).integrable_inner (𝕜 := 𝕜)
          (F.memLp_eigenfunction i)).const_mul (a * F.eigenvalue i)
  have hG : (Matrix.of fun i j ↦ ∫ x, φ' i x * ψ j x ∂μ.restrict W) =
      Matrix.diagonal fun k : Fin n ↦ a * F.eigenvalue k := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hj : F.eigenvalue j = 0
    · split_ifs with hij
      · subst hij
        simp [ψ, hj]
      · simp [ψ, hj]
    by_cases hi : F.eigenvalue i = 0
    · simp [φ', hi]
    have h := F.orthonormal j i hj hi
    simp only [φ', ψ, hj, ite_false, mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    simp_rw [mul_comm (F.eigenfunction i _)]
    rw [h]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Fin.val_inj, Ne.symm hij]
  rw [hK, fredholmDet_sum_mul hint, hG, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.det_diagonal, Finset.prod_range fun k ↦ 1 - a * (F.eigenvalue k : 𝕜)]

/-- **The Fredholm determinants of the truncations of a spectral form converge**: on a
measurable window, `∏_{k < n} (1 - a λₖ) → det(I - a K)`, Fredholm's series with respect to `μ`
restricted to `W`. -/
theorem tendsto_prod_range_fredholmDet (hW : MeasurableSet W) (a : 𝕜) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - a * F.eigenvalue k)) atTop
      (𝓝 (fredholmDet (fun x y ↦ a * K x y) (μ.restrict W))) := by
  simp_rw [← F.fredholmDet_mul_sum_range a]
  have := F.measurable_eigenfunction
  have := RCLike.continuous_conj (K := 𝕜) |>.measurable
  refine tendsto_fredholmDet_of_norm_le_mul (c := ‖a‖)
    (w := fun x ↦ NNReal.sqrt (RCLike.re (K x x)).toNNReal) (s := F.carrier)
    (NNReal.continuous_sqrt.measurable.comp_aemeasurable
      (F.aemeasurable_re_apply_self hW).real_toNNReal) ?_ (F.ae_mem_carrier hW)
    (Eventually.of_forall fun n ↦ by fun_prop) (Eventually.of_forall fun n x hx y hy ↦ ?_)
    fun x hx y hy ↦ (F.hasSum x hx y hy).tendsto_sum_nat.const_mul a
  · simp_rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.ofNNReal_toNNReal]
    exact (F.lintegral_re_apply_self_lt_top hW).ne
  · rw [norm_mul, mul_assoc]
    gcongr
    simpa [Real.coe_sqrt, Real.coe_toNNReal _ (F.re_apply_self_nonneg hx),
      Real.coe_toNNReal _ (F.re_apply_self_nonneg hy)] using
      F.norm_sum_le_sqrt_mul_sqrt (Finset.range n) hx hy

/-- **The Fredholm determinant of a spectral form**: on a measurable window, for every scalar `a`,
`det(I - a K) = ∏ₖ (1 - a λₖ)`, Fredholm's series with respect to `μ` restricted to `W`. -/
theorem fredholmDet_mul_eq_tprod (hW : MeasurableSet W) (a : 𝕜) :
    fredholmDet (fun x y ↦ a * K x y) (μ.restrict W) = ∏' k, (1 - a * F.eigenvalue k) := by
  have hm : Multipliable fun k ↦ 1 - a * (F.eigenvalue k : 𝕜) :=
    multipliable_one_sub_of_summable (by
      simpa [norm_mul, abs_of_nonneg (F.eigenvalue_nonneg _)] using
        F.summable_eigenvalue.mul_left ‖a‖)
  exact tendsto_nhds_unique (F.tendsto_prod_range_fredholmDet hW a) hm.tendsto_prod_tprod_nat

end SpectralForm

end TauCeti
