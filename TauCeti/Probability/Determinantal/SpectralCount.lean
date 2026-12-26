/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.GeneratingFunction
public import TauCeti.Probability.Determinantal.Kernel.FiniteRank
public import TauCeti.Probability.Determinantal.Restrict
public import TauCeti.Probability.Determinantal.SecondMoment
public import TauCeti.Probability.Determinantal.SpectralForm
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The count of a determinantal point process on a window with a spectral form

Let `K` have a spectral form on a measurable window `W`: on a carrier of full measure in `W`,
`K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` with nonnegative summable eigenvalues `λₖ` and eigenfunctions
`φₖ` orthonormal in `L²(μ|W)` where `λₖ ≠ 0`. This file computes the Fredholm determinant and the
Hilbert–Schmidt norm of `K` on `W` from its eigenvalues, and deduces the law of the count `N(W)`
of a determinantal point process `N` with kernel `K` for a window `W` with compact closure.

The Fredholm determinant of a truncation `∑_{k < n} λₖ φₖ(x) conj (φₖ(y))` is the determinant of
a diagonal matrix, by orthonormality; by the Cauchy–Schwarz inequality the truncations are
dominated by `√(re K x x) √(re K y y)`, whose square is integrable, so the Fredholm determinants
of the truncations converge to that of `K`.

## Main results

* `TauCeti.SpectralForm.fredholmDet_mul_eq_tprod`: `det(I - a K) = ∏ₖ (1 - a λₖ)` on `W`, as
  Fredholm's series with respect to `μ` restricted to `W`.
* `TauCeti.SpectralForm.setIntegral_setIntegral_norm_sq`: the Hilbert–Schmidt identity
  `∫_W ∫_W ‖K x y‖² dμ dμ = ∑ₖ λₖ²`.
* `TauCeti.IsDeterminantal.integral_pow_count_eq_tprod`: the generating function
  `𝔼 z ^ N(W) = ∏ₖ (1 - (1 - z) λₖ)`, for every `z` in `𝕜`.
* `TauCeti.IsDeterminantal.eigenvalue_le_one`: every eigenvalue of a spectral form of the kernel
  of a determinantal point process on a window with compact closure is at most `1`.
* `TauCeti.IsDeterminantal.integral_real_pow_count_eq_tprod`,
  `TauCeti.IsDeterminantal.lintegral_count_eq_tsum`,
  `TauCeti.IsDeterminantal.variance_count_eq_tsum`,
  `TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_tprod`: the count has, for real `z`, the
  generating function `∏ₖ (1 - λₖ + λₖ z)` of a sum of independent Bernoulli variables with means
  `λₖ`, mean `∑ₖ λₖ`, variance `∑ₖ λₖ (1 - λₖ)` and void probability `∏ₖ (1 - λₖ)`.
* `TauCeti.IsDeterminantal.count_determinantal`: these five statements together.

Auxiliary facts about a spectral form `F` on `W`: the diagonal has nonnegative real part on the
carrier (`TauCeti.SpectralForm.re_apply_self_nonneg`), is almost everywhere measurable and
integrable on `W` with integral `∑ₖ λₖ` (`TauCeti.SpectralForm.aemeasurable_re_apply_self`,
`TauCeti.SpectralForm.integrable_re_apply_self`, `TauCeti.SpectralForm.setIntegral_re_apply_self`);
the partial sums of the expansion satisfy the Cauchy–Schwarz bound
(`TauCeti.SpectralForm.norm_sum_le_sqrt_mul_sqrt`); eigenfunctions with nonzero eigenvalue have
unit norm (`TauCeti.SpectralForm.setIntegral_norm_eigenfunction_sq`), their products are
integrable (`TauCeti.SpectralForm.integrable_eigenfunction_mul_conj`), and Parseval's identity
holds for their finite combinations (`TauCeti.SpectralForm.setIntegral_norm_sum_mul_conj_sq`);
the eigenvalues are square summable (`TauCeti.SpectralForm.summable_eigenvalue_sq`); a row has
Hilbert–Schmidt norm `∑ₖ λₖ² ‖φₖ(x)‖²` (`TauCeti.SpectralForm.setIntegral_norm_apply_sq`); the
truncations have Fredholm determinants `∏_{k < n} (1 - a λₖ)`
(`TauCeti.SpectralForm.fredholmDet_mul_sum_range`) converging to that of `K`
(`TauCeti.SpectralForm.tendsto_prod_range_fredholmDet`); and the kernel matrices are almost
everywhere positive semidefinite with respect to `μ` restricted to `W`
(`TauCeti.SpectralForm.isAEPSDKernel_restrict`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.5.3 (p. 67).
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. B 77 (2015), Theorem 2 and (2.10) (p. 859).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology ComplexConjugate
open scoped ENNReal NNReal

namespace TauCeti

namespace SpectralForm

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S] {K : S → S → 𝕜} {μ : Measure S}
  {W : Set S} (F : SpectralForm K μ W)

/-- On the carrier the diagonal has nonnegative real part. -/
theorem re_apply_self_nonneg {x : S} (hx : x ∈ F.carrier) : 0 ≤ RCLike.re (K x x) :=
  (F.hasSum_re_apply_self hx).nonneg fun k ↦ mul_nonneg (F.eigenvalue_nonneg k) (sq_nonneg _)

/-- **The Cauchy–Schwarz bound for partial sums of a spectral form**: at points of the carrier,
every partial sum of the expansion of `K x y` has norm at most `√(re K x x) √(re K y y)`. -/
theorem norm_sum_le_sqrt_mul_sqrt (s : Finset ℕ) {x y : S} (hx : x ∈ F.carrier)
    (hy : y ∈ F.carrier) :
    ‖∑ k ∈ s, (F.eigenvalue k : 𝕜) * F.eigenfunction k x * conj (F.eigenfunction k y)‖ ≤
      √(RCLike.re (K x x)) * √(RCLike.re (K y y)) := by
  have hnn (z : S) (k : ℕ) : 0 ≤ F.eigenvalue k * ‖F.eigenfunction k z‖ ^ 2 :=
    mul_nonneg (F.eigenvalue_nonneg k) (sq_nonneg _)
  calc _ ≤ ∑ k ∈ s, √(F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2) *
        √(F.eigenvalue k * ‖F.eigenfunction k y‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal,
          abs_of_nonneg (F.eigenvalue_nonneg k), Real.sqrt_mul (F.eigenvalue_nonneg k),
          Real.sqrt_mul (F.eigenvalue_nonneg k), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _), mul_mul_mul_comm, Real.mul_self_sqrt
          (F.eigenvalue_nonneg k), mul_assoc]
    _ ≤ √(∑ k ∈ s, F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2) *
        √(∑ k ∈ s, F.eigenvalue k * ‖F.eigenfunction k y‖ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le s (hnn x) (hnn y)
    _ ≤ √(RCLike.re (K x x)) * √(RCLike.re (K y y)) := by
        gcongr
        · exact sum_le_hasSum s (fun k _ ↦ hnn x k) (F.hasSum_re_apply_self hx)
        · exact sum_le_hasSum s (fun k _ ↦ hnn y k) (F.hasSum_re_apply_self hy)

/-- On a measurable window, the real part of the diagonal is almost everywhere measurable with
respect to `μ` restricted to the window. -/
theorem aemeasurable_re_apply_self (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    AEMeasurable (fun x ↦ RCLike.re (K x x)) (μ.restrict W) := by
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ ?_)
    ((F.ae_mem_carrier hW).mono fun x hx ↦ (F.hasSum_re_apply_self hx).tendsto_sum_nat)
  have := F.measurable_eigenfunction
  have := RCLike.continuous_conj (K := 𝕜) |>.measurable
  fun_prop

/-- On a measurable window, the real part of the diagonal is integrable with respect to `μ`
restricted to the window. -/
theorem integrable_re_apply_self (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    Integrable (fun x ↦ RCLike.re (K x x)) (μ.restrict W) := by
  refine (integrable_toReal_of_lintegral_ne_top
    (F.aemeasurable_re_apply_self hW).ennreal_ofReal
    (F.lintegral_re_apply_self_lt_top hW).ne).congr ?_
  filter_upwards [F.ae_mem_carrier hW] with x hx
  exact ENNReal.toReal_ofReal (F.re_apply_self_nonneg hx)

/-- The integral of the real part of the diagonal over a measurable window is the sum of the
eigenvalues. -/
theorem setIntegral_re_apply_self (hW : MeasurableSet W) :
    ∫ x in W, RCLike.re (K x x) ∂μ = ∑' k, F.eigenvalue k := by
  rw [integral_eq_lintegral_of_nonneg_ae
      ((F.ae_mem_carrier hW).mono fun x hx ↦ F.re_apply_self_nonneg hx)
      (F.integrable_re_apply_self hW).aestronglyMeasurable,
    F.lintegral_re_apply_self hW,
    ← ENNReal.ofReal_tsum_of_nonneg F.eigenvalue_nonneg F.summable_eigenvalue,
    ENNReal.toReal_ofReal (tsum_nonneg F.eigenvalue_nonneg)]

/-- An eigenfunction with nonzero eigenvalue has unit norm in `L²(μ|W)`, in real form. -/
theorem setIntegral_norm_eigenfunction_sq {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    ∫ x in W, ‖F.eigenfunction k x‖ ^ 2 ∂μ = 1 := by
  have h := F.orthonormal k k hk hk
  simp only [ite_true, integral_conj_mul_self] at h
  exact_mod_cast h

/-- The products of two eigenfunctions, one of them conjugated, are integrable on the window. -/
theorem integrable_eigenfunction_mul_conj (i j : ℕ) :
    Integrable (fun x ↦ F.eigenfunction i x * conj (F.eigenfunction j x)) (μ.restrict W) :=
  (F.memLp_eigenfunction i).integrable_mul (F.memLp_eigenfunction j).star

/-- The eigenvalues are square summable. -/
theorem summable_eigenvalue_sq : Summable fun k ↦ F.eigenvalue k ^ 2 := by
  simpa only [sq, Function.comp_def] using
    (F.summable_eigenvalue.mul_of_nonneg F.summable_eigenvalue F.eigenvalue_nonneg
      F.eigenvalue_nonneg).comp_injective (i := fun k ↦ (k, k)) fun _ _ h ↦ congrArg Prod.fst h

/-- **Parseval's identity for the eigenfunctions**: for coefficients `c k` that vanish where
`λₖ = 0`, `∫_W ‖∑_{k ∈ s} c k conj (φₖ(y))‖² dμ = ∑_{k ∈ s} ‖c k‖²`. -/
theorem setIntegral_norm_sum_mul_conj_sq {c : ℕ → 𝕜} (hc : ∀ k, F.eigenvalue k = 0 → c k = 0)
    (s : Finset ℕ) :
    ∫ y in W, ‖∑ k ∈ s, c k * conj (F.eigenfunction k y)‖ ^ 2 ∂μ = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have hexp (y : S) : ((‖∑ k ∈ s, c k * conj (F.eigenfunction k y)‖ ^ 2 : ℝ) : 𝕜) =
      ∑ j ∈ s, ∑ k ∈ s,
        conj (c j) * c k * (F.eigenfunction j y * conj (F.eigenfunction k y)) := by
    rw [RCLike.ofReal_pow, ← RCLike.conj_mul, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, RCLike.conj_conj]
    ring
  have hterm (j k : ℕ) : ∫ y in W,
      conj (c j) * c k * (F.eigenfunction j y * conj (F.eigenfunction k y)) ∂μ =
      if j = k then ((‖c k‖ ^ 2 : ℝ) : 𝕜) else 0 := by
    rw [integral_const_mul]
    by_cases hj : F.eigenvalue j = 0
    · rcases eq_or_ne j k with rfl | hjk <;> simp [hc j hj, *]
    by_cases hk : F.eigenvalue k = 0
    · rcases eq_or_ne j k with rfl | hjk <;> simp [hc _ hk, *]
    simp_rw [mul_comm (F.eigenfunction j _)]
    rw [F.orthonormal k j hk hj]
    rcases eq_or_ne j k with rfl | hjk
    · simp [RCLike.conj_mul]
    · simp [hjk, Ne.symm hjk]
  rw [← integral_ofReal]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (F.integrable_eigenfunction_mul_conj j k).const_mul _, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (F.integrable_eigenfunction_mul_conj j k).const_mul _]
  simp only [hterm, Finset.sum_ite_eq, hj, ite_true]

/-- **The Hilbert–Schmidt norm of a row of a spectral form**: at a point `x` of the carrier of a
measurable window, `∫_W ‖K x y‖² dμ(y) = ∑ₖ λₖ² ‖φₖ(x)‖²`. -/
theorem setIntegral_norm_apply_sq (hW : MeasurableSet W) {x : S} (hx : x ∈ F.carrier) :
    ∫ y in W, ‖K x y‖ ^ 2 ∂μ = ∑' k, F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
  set c : ℕ → 𝕜 := fun k ↦ F.eigenvalue k * F.eigenfunction k x
  have hnc (k : ℕ) : ‖c k‖ ^ 2 = F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
    simp [c, norm_mul, abs_of_nonneg (F.eigenvalue_nonneg k), mul_pow]
  have hsum : Summable fun k ↦ F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
    simpa only [sq, mul_assoc, Function.comp_def] using (F.summable_eigenvalue.mul_of_nonneg
      (F.hasSum_re_apply_self hx).summable F.eigenvalue_nonneg
      fun k ↦ mul_nonneg (F.eigenvalue_nonneg k) (sq_nonneg _)).comp_injective
      (i := fun k ↦ (k, k)) fun _ _ h ↦ congrArg Prod.fst h
  refine tendsto_nhds_unique ?_ hsum.hasSum.tendsto_sum_nat
  have hpart (n : ℕ) : ∫ y in W, ‖∑ k ∈ Finset.range n, c k * conj (F.eigenfunction k y)‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
    rw [F.setIntegral_norm_sum_mul_conj_sq (fun k hk ↦ by simp [c, hk])]
    simp_rw [hnc]
  simp_rw [← hpart]
  have := F.measurable_eigenfunction
  have := RCLike.continuous_conj (K := 𝕜) |>.measurable
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ RCLike.re (K x x) * RCLike.re (K y y))
    (fun n ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    ((F.integrable_re_apply_self hW).const_mul _) (fun n ↦ ?_) ?_
  · filter_upwards [F.ae_mem_carrier hW] with y hy
    rw [Real.norm_of_nonneg (by positivity), ← Real.sq_sqrt (F.re_apply_self_nonneg hx),
      ← Real.sq_sqrt (F.re_apply_self_nonneg hy), ← mul_pow]
    gcongr
    exact F.norm_sum_le_sqrt_mul_sqrt _ hx hy
  · filter_upwards [F.ae_mem_carrier hW] with y hy
    exact ((F.hasSum x hx y hy).tendsto_sum_nat.norm.pow 2)

/-- **The Hilbert–Schmidt identity for a spectral form**: on a measurable window,
`∫_W ∫_W ‖K x y‖² dμ dμ = ∑ₖ λₖ²`. -/
theorem setIntegral_setIntegral_norm_sq (hW : MeasurableSet W) :
    ∫ x in W, ∫ y in W, ‖K x y‖ ^ 2 ∂μ ∂μ = ∑' k, F.eigenvalue k ^ 2 := by
  have hint (k : ℕ) : Integrable (fun x ↦ F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2)
      (μ.restrict W) :=
    ((memLp_two_iff_integrable_sq_norm (F.measurable_eigenfunction k).aestronglyMeasurable).1
      (F.memLp_eigenfunction k)).const_mul _
  have hk (k : ℕ) :
      ∫ x in W, F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 ∂μ = F.eigenvalue k ^ 2 := by
    rw [integral_const_mul]
    by_cases h : F.eigenvalue k = 0
    · simp [h]
    · rw [F.setIntegral_norm_eigenfunction_sq h, mul_one]
  have hnorm : (fun k ↦ ∫ x in W, ‖F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2‖ ∂μ) =
      fun k ↦ F.eigenvalue k ^ 2 := funext fun k ↦ by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hk k
  rw [integral_congr_ae ((F.ae_mem_carrier hW).mono fun x hx ↦ F.setIntegral_norm_apply_sq hW hx),
    ← integral_tsum_of_summable_integral_norm hint (hnorm ▸ F.summable_eigenvalue_sq)]
  simp_rw [hk]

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
    · simpa [φ', ψ, hj, mul_assoc] using
        (F.integrable_eigenfunction_mul_conj i j).const_mul (a * F.eigenvalue i)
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
  · simp_rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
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

/-- On a measurable window, the kernel matrices of a spectral form are positive semidefinite at
almost every tuple of points with respect to `μ` restricted to the window. -/
theorem isAEPSDKernel_restrict (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    IsAEPSDKernel K (μ.restrict W) := by
  refine isAEPSDKernel_iff.2 fun n ↦ ?_
  have : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ.restrict W), ∀ i, x i ∈ F.carrier :=
    ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ.restrict W) i).ae
        (F.ae_mem_carrier hW)
  filter_upwards [this] with x hx
  exact F.posSemidef_submatrix x hx

end SpectralForm

namespace IsDeterminantal

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {W : Set S}
  [SigmaFinite (μ.restrict W)]

/-- **The generating function of the count of a window with a spectral form**: for a
determinantal point process with kernel `K` and a spectral form of `K` on a measurable window `W`
with compact closure, `𝔼 z ^ N(W) = ∏ₖ (1 - (1 - z) λₖ)` for every `z`. -/
theorem integral_pow_count_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (z : 𝕜) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P = ∏' k, (1 - (1 - z) * F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).integral_pow_count_eq_fredholmDet (F.isAEPSDKernel_restrict hW) hW hWc
    (by rw [hWW]; exact (F.lintegral_re_apply_self_lt_top hW).ne) z
  simp only [PointMeasure.count_restrict_self, hWW] at this
  rw [this, F.fredholmDet_mul_eq_tprod hW]

/-- **The generating function of the count of a window with a spectral form, real form**: for
every real `z`, `𝔼 z ^ N(W) = ∏ₖ (1 - λₖ + λₖ z)`, the generating function of a sum of
independent Bernoulli variables with means `λₖ` when every `λₖ` is at most `1`. -/
theorem integral_real_pow_count_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (z : ℝ) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P = ∏' k, (1 - F.eigenvalue k + F.eigenvalue k * z) := by
  have hm : Multipliable fun k ↦ 1 - F.eigenvalue k + F.eigenvalue k * z :=
    (Real.multipliable_one_add_of_summable (F.summable_eigenvalue.mul_right (z - 1))).congr
      fun k ↦ by ring
  have hg : Continuous (RCLike.ofRealAm : ℝ →ₐ[ℝ] 𝕜) := by
    rw [RCLike.ofRealAm_coe]
    exact RCLike.continuous_ofReal
  have hmap := hm.map_tprod _ hg
  simp only [RCLike.ofRealAm_coe] at hmap
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← integral_ofReal, hmap]
  push_cast
  rw [h.integral_pow_count_eq_tprod hW hWc F]
  exact tprod_congr fun k ↦ by ring

/-- **Eigenvalues of a determinantal kernel are at most one**: every eigenvalue of a spectral form
of the kernel of a determinantal point process on a measurable window with compact closure is at
most `1`. -/
theorem eigenvalue_le_one (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (k : ℕ) : F.eigenvalue k ≤ 1 := by
  by_contra! hk
  have := h.isProbabilityMeasure
  -- At `z = 1 - λₖ⁻¹ ∈ (0, 1)` the `k`-th factor of the generating function vanishes, while
  -- `𝔼 z ^ N(W) > 0`.
  set z : ℝ := 1 - (F.eigenvalue k)⁻¹
  have hz : 0 < z := sub_pos.2 (inv_lt_one_of_one_lt₀ hk)
  have h0 := h.integral_real_pow_count_eq_tprod hW hWc F z
  have hk0 : F.eigenvalue k ≠ 0 := (zero_lt_one.trans hk).ne'
  rw [tprod_of_exists_eq_zero ⟨k, by simp only [z, mul_sub, mul_one, mul_inv_cancel₀ hk0]; ring⟩]
    at h0
  have hm : Measurable fun ω ↦ z ^ ((N ω).count W).toNat :=
    (PointMeasure.measurable_comp_toNat_count hW fun n ↦ z ^ n).comp h.measurable
  have hint : Integrable (fun ω ↦ z ^ ((N ω).count W).toNat) P :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ hz.le (sub_le_self _ (inv_nonneg.2 (zero_le_one.trans hk.le))))
  have hpos := (integral_pos_iff_support_of_nonneg (fun ω ↦ by positivity) hint).2
  simp only [Function.support, ne_eq, pow_eq_zero_iff', hz.ne', false_and, not_false_eq_true,
    ofPred_true, measure_univ, zero_lt_one, forall_const] at hpos
  exact hpos.ne' h0

/-- **The mean count of a window with a spectral form** is the sum of the eigenvalues. -/
theorem lintegral_count_eq_tsum (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    ∫⁻ ω, (((N ω).count W).toNat : ℝ≥0∞) ∂P = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).lintegral_count hW hWc
  simp only [PointMeasure.count_restrict_self, hWW] at this
  simp_rw [(N _).natCast_toNat_count hWc, this, F.lintegral_re_apply_self hW]

/-- **The variance of the count of a window with a spectral form** is `∑ₖ λₖ (1 - λₖ)`. -/
theorem variance_count_eq_tsum (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    variance (fun ω ↦ (((N ω).count W).toNat : ℝ)) P =
      ∑' k, F.eigenvalue k * (1 - F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).variance_count (F.isAEPSDKernel_restrict hW) hW hWc
    (by rw [IntegrableOn, hWW]; exact F.integrable_re_apply_self hW)
  simp only [PointMeasure.count_restrict_self, hWW] at this
  rw [this, F.setIntegral_re_apply_self hW, F.setIntegral_setIntegral_norm_sq hW,
    ← F.summable_eigenvalue.tsum_sub F.summable_eigenvalue_sq]
  exact tsum_congr fun k ↦ by ring

/-- **The void probability of a window with a spectral form** is `∏ₖ (1 - λₖ)`. -/
theorem measureReal_count_eq_zero_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    P.real {ω | (N ω).count W = 0} = ∏' k, (1 - F.eigenvalue k) := by
  have hmeas : MeasurableSet {ω | (N ω).count W = 0} :=
    measurableSet_eq_fun ((PointMeasure.measurable_count hW).comp h.measurable) measurable_const
  have hzero (ω : Ω) : (0 : ℝ) ^ ((N ω).count W).toNat =
      {ω | (N ω).count W = 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp [Set.indicator_apply, zero_pow_eq, ENat.toNat_eq_zero, ((N ω).count_lt_top hWc).ne]
  have := h.integral_real_pow_count_eq_tprod hW hWc F 0
  simpa only [mul_zero, add_zero, hzero, integral_indicator_const _ hmeas, smul_eq_mul,
    mul_one] using this

/-- **The count on a window has the law of a sum of independent Bernoulli variables**: for a
determinantal point process with kernel `K` and a spectral form of `K` on a measurable window `W`
with compact closure, every eigenvalue is at most `1`, and the count `N(W)` has generating
function `∏ₖ (1 - λₖ + λₖ z)` on `[0, 1]`, mean `∑ₖ λₖ`, variance `∑ₖ λₖ (1 - λₖ)` and void
probability `∏ₖ (1 - λₖ)`. -/
theorem count_determinantal (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    (∀ k, F.eigenvalue k ≤ 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∫ ω, z ^ ((N ω).count W).toNat ∂P =
        ∏' k, (1 - F.eigenvalue k + F.eigenvalue k * z)) ∧
      ∫⁻ ω, (((N ω).count W).toNat : ℝ≥0∞) ∂P = ∑' k, ENNReal.ofReal (F.eigenvalue k) ∧
      variance (fun ω ↦ (((N ω).count W).toNat : ℝ)) P =
        ∑' k, F.eigenvalue k * (1 - F.eigenvalue k) ∧
      (P {ω | (N ω).count W = 0}).toReal = ∏' k, (1 - F.eigenvalue k) :=
  ⟨h.eigenvalue_le_one hW hWc F, fun z _ ↦ h.integral_real_pow_count_eq_tprod hW hWc F z,
    h.lintegral_count_eq_tsum hW hWc F, h.variance_count_eq_tsum hW hWc F,
    h.measureReal_count_eq_zero_eq_tprod hW hWc F⟩

end IsDeterminantal

end TauCeti
