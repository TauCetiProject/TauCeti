/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Probability.Determinantal.Kernel.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Spectral forms of kernels on windows

A kernel `K : S → S → 𝕜` on a measure space `(S, μ)` has a *spectral form* on a set `W` when,
on a subset of `W` of full measure (the carrier), it is the pointwise sum
`K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` of nonnegative summable eigenvalues `λₖ` and measurable
square-integrable eigenfunctions `φₖ` that are orthonormal in `L²(μ|W)` where `λₖ ≠ 0`. The
expansion holds at every pair of points of the carrier, the diagonal included: this fixes the
kernel on the diagonal, not only up to a null set of pairs, which is what the determinants
`det [K (xᵢ, xⱼ)]` of the theory of determinantal point processes see.

A kernel is a *spectral kernel* (`TauCeti.IsSpectralKernel`) when it has a spectral form on every
bounded window, a measurable set with compact closure. This file proves the two properties of
spectral kernels on which the moment theory of determinantal point processes rests:

* the integral of the diagonal over a window is the sum of the eigenvalues
  (`TauCeti.SpectralForm.lintegral_re_apply_self`), so the diagonal is locally integrable
  (`TauCeti.IsSpectralKernel.isLocallyIntegrableDiagonal`);
* every kernel matrix `[K (xᵢ, xⱼ)]` at points of a carrier is positive semidefinite, as a sum of
  positive semidefinite rank-one matrices (`TauCeti.SpectralForm.posSemidef_submatrix`), so on a
  σ-compact R₁ space with opens-measurable σ-algebra and σ-finite `μ` the kernel matrices are
  positive semidefinite at almost every tuple of points (`TauCeti.IsSpectralKernel.isAEPSDKernel`).

The squared L² norm of a row is `∑ₖ λₖ² ‖φₖ(x)‖²`
(`TauCeti.SpectralForm.setIntegral_norm_apply_sq`). Integrating over the window gives the
Hilbert–Schmidt identity `TauCeti.SpectralForm.setIntegral_setIntegral_norm_sq`.

A spectral form on a window restricts, with the same eigenvalues, to every part of the window
outside which the diagonal vanishes almost everywhere
(`TauCeti.SpectralForm.exists_eigenvalue_eq_of_subset_of_ae_re_apply_self_eq_zero`).

The rank-one kernels `φ(x) conj (φ(y))` of measurable `φ`, square-integrable on bounded windows,
are spectral kernels (`TauCeti.isSpectralKernel_mul_conj`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Assumption 4.2.3
  (p. 51) and (4.2.12) (p. 52).
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2024), Definitions 5.2.10–5.2.11 (pp. 244–245).
-/

public section

noncomputable section

open MeasureTheory Matrix Filter ComplexConjugate
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- A spectral form of the kernel `K` on the set `W`: nonnegative summable eigenvalues,
measurable eigenfunctions in `L²(μ|W)` that are orthonormal where the eigenvalue is nonzero, and
a carrier of full measure in `W` on which `K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` at every pair of
points. -/
structure SpectralForm (K : S → S → 𝕜) (μ : Measure S) (W : Set S) where
  /-- The eigenvalues, with multiplicity. -/
  eigenvalue : ℕ → ℝ
  /-- The eigenfunctions. -/
  eigenfunction : ℕ → S → 𝕜
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalue k
  summable_eigenvalue : Summable eigenvalue
  measurable_eigenfunction : ∀ k, Measurable (eigenfunction k)
  memLp_eigenfunction : ∀ k, MemLp (eigenfunction k) 2 (μ.restrict W)
  orthonormal : ∀ i j, eigenvalue i ≠ 0 → eigenvalue j ≠ 0 →
    ∫ x in W, conj (eigenfunction i x) * eigenfunction j x ∂μ = if i = j then 1 else 0
  /-- A subset of `W` of full measure on which the expansion holds pointwise. -/
  carrier : Set S
  carrier_subset : carrier ⊆ W
  measure_diff_carrier : μ (W \ carrier) = 0
  hasSum : ∀ x ∈ carrier, ∀ y ∈ carrier,
    HasSum (fun k ↦ (eigenvalue k : 𝕜) * eigenfunction k x * conj (eigenfunction k y)) (K x y)

namespace SpectralForm

variable {K : S → S → 𝕜} {μ : Measure S} {W : Set S} (F : SpectralForm K μ W)

/-- Embed a spectral expansion into the complex numbers, keeping the same eigenvalues. -/
theorem exists_toComplex :
    ∃ G : SpectralForm (fun x y ↦ toComplexStarAlgHom 𝕜 (K x y)) μ W,
      G.eigenvalue = F.eigenvalue := by
  exact ⟨{
    eigenvalue := F.eigenvalue
    eigenfunction k x := toComplexStarAlgHom 𝕜 (F.eigenfunction k x)
    eigenvalue_nonneg := F.eigenvalue_nonneg
    summable_eigenvalue := F.summable_eigenvalue
    measurable_eigenfunction k :=
      (continuous_toComplexStarAlgHom 𝕜).measurable.comp (F.measurable_eigenfunction k)
    memLp_eigenfunction k := (isometry_toComplexStarAlgHom 𝕜).lipschitzWith.comp_memLp
      (map_zero _) (F.memLp_eigenfunction k)
    orthonormal i j hi hj := by
      let e := (toComplexStarAlgHom 𝕜).toAlgHom.toLinearMap.toLinearIsometry
        (isometry_toComplexStarAlgHom 𝕜)
      have he (z : 𝕜) : e z = toComplexStarAlgHom 𝕜 z := rfl
      have hint := e.integral_comp_comm (μ := μ.restrict W)
        (fun x ↦ conj (F.eigenfunction i x) * F.eigenfunction j x)
      rw [F.orthonormal i j hi hj] at hint
      simpa only [he, map_mul, starRingEnd_apply, map_star, apply_ite, map_one, map_zero] using hint
    carrier := F.carrier
    carrier_subset := F.carrier_subset
    measure_diff_carrier := F.measure_diff_carrier
    hasSum x hx y hy := by
      have hs := (F.hasSum x hx y hy).map (toComplexStarAlgHom 𝕜) (continuous_toComplexStarAlgHom 𝕜)
      have hr (a : ℝ) : toComplexStarAlgHom 𝕜 (a : 𝕜) = (a : ℂ) :=
        (toComplexStarAlgHom 𝕜).commutes a
      simpa only [Function.comp_def, map_mul, hr, starRingEnd_apply, map_star] using! hs }, rfl⟩

/-- Almost every point of the window lies in the carrier. -/
theorem ae_mem_carrier_of_mem : ∀ᵐ x ∂μ, x ∈ W → x ∈ F.carrier := by
  refine measure_eq_zero_iff_ae_notMem.1 F.measure_diff_carrier |>.mono fun x hx hxW ↦ ?_
  by_contra h
  exact hx ⟨hxW, h⟩

/-- Almost every point of a measurable window lies in the carrier. -/
theorem ae_mem_carrier (hW : MeasurableSet W) : ∀ᵐ x ∂μ.restrict W, x ∈ F.carrier :=
  (ae_restrict_iff' hW).2 F.ae_mem_carrier_of_mem

/-- On the carrier the diagonal is the series `∑ₖ λₖ ‖φₖ(x)‖²` of real numbers. -/
theorem hasSum_apply_self {x : S} (hx : x ∈ F.carrier) :
    HasSum (fun k ↦ ((F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2 : ℝ) : 𝕜)) (K x x) := by
  convert F.hasSum x hx x hx using 2 with k
  rw [mul_assoc, RCLike.mul_conj]
  norm_cast

/-- On the carrier the real part of the diagonal is the series `∑ₖ λₖ ‖φₖ(x)‖²`. -/
theorem hasSum_re_apply_self {x : S} (hx : x ∈ F.carrier) :
    HasSum (fun k ↦ F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2) (RCLike.re (K x x)) := by
  simpa using RCLike.hasSum_re 𝕜 (F.hasSum_apply_self hx)

/-- On the carrier the diagonal is real. -/
theorem ofReal_re_apply_self {x : S} (hx : x ∈ F.carrier) :
    ((RCLike.re (K x x) : ℝ) : 𝕜) = K x x :=
  ((RCLike.hasSum_ofReal 𝕜).2 (F.hasSum_re_apply_self hx)).unique (F.hasSum_apply_self hx)

/-- An eigenfunction with nonzero eigenvalue has unit norm in `L²(μ|W)`, in real form. -/
theorem setIntegral_norm_eigenfunction_sq {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    ∫ x in W, ‖F.eigenfunction k x‖ ^ 2 ∂μ = 1 := by
  have h := F.orthonormal k k hk hk
  simp only [ite_true, integral_conj_mul_self] at h
  exact_mod_cast h

/-- An eigenfunction with nonzero eigenvalue has unit norm in `L²(μ|W)`. -/
theorem lintegral_enorm_eigenfunction_sq {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    ∫⁻ x in W, ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ = 1 := by
  have hi : Integrable (fun x ↦ ‖F.eigenfunction k x‖ ^ 2) (μ.restrict W) :=
    (memLp_two_iff_integrable_sq_norm (F.measurable_eigenfunction k).aestronglyMeasurable).1
      (F.memLp_eigenfunction k)
  rw [← ENNReal.ofReal_one, ← F.setIntegral_norm_eigenfunction_sq hk,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The trace of a spectral form**: the integral of the diagonal over the window is the sum of
the eigenvalues. -/
theorem lintegral_re_apply_self (hW : MeasurableSet W) :
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
  calc ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ
      = ∫⁻ x in W, ∑' k, ENNReal.ofReal (F.eigenvalue k) * ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr_ae ((F.ae_mem_carrier hW).mono fun x hx ↦ ?_)
        dsimp only
        have h := F.hasSum_re_apply_self hx
        rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (F.eigenvalue_nonneg k) (by positivity)) h.summable]
        simp_rw [ENNReal.ofReal_mul (F.eigenvalue_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
    _ = ∑' k, ∫⁻ x in W, ENNReal.ofReal (F.eigenvalue k) * ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ :=
        lintegral_tsum fun k ↦
          (((F.measurable_eigenfunction k).eNorm.pow_const 2).const_mul _).aemeasurable
    _ = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul _ ((F.measurable_eigenfunction k).eNorm.pow_const 2)]
        by_cases hk : F.eigenvalue k = 0
        · simp [hk]
        · rw [F.lintegral_enorm_eigenfunction_sq hk, mul_one]

/-- The integral of the diagonal over the window is finite. -/
theorem lintegral_re_apply_self_lt_top (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞ := by
  rw [F.lintegral_re_apply_self hW,
    ← ENNReal.ofReal_tsum_of_nonneg F.eigenvalue_nonneg F.summable_eigenvalue]
  exact ENNReal.ofReal_lt_top

/-- **Kernel matrices on the carrier are positive semidefinite**: at any family of points of the
carrier, repeated points allowed, `[K (xᵢ, xⱼ)]` is the sum of the positive semidefinite rank-one
matrices `λₖ [φₖ(xᵢ) conj (φₖ(xⱼ))]`. -/
theorem posSemidef_submatrix {ι : Type*} (x : ι → S) (hx : ∀ i, x i ∈ F.carrier) :
    ((Matrix.of K).submatrix x x).PosSemidef := by
  have h : HasSum (fun k ↦ F.eigenvalue k •
      vecMulVec (fun i ↦ F.eigenfunction k (x i)) (star fun i ↦ F.eigenfunction k (x i)))
      ((Matrix.of K).submatrix x x) :=
    Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ by
      simpa [vecMulVec_apply, RCLike.real_smul_eq_coe_mul, mul_assoc]
        using F.hasSum _ (hx i) _ (hx j)
  exact PosSemidef.of_hasSum h fun k ↦
    (posSemidef_vecMulVec_self_star _).smul (F.eigenvalue_nonneg k)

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
        simp only [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal,
          abs_of_nonneg (F.eigenvalue_nonneg k), Real.sqrt_mul (F.eigenvalue_nonneg k),
          Real.sqrt_sq (norm_nonneg _)]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (F.eigenvalue_nonneg k), mul_assoc]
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
  exact (lintegral_ofReal_ne_top_iff_integrable
    (F.aemeasurable_re_apply_self hW).aestronglyMeasurable
    ((F.ae_mem_carrier hW).mono fun x hx ↦ F.re_apply_self_nonneg hx)).mp
    (F.lintegral_re_apply_self_lt_top hW).ne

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

/-- **Parseval's identity for the eigenfunctions**: if the coefficients vanish at zero
eigenvalues in `s`, then `∫_W ‖∑_{k ∈ s} c k conj (φₖ(y))‖² dμ = ∑_{k ∈ s} ‖c k‖²`. -/
theorem setIntegral_norm_sum_mul_conj_sq {c : ℕ → 𝕜} (s : Finset ℕ)
    (hc : ∀ k ∈ s, F.eigenvalue k = 0 → c k = 0) :
    ∫ y in W, ‖∑ k ∈ s, c k * conj (F.eigenfunction k y)‖ ^ 2 ∂μ = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let X (k : ℕ) (y : S) := c k * conj (F.eigenfunction k y)
  have hX (k : ℕ) : MemLp (X k) 2 (μ.restrict W) :=
    (F.memLp_eigenfunction k).star.const_mul (c k)
  rw [integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero (X := X)
    (fun i _ j _ ↦ (hX i).integrable_inner (hX j)) ?_]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [X, norm_mul, RCLike.norm_conj, mul_pow, integral_const_mul]
    by_cases h : F.eigenvalue k = 0
    · simp [hc k hk h]
    · rw [F.setIntegral_norm_eigenfunction_sq h, mul_one]
  · intro i hi j hj hij
    simp_rw [real_inner_eq_re_inner 𝕜]
    rw [integral_re ((hX i).integrable_inner (hX j))]
    by_cases h₁ : F.eigenvalue i = 0
    · simp [X, hc i hi h₁]
    by_cases h₂ : F.eigenvalue j = 0
    · simp [X, hc j hj h₂]
    simp only [X, RCLike.inner_apply, map_mul, RCLike.conj_conj, mul_mul_mul_comm
      (c j) (conj _) (conj (c i))]
    rw [integral_const_mul, F.orthonormal j i h₂ h₁, ite_eq_right hij.symm, mul_zero, map_zero]

/-- **The squared L² norm of a row of a spectral form**: at a point `x` of the carrier of a
measurable window, `∫_W ‖K x y‖² dμ(y) = ∑ₖ λₖ² ‖φₖ(x)‖²`. -/
theorem setIntegral_norm_apply_sq (hW : MeasurableSet W) {x : S} (hx : x ∈ F.carrier) :
    ∫ y in W, ‖K x y‖ ^ 2 ∂μ = ∑' k, F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
  set c : ℕ → 𝕜 := fun k ↦ F.eigenvalue k * F.eigenfunction k x
  have hnc (k : ℕ) : ‖c k‖ ^ 2 = F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
    simp [c, norm_mul, abs_of_nonneg (F.eigenvalue_nonneg k), mul_pow]
  symm
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hpart (n : ℕ) : ∫ y in W, ‖∑ k ∈ Finset.range n, c k * conj (F.eigenfunction k y)‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, F.eigenvalue k ^ 2 * ‖F.eigenfunction k x‖ ^ 2 := by
    rw [F.setIntegral_norm_sum_mul_conj_sq _ (fun k _ hk ↦ by simp [c, hk])]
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
    ← integral_tsum_of_summable_integral_norm hint (hnorm ▸ F.summable_eigenvalue.sq)]
  simp_rw [hk]

/-- On a measurable window, the kernel matrices of a spectral form are positive semidefinite at
almost every tuple of points with respect to `μ` restricted to the window. -/
theorem isAEPSDKernel_restrict (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    IsAEPSDKernel K (μ.restrict W) := by
  refine isAEPSDKernel_iff.2 fun n ↦ ?_
  filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ μ.restrict W)
    fun _ ↦ F.ae_mem_carrier hW] with x hx
  exact F.posSemidef_submatrix x hx

/-- **Restriction of a spectral form**: a spectral form on `W` gives one with the same eigenvalues
on every part `W'` of `W` such that the diagonal of the kernel vanishes almost everywhere on
`W \ W'`. The sets need not be measurable. -/
theorem exists_eigenvalue_eq_of_subset_of_ae_re_apply_self_eq_zero {W' : Set S}
    (hW' : W' ⊆ W)
    (h0 : ∀ᵐ x ∂μ, x ∈ W \ W' → RCLike.re (K x x) = 0) :
    ∃ F' : SpectralForm K μ W', F'.eigenvalue = F.eigenvalue := by
  have hφ (k : ℕ) (hk : F.eigenvalue k ≠ 0) : ∀ᵐ x ∂μ, x ∈ W \ W' → F.eigenfunction k x = 0 := by
    filter_upwards [h0, F.ae_mem_carrier_of_mem] with x hx hxF hxW
    have hsum := F.hasSum_re_apply_self (hxF hxW.1)
    rw [hx hxW, hasSum_zero_iff_of_nonneg
      fun k ↦ mul_nonneg (F.eigenvalue_nonneg k) (sq_nonneg _)] at hsum
    simpa [hk] using congrFun hsum k
  exact ⟨{
    eigenvalue := F.eigenvalue
    eigenfunction := F.eigenfunction
    eigenvalue_nonneg := F.eigenvalue_nonneg
    summable_eigenvalue := F.summable_eigenvalue
    measurable_eigenfunction := F.measurable_eigenfunction
    memLp_eigenfunction := fun k ↦
      (F.memLp_eigenfunction k).mono_measure (Measure.restrict_mono_set _ hW')
    orthonormal := fun i j hi hj ↦ by
      -- the integrand vanishes outside `A`, and `W'` and `W` agree in `A` up to a null set
      let A := {x | F.eigenfunction i x ≠ 0}
      have hA : MeasurableSet A := (F.measurable_eigenfunction i (measurableSet_singleton 0)).compl
      have hset : (A ∩ W' : Set S) =ᵐ[μ] (A ∩ W : Set S) := by
        refine Filter.eventuallyEqSet_iff.2 ((hφ i hi).mono fun x hx ↦
          and_congr_right fun (hxA : F.eigenfunction i x ≠ 0) ↦ ?_)
        exact ⟨fun h ↦ hW' h, fun h ↦ by_contra fun h' ↦ hxA (hx ⟨h, h'⟩)⟩
      have hint (U : Set S) : ∫ x in U, conj (F.eigenfunction i x) * F.eigenfunction j x ∂μ =
          ∫ x in A ∩ U, conj (F.eigenfunction i x) * F.eigenfunction j x ∂μ := by
        rw [← Measure.restrict_restrict hA]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [not_not.1 hx]).symm
      rw [← F.orthonormal i j hi hj, hint W', hint W, Measure.restrict_congr_set hset]
    carrier := F.carrier ∩ W'
    carrier_subset := Set.inter_subset_right
    measure_diff_carrier := measure_mono_null (t := W \ F.carrier)
      (fun x hx ↦ ⟨hW' hx.1, fun h ↦ hx.2 ⟨h, hx.1⟩⟩) F.measure_diff_carrier
    hasSum := fun x hx y hy ↦ F.hasSum x hx.1 y hy.1 }, rfl⟩

end SpectralForm

/-- The rank-one kernel `φ(x) conj (φ(y))` of a measurable `φ`, square-integrable on `W`, has a
spectral form on `W`. -/
theorem nonempty_spectralForm_mul_conj {μ : Measure S} {W : Set S} {φ : S → 𝕜}
    (hφm : Measurable φ) (hφ : MemLp φ 2 (μ.restrict W)) :
    Nonempty (SpectralForm (fun x y ↦ φ x * conj (φ y)) μ W) := by
  set c : ℝ := ∫ x in W, ‖φ x‖ ^ 2 ∂μ with hc_def
  have hi : Integrable (fun x ↦ ‖φ x‖ ^ 2) (μ.restrict W) :=
    (memLp_two_iff_integrable_sq_norm hφm.aestronglyMeasurable).1 hφ
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ by positivity
  -- the normalizing constant `a = c^{-1/2}` satisfies `c a² = 1` when `c ≠ 0`
  set a : 𝕜 := (((Real.sqrt c)⁻¹ : ℝ) : 𝕜)
  have ha : c ≠ 0 → c * ‖a‖ ^ 2 = 1 := fun h ↦ by
    simp [a, Real.sq_sqrt hc, h]
  refine ⟨{
    eigenvalue := fun k ↦ if k = 0 then c else 0
    eigenfunction := fun _ x ↦ a * φ x
    eigenvalue_nonneg := fun k ↦ by split_ifs <;> simp [hc]
    summable_eigenvalue := (hasSum_ite_eq 0 c).summable
    measurable_eigenfunction := fun _ ↦ measurable_const.mul hφm
    memLp_eigenfunction := fun _ ↦ hφ.const_mul a
    orthonormal := fun i j hi' hj' ↦ ?_
    carrier := {x | x ∈ W ∧ (c = 0 → φ x = 0)}
    carrier_subset := fun _ hx ↦ hx.1
    measure_diff_carrier := ?_
    hasSum := fun x hx y _ ↦ ?_ }⟩
  · obtain rfl : i = 0 := by by_contra h; simp [h] at hi'
    obtain rfl : j = 0 := by by_contra h; simp [h] at hj'
    have hc0 : c ≠ 0 := by simpa using hi'
    simp only [ite_true, integral_conj_mul_self]
    simp_rw [norm_mul, mul_pow, integral_const_mul, ← hc_def]
    exact_mod_cast (mul_comm _ c).trans (ha hc0)
  · by_cases hc0 : c = 0
    · have hae : (fun x ↦ ‖φ x‖ ^ 2) =ᵐ[μ.restrict W] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hi).1 hc0
      have hnull : μ.restrict W {x | φ x = 0}ᶜ = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with x hx
        simpa using hx
      rw [Measure.restrict_apply (measurableSet_eq_fun hφm measurable_const).compl] at hnull
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      exact ⟨fun h ↦ hx.2 ⟨hx.1, fun _ ↦ h⟩, hx.1⟩
    · exact measure_mono_null (fun x hx ↦ hx.2 ⟨hx.1, fun h ↦ (hc0 h).elim⟩) measure_empty
  · convert hasSum_ite_eq 0 ((c : 𝕜) * (a * φ x) * conj (a * φ y)) using 1
    · ext k
      split_ifs <;> simp
    · by_cases hc0 : c = 0
      · simp [hx.2 hc0]
      · have h1 : (c : 𝕜) * (a * conj a) = 1 := by
          rw [RCLike.mul_conj]
          exact_mod_cast ha hc0
        rw [map_mul]
        linear_combination -(φ x * conj (φ y)) * h1

variable [TopologicalSpace S]

/-- A kernel is a *spectral kernel* for `μ` if it has a spectral form on every bounded window, a
measurable set with compact closure. On the carrier of each window it is equal to its spectral
expansion, the diagonal included. -/
def IsSpectralKernel (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → Nonempty (SpectralForm K μ W)

variable {K : S → S → 𝕜} {μ : Measure S}

/-- The defining property of a spectral kernel, usable without unfolding the predicate. -/
theorem isSpectralKernel_iff :
    IsSpectralKernel K μ ↔
      ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → Nonempty (SpectralForm K μ W) :=
  (Iff.rfl)

/-- A spectral kernel has a locally integrable diagonal: its integral over a bounded window is
the sum of the eigenvalues of a spectral form there. -/
theorem IsSpectralKernel.isLocallyIntegrableDiagonal (hK : IsSpectralKernel K μ) :
    IsLocallyIntegrableDiagonal K μ :=
  isLocallyIntegrableDiagonal_iff.2 fun W hW hWc ↦
    (hK W hW hWc).some.lintegral_re_apply_self_lt_top hW

/-- **The kernel matrices of a spectral kernel are almost everywhere positive semidefinite.**
On a σ-compact R₁ space with opens-measurable σ-algebra and σ-finite `μ`, the kernel matrices
of a spectral kernel are positive semidefinite at almost every tuple of points. -/
theorem IsSpectralKernel.isAEPSDKernel [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] (hK : IsSpectralKernel K μ) : IsAEPSDKernel K μ := by
  refine isAEPSDKernel_iff.2 fun n ↦ ?_
  let W : ℕ → Set S := fun m ↦ closure (compactCovering S m)
  have hWc : ∀ m, IsCompact (closure (W m)) := fun m ↦ by
    simpa [W, closure_closure] using (isCompact_compactCovering S m).closure
  let F : ∀ m, SpectralForm K μ (W m) := fun m ↦
    (hK (W m) isClosed_closure.measurableSet (hWc m)).some
  have hcarrier : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ∀ m i, x i ∈ W m → x i ∈ (F m).carrier :=
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae (F m).ae_mem_carrier_of_mem
  filter_upwards [hcarrier] with x hx
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, x i ∈ W m := by
    refine (eventually_all.2 fun i ↦ ?_).exists (f := atTop)
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 (iUnion_compactCovering S ▸ Set.mem_univ (x i))
    exact eventually_atTop.2 ⟨m₀, fun m hm ↦ subset_closure (compactCovering_subset S hm hm₀)⟩
  exact (F m).posSemidef_submatrix x fun i ↦ hx m i (hm i)

/-- The rank-one kernel `φ(x) conj (φ(y))` of a measurable `φ` that is square-integrable on every
bounded window is a spectral kernel. -/
theorem isSpectralKernel_mul_conj {φ : S → 𝕜} (hφm : Measurable φ)
    (hφ : ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → MemLp φ 2 (μ.restrict W)) :
    IsSpectralKernel (fun x y ↦ φ x * conj (φ y)) μ := fun W hW hWc ↦
  nonempty_spectralForm_mul_conj hφm (hφ W hW hWc)

end TauCeti
