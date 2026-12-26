/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Bochner.Gaussian.Measure
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
import TauCeti.Analysis.InnerProductSpace.RegularSimplex
import TauCeti.Analysis.PositiveDefinite.Integral
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.Analysis.PositiveDefinite.RealValued
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Schoenberg's theorem on completely monotone functions of the squared norm

By Bernstein's theorem a continuous completely monotone function `f` on `[0, ∞)` is a mixture of
the exponentials `t ↦ e^{−rt}`, so `x ↦ f(‖x‖²)` is a mixture of the Gaussians `e^{−r‖x‖²}` and
hence positive definite on any real inner product space. Since `t ↦ e^{−c√t}` is completely
monotone for `c ≥ 0`, the exponential covariance `x ↦ e^{−c‖x‖}` is positive definite as well.
If `f` is not constant, the representing measure gives positive mass to `(0, ∞)`, where every
Gaussian is strictly positive definite, and then `f(‖x − y‖²)` is a strictly positive definite
kernel.

Conversely, let `ψ(‖x − y‖²)` be positive semidefinite on `ℝ^d` for every `d`. The vertices of
regular simplices in high dimension show that `ψ ≥ 0`. Two copies of `ℝ^d` at distance `√h` in
`ℝ^{d+1}`, with opposite coefficients, show that `ψ(t) − ψ(t + h)` again gives a positive
semidefinite kernel on every `ℝ^d` for every step `h ≥ 0`. By induction all the forward
differences of `ψ` with nonnegative steps alternate in sign, which for `ψ` continuous at `0`
characterizes complete monotonicity. This is Schoenberg's theorem. Continuity at `0` cannot be
dropped: `ψ(0) = 0` and `ψ(t) = e^{−t}` for `t > 0` defines a function that is completely monotone
on `(0, ∞)`, but at two points its matrix is indefinite.

## Main results

* `TauCeti.isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi`:
  `x ↦ f(‖x‖²)` is positive definite for a continuous completely monotone `f`.
* `TauCeti.isPositiveDefiniteSub_exp_neg_mul_norm`: `x ↦ e^{−c‖x‖}` is positive definite for
  `c ≥ 0`.
* `TauCeti.IsContinuousCompletelyMonotoneOnIoi.posDef_sq_norm`: `f(‖x − y‖²)` is strictly positive
  definite for a nonconstant continuous completely monotone `f`.
* `TauCeti.neg_div_le_of_posSemidef_sq_norm`: if `ψ(‖x − y‖²)` is positive semidefinite on `ℝ^d`,
  `d ≥ 1`, then `ψ ≥ −ψ(0)/d` on `[0, ∞)`.
* `Matrix.PosSemidef.neg_fwdDiff_sq_norm`: a kernel `ψ(‖x − y‖²)` that is positive semidefinite
  on `ℝ^{d+1}` gives, for every `h ≥ 0`, the positive semidefinite kernel
  `ψ(‖x − y‖²) − ψ(‖x − y‖² + h)` on `ℝ^d`.
* `TauCeti.isDifferenceCompletelyMonotone_of_posSemidef_sq_norm`: if `ψ(‖x − y‖²)` is positive
  semidefinite on every `ℝ^d`, the forward differences of `ψ` with nonnegative steps alternate in
  sign.
* `TauCeti.posSemidef_sq_norm_iff`, `TauCeti.posDef_sq_norm_iff`: **Schoenberg's theorem**, in the
  semidefinite and in the strict form.

The first result and its proof follow `MSSS/RandomFields/Isotropic.lean`, the second
`MSSS/RandomFields/SpaceTime.lean`, of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* E. Spodarev (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, Theorem 9.14.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorems 7.13
  and 7.14, pp. 93–95.
* I. J. Schoenberg, *Metric spaces and completely monotone functions*, Annals of Mathematics 39
  (1938), 811–841.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder NNReal

namespace TauCeti

/-- A continuous completely monotone function of the squared norm is positive definite on a real
inner product space: by Bernstein's theorem it is a mixture of the Gaussians `e^{−r‖x‖²}`. -/
theorem isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    IsPositiveDefiniteSub fun x : E ↦ (f (‖x‖ ^ 2) : ℂ) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hf
  have := hμ.isFiniteMeasure
  have hpd (r : ℝ≥0) : IsPositiveDefiniteSub fun x : E ↦
      ((Real.exp (-(‖x‖ ^ 2 * (r : ℝ))) : ℝ) : ℂ) := by
    apply isPositiveDefiniteSub_iff_posSemidef.mpr
    -- the Gaussian lemma writes the exponent as `r ‖a - b‖²`
    have h (a b : E) : ((Real.exp (-(‖a - b‖ ^ 2 * (r : ℝ))) : ℝ) : ℂ) =
        Complex.exp (-((r : ℝ) * ‖a - b‖ ^ 2 : ℝ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    simp only [h]
    exact posSemidef_cexp_neg_mul_sq_norm (V := E) r.coe_nonneg
  convert isPositiveDefiniteSub_integral (μ := μ) hpd
    (fun x ↦ (integrable_exp_neg_mul μ (sq_nonneg ‖x‖)).ofReal) using 2 with x
  rw [hμ.eq_laplaceTransform (sq_nonneg _), laplaceTransform_apply, integral_complex_ofReal]

/-- The exponential covariance `x ↦ e^{−c‖x‖}`, `c ≥ 0`, is positive definite on a real inner
product space: `t ↦ e^{−c√t}` is continuous completely monotone. -/
theorem isPositiveDefiniteSub_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveDefiniteSub fun x : E ↦ (Real.exp (-c * ‖x‖) : ℂ) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using
    isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi (E := E) hcm

/-! ### Strict positive definiteness of nonconstant mixtures -/

/-- **Schoenberg's theorem, strict sufficiency.** If `f` is continuous on `[0, ∞)`, completely
monotone on `(0, ∞)` and not constant on `[0, ∞)`, then the kernel `f (‖x - y‖²)` is strictly
positive definite on every real inner product space. Wendland, *Scattered Data Approximation*,
Theorem 7.14. -/
theorem IsContinuousCompletelyMonotoneOnIoi.posDef_sq_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : ℝ → ℝ} (hf : IsContinuousCompletelyMonotoneOnIoi f)
    (hne : ∃ t, 0 ≤ t ∧ f t ≠ f 0) :
    Matrix.PosDef fun x y : V ↦ f (‖x - y‖ ^ 2) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hf
  have := hμ.isFiniteMeasure
  let M (r : ℝ≥0) : Matrix V V ℝ := fun x y ↦ Real.exp (-(r * ‖x - y‖ ^ 2))
  have hpos : μ {r | (M r).PosDef} ≠ 0 := fun h0 ↦ by
    -- otherwise `μ` is concentrated at `0`, and `f` is constant
    obtain ⟨t, ht, hft⟩ := hne
    refine hft ?_
    rw [hμ.eq_laplaceTransform ht, hμ.eq_laplaceTransform le_rfl, laplaceTransform_apply,
      laplaceTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r hr
    have hr0 : r = 0 := by
      by_contra hr0
      exact hr (posDef_exp_neg_mul_sq_norm (V := V) (NNReal.coe_pos.2 (pos_of_ne_zero hr0)))
    simp [hr0]
  have h := posDef_integral (M := M)
    (ae_of_all _ fun r ↦ posSemidef_exp_neg_mul_sq_norm (V := V) r.coe_nonneg)
    (fun x y ↦ by
      simpa only [M, mul_comm] using integrable_exp_neg_mul μ (sq_nonneg ‖x - y‖)) hpos
  refine (congrArg Matrix.PosDef ?_).mp h
  ext x y
  rw [Matrix.of_apply, hμ.eq_laplaceTransform (sq_nonneg _), laplaceTransform_apply]
  simp only [M, mul_comm]

/-! ### The converse: positive definiteness in every dimension -/

/-- **The simplex bound**: if `ψ (‖x - y‖²)` is positive semidefinite on `ℝ^d`, `d ≥ 1`, then
`ψ ≥ -ψ(0)/d` on `[0, ∞)`. The `d + 1` vertices of a regular simplex with edge `√t` give
`(d + 1) (ψ(0) + d ψ(t)) ≥ 0`. -/
theorem neg_div_le_of_posSemidef_sq_norm {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (h : Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦ ψ (‖x - y‖ ^ 2)) {t : ℝ}
    (ht : 0 ≤ t) : -(ψ 0 / d) ≤ ψ t := by
  obtain ⟨x, hx⟩ := EuclideanSpace.exists_pairwise_dist_eq d (Real.sqrt_nonneg t)
  have hdist (i j : Fin (d + 1)) :
      ψ (‖x i - x j‖ ^ 2) = ψ t + if i = j then ψ 0 - ψ t else 0 := by
    split_ifs with hij
    · simp [hij]
    · rw [← dist_eq_norm, hx hij, Real.sq_sqrt ht, add_zero]
  have hM : (Matrix.of fun i j ↦ ψ (‖x i - x j‖ ^ 2)).PosSemidef := h.submatrix x
  have hsum : 0 ≤ ((d : ℝ) + 1) * (ψ 0 + d * ψ t) := by
    convert hM.sum_entries_nonneg using 1
    simp only [Matrix.of_apply, hdist, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h₁ : 0 ≤ ψ 0 + d * ψ t := (mul_nonneg_iff_of_pos_left (by positivity)).1 hsum
  rw [← neg_div, div_le_iff₀' (by exact_mod_cast hd)]
  linarith

/-- If `ψ (‖x - y‖²)` is positive semidefinite on `ℝ^{d+1}` and `h ≥ 0`, then the kernel
`ψ (‖x - y‖²) - ψ (‖x - y‖² + h)` is positive semidefinite on `ℝ^d`: up to the factor `2` it is the
kernel on `ℝ^{d+1}` at two parallel copies of `ℝ^d` at distance `√h`, with opposite signs. -/
theorem _root_.Matrix.PosSemidef.neg_fwdDiff_sq_norm {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ (‖x - y‖ ^ 2)) {h : ℝ}
    (hh : 0 ≤ h) :
    Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦ -fwdDiff h ψ (‖x - y‖ ^ 2) := by
  let e (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.cons a x)
  have he (a b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
      ‖e a x - e b y‖ ^ 2 = ‖x - y‖ ^ 2 + (a - b) ^ 2 := by
    simp [e, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_comm]
  let v (x : EuclideanSpace ℝ (Fin d)) :=
    hψ.kolmogorovFeature (e 0 x) - hψ.kolmogorovFeature (e √h x)
  refine (congrArg Matrix.PosSemidef ?_).mp
    ((Matrix.posSemidef_gram ℝ v).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  ext x y
  simp only [Matrix.smul_apply, Matrix.gram_apply, v, inner_sub_left, inner_sub_right,
    hψ.inner_kolmogorovFeature, he, fwdDiff, sub_self, zero_sub, sub_zero, neg_sq,
    Real.sq_sqrt hh, smul_eq_mul]
  ring_nf

/-- **Schoenberg's theorem, necessity.** If `ψ (‖x - y‖²)` is positive semidefinite on `ℝ^d` for
every `d`, then `ψ` is completely monotone on `[0, ∞)` in the finite-difference sense. No
continuity is assumed. -/
theorem isDifferenceCompletelyMonotone_of_posSemidef_sq_norm {ψ : ℝ → ℝ}
    (h : ∀ d, Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦ ψ (‖x - y‖ ^ 2)) :
    IsDifferenceCompletelyMonotone ψ := by
  rw [isDifferenceCompletelyMonotone_iff]
  intro l hl t ht
  induction l generalizing ψ with
  | nil =>
    have hlim : Filter.Tendsto (fun d : ℕ ↦ -(ψ 0 / d)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (ψ 0)).neg
    simpa using le_of_tendsto hlim <| (Filter.eventually_ge_atTop 1).mono fun d hd ↦
      neg_div_le_of_posSemidef_sq_norm hd (h d) ht
  | cons a l ih =>
    have := ih (ψ := fun t ↦ -fwdDiff a ψ t)
      (fun d ↦ (h (d + 1)).neg_fwdDiff_sq_norm (hl a (by simp)))
      fun k hk ↦ hl k (List.mem_cons_of_mem a hk)
    rw [fwdDiffList_neg] at this
    rwa [fwdDiffList_cons_eq_fwdDiffList_fwdDiff, List.length_cons, pow_succ, mul_assoc,
      neg_one_mul]

/-- **Schoenberg's theorem.** For `ψ` right-continuous at `0`, the kernel `ψ (‖x - y‖²)` is
positive semidefinite on `ℝ^d` for every `d` exactly when `ψ` is completely monotone on `(0, ∞)`.
Wendland, *Scattered Data Approximation*, Theorem 7.13. -/
theorem posSemidef_sq_norm_iff (ψ : ℝ → ℝ) (hψ : ContinuousWithinAt ψ (Ici 0) 0) :
    (∀ d, Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦ ψ (‖x - y‖ ^ 2)) ↔
      IsCompletelyMonotoneOnIoi ψ := by
  refine ⟨fun h ↦ ((isDifferenceCompletelyMonotone_of_posSemidef_sq_norm
    h).isContinuousCompletelyMonotoneOnIoi hψ).isCompletelyMonotoneOnIoi, fun h d ↦ ?_⟩
  exact (isPositiveDefiniteSub_ofReal_iff_posSemidef
    (C := fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (‖x‖ ^ 2))).1
    (isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi
      (h.isContinuousCompletelyMonotoneOnIoi hψ))

/-- **Schoenberg's theorem, strict form.** For `ψ` right-continuous at `0`, the kernel
`ψ (‖x - y‖²)` is strictly positive definite on `ℝ^d` for every `d` exactly when `ψ` is completely
monotone on `(0, ∞)` and not constant on `[0, ∞)`. Wendland, *Scattered Data Approximation*,
Theorem 7.14. -/
theorem posDef_sq_norm_iff (ψ : ℝ → ℝ) (hψ : ContinuousWithinAt ψ (Ici 0) 0) :
    (∀ d, Matrix.PosDef fun x y : EuclideanSpace ℝ (Fin d) ↦ ψ (‖x - y‖ ^ 2)) ↔
      IsCompletelyMonotoneOnIoi ψ ∧ ∃ t, 0 ≤ t ∧ ψ t ≠ ψ 0 := by
  refine ⟨fun h ↦ ⟨(posSemidef_sq_norm_iff ψ hψ).1 fun d ↦ (h d).posSemidef, ?_⟩,
    fun ⟨h, hne⟩ d ↦ (h.isContinuousCompletelyMonotoneOnIoi hψ).posDef_sq_norm hne⟩
  by_contra! hc
  -- the Gram matrix of a constant kernel at two points is singular
  let x (i : Fin 2) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (i : ℝ)
  have hx : Function.Injective x := fun i j hij ↦ by
    simpa [x, Fin.ext_iff] using congrArg (fun v ↦ v 0) hij
  have hM : (Matrix.of fun i j ↦ ψ (‖x i - x j‖ ^ 2)).PosDef := (h 1).submatrix hx
  have hdet := hM.det_pos
  simp [Matrix.det_fin_two, hc _ (sq_nonneg _)] at hdet

end TauCeti
