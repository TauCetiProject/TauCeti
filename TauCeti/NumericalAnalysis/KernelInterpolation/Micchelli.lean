/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.NumericalAnalysis.KernelInterpolation.ConditionallyPositiveDefinite
public import Mathlib.Algebra.Group.ForwardDiff
import TauCeti.Analysis.Bochner.Gaussian.Measure
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IntervalIntegral.ForwardMean
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PositiveDefinite.CompletelyMonotone
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Micchelli's theorem: conditionally positive definite radial kernels

Let `φ` be continuous on `[0, ∞)`. Micchelli's theorem says that the kernel `φ (‖x - y‖²)` is
conditionally positive semidefinite of order `m` on `ℝᵈ` for every `d` exactly when `φ` is `m` times
continuously differentiable on `(0, ∞)` and `(-1) ^ m φ⁽ᵐ⁾` is completely monotone there
(`TauCeti.isCondPosSemidef_sq_norm_iff`). In that case the kernel is conditionally positive definite
of order `m` unless `φ` agrees on `[0, ∞)` with a polynomial of degree at most `m`
(`TauCeti.isCondPosDef_of_completelyMonotone`). For `m = 0` this is Schoenberg's theorem
`TauCeti.posSemidef_sq_norm_iff`.

## Proof of sufficiency

By the theorem of Hausdorff, Bernstein and Widder, `(-1) ^ m φ⁽ᵐ⁾` is the Laplace transform of a
measure `μ` on `[0, ∞)`, which may be infinite. For `ε > 0` the shift `t ↦ φ (t + ε)` is smooth up
to `0`, and integrating `m` times from `0` gives, for `t ≥ 0`,
`φ (t + ε) = q t + ∫ p, e ^ (-ε p) R p t ∂μ` with a polynomial `q` of degree `< m` and
`p ^ m R p t = e ^ (-p t) + (a polynomial of degree < m in t)`. The side conditions on the
coefficient vector `c` annihilate the polynomials of degree `< m` in `‖x - y‖²`, so for `p > 0` the
quadratic form `G p` of `R p (‖x - y‖²)` at `c` is `p ^ (-m)` times that of the Gaussian kernel,
which is positive for `c ≠ 0`; and `G 0 ≥ 0` by continuity. Hence the form of `φ (‖x - y‖² + ε)` is
`∫ p, e ^ (-ε p) G p ∂μ ≥ 0`. It increases as `ε` decreases to `0`, and its limit is the form of
`φ (‖x - y‖²)`. If this is `0`, then `μ` has no mass on `(0, ∞)`, and then `φ` is a polynomial of
degree at most `m`.

## Proof of necessity

The proof is by induction on `m`, starting from Schoenberg's theorem. Let `φ (‖x - y‖²)` be
conditionally positive semidefinite of order `m + 1` on every `ℝᵈ`, and let `h ≥ 0`. If `c`
annihilates the polynomials of degree `< m` on `ℝᵈ`, then `c` and `-c` on two parallel copies of
`ℝᵈ` in `ℝᵈ⁺¹` at distance `√h` annihilate together those of degree `< m + 1`. Hence
`φ t - φ (t + h)` gives a conditionally positive semidefinite kernel of order `m`. So does its mean
over `h ∈ [0, 1]`, which is `φ t - ∫ u in t..t + 1, φ u` and is therefore smooth on `(0, ∞)`. The
integral has one more derivative than `φ`, so `φ` is smooth. The derivatives of
`(-1) ^ m (φ - φ (· + h))⁽ᵐ⁾` alternate in sign for every `h > 0`, and with them those of
`(-1) ^ (m + 1) φ⁽ᵐ⁺¹⁾`.

## Main results

* `TauCeti.isCondPosSemidef_sq_norm_iff`: Micchelli's theorem.
* `TauCeti.isCondPosSemidef_of_completelyMonotone`: its sufficiency half.
* `TauCeti.contDiffOn_and_isCompletelyMonotoneOnIoi_of_isCondPosSemidef`: its necessity half, with
  smoothness of `φ` on `(0, ∞)` as part of the conclusion.
* `TauCeti.IsCondPosSemidef.neg_fwdDiff_sq_norm`: the differences `φ t - φ (t + h)` lower the order
  and the dimension by one.
* `TauCeti.isCondPosDef_of_completelyMonotone`: the definite form of the sufficiency half.
* `TauCeti.isCondPosDef_of_iteratedDeriv_eq`: the definite form when `(-1) ^ m φ⁽ᵐ⁾` is a known
  nonconstant completely monotone function on `(0, ∞)`.

## References

* C. A. Micchelli, *Interpolation of scattered data: distance matrices and conditionally positive
  definite functions*, Constructive Approximation 2 (1986), 11–22.
* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics 17, Cambridge University Press, 2004, Theorem 8.19, p. 113, and Corollary 8.20,
  p. 115.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Polynomial Topology

namespace TauCeti

/-! ### The iterated integrals of the exponential -/

/-- The `m`-fold iterated integral from `0` of `t ↦ e ^ (-p t)`, with the sign `(-1) ^ m`. Its
`m`-th derivative in `t` is `(-1) ^ m e ^ (-p t)`, and its derivatives of lower order vanish at
`0`. -/
private noncomputable def expRemainder : ℕ → ℝ → ℝ → ℝ
  | 0, p, t => Real.exp (-(p * t))
  | m + 1, p, t => -∫ u in (0)..t, expRemainder m p u

/-- The iterated integrals are jointly continuous in `p` and `t`. -/
private theorem continuous_expRemainder (m : ℕ) :
    Continuous fun z : ℝ × ℝ ↦ expRemainder m z.1 z.2 := by
  induction m with
  | zero => simp only [expRemainder]; fun_prop
  | succ m ih =>
    simp only [expRemainder]
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : ℝ × ℝ) u ↦ expRemainder m z.1 u) ?_ continuous_snd).neg
    exact ih.comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ ↦ (w.1.1, w.2))

/-- For `p, t ≥ 0` the `m`-fold iterated integral is at most `t ^ m` in absolute value. -/
private theorem abs_expRemainder_le (m : ℕ) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    |expRemainder m p t| ≤ t ^ m := by
  induction m generalizing t with
  | zero =>
    rw [expRemainder, Real.abs_exp, pow_zero, Real.exp_le_one_iff, neg_nonpos]
    positivity
  | succ m ih =>
    rw [expRemainder, abs_neg, pow_succ]
    have hle : ∀ u ∈ uIoc 0 t, ‖expRemainder m p u‖ ≤ t ^ m := fun u hu ↦ by
      rw [uIoc_of_le ht] at hu
      exact (ih hu.1.le).trans (pow_le_pow_left₀ hu.1.le hu.2 m)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using
      intervalIntegral.norm_integral_le_of_norm_le_const hle

/-- At `p = 0` the iterated integral is a monomial. -/
private theorem exists_expRemainder_zero (m : ℕ) :
    ∃ a : ℝ, ∀ t, expRemainder m 0 t = a * t ^ m := by
  induction m with
  | zero => exact ⟨1, fun t ↦ by simp [expRemainder]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨-(a / (m + 1)), fun t ↦ ?_⟩
    simp only [expRemainder, ha, intervalIntegral.integral_const_mul, integral_pow]
    ring

/-! ### The Taylor expansion with a Laplace transform as remainder -/

/-- The iterated integrals are integrable in `p` against an integrable density. -/
private theorem integrable_mul_expRemainder {μ : Measure ℝ≥0} {w : ℝ≥0 → ℝ}
    (hw : Integrable w μ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℝ≥0 ↦ w p * expRemainder m p t) μ := by
  have hcont : Continuous fun p : ℝ≥0 ↦ expRemainder m p t :=
    (continuous_expRemainder m).comp (by fun_prop : Continuous fun p : ℝ≥0 ↦ ((p : ℝ), t))
  have hbound : ∀ᵐ p : ℝ≥0 ∂μ, ‖expRemainder m p t‖ ≤ t ^ m :=
    ae_of_all _ fun p ↦ abs_expRemainder_le m p.coe_nonneg ht
  exact hw.mul_bdd hcont.aestronglyMeasurable hbound

/-- Integration in `t` raises the order of the remainder. -/
private theorem integral_integral_mul_expRemainder {μ : Measure ℝ≥0} [SFinite μ]
    {w : ℝ≥0 → ℝ} (hw : Integrable w μ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0)..t, ∫ p : ℝ≥0, w p * expRemainder m p u ∂μ =
      -∫ p : ℝ≥0, w p * expRemainder (m + 1) p t ∂μ := by
  rw [intervalIntegral_integral_swap (f := fun u p ↦ w p * expRemainder m p u)]
  · simp only [expRemainder, intervalIntegral.integral_const_mul, mul_neg, integral_neg, neg_neg]
  · rw [uIoc_of_le ht]
    have h1 : Integrable (fun z : ℝ × ℝ≥0 ↦ (1 : ℝ) * w z.2)
        ((volume.restrict (Ioc 0 t)).prod μ) :=
      Integrable.mul_prod (integrable_const 1) hw
    simp only [one_mul] at h1
    refine h1.mul_bdd (c := t ^ m) ((continuous_expRemainder m).comp
      (by fun_prop : Continuous fun z : ℝ × ℝ≥0 ↦ ((z.2 : ℝ), z.1))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with z hz
    exact (abs_expRemainder_le m z.2.coe_nonneg hz.1.le).trans (pow_le_pow_left₀ hz.1.le hz.2 m)

/-- If `(-1) ^ m ψ⁽ᵐ⁾` is on `[0, ∞)` the Laplace transform of a measure with density `w`, then `ψ`
is there a polynomial of degree `< m` plus the integral of the `m`-fold iterated integrals. -/
private theorem exists_eq_sum_add_integral_expRemainder {μ : Measure ℝ≥0} [SFinite μ]
    {w : ℝ≥0 → ℝ} (hw : Integrable w μ) (m : ℕ) {a : ℝ} (ha : a < 0) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ m ψ (Ioi a))
    (h : ∀ t, 0 ≤ t → (-1) ^ m * iteratedDeriv m ψ t = ∫ p : ℝ≥0, w p * Real.exp (-(p * t)) ∂μ) :
    ∃ b : ℕ → ℝ, ∀ t, 0 ≤ t →
      ψ t = ∑ j ∈ Finset.range m, b j * t ^ j + ∫ p : ℝ≥0, w p * expRemainder m p t ∂μ := by
  induction m generalizing ψ with
  | zero => exact ⟨0, fun t ht ↦ by simpa [expRemainder] using h t ht⟩
  | succ m ih =>
    have hd : ContDiffOn ℝ m (deriv ψ) (Ioi a) :=
      hψ.deriv_of_isOpen isOpen_Ioi (by norm_cast)
    obtain ⟨b, hb⟩ := ih (ψ := fun t ↦ -deriv ψ t) hd.neg fun t ht ↦ by
      rw [iteratedDeriv_fun_neg, ← iteratedDeriv_succ', ← h t ht, pow_succ]
      ring
    refine ⟨fun j ↦ if j = 0 then ψ 0 else -(b (j - 1) / j), fun t ht ↦ ?_⟩
    have hsub : Icc 0 t ⊆ Ioi a := fun u hu ↦ ha.trans_le hu.1
    have hftc : ∫ u in (0)..t, deriv ψ u = ψ t - ψ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
      · rw [uIcc_of_le ht] at hu
        exact ((hψ.differentiableOn (by simp)).differentiableAt
          (Ioi_mem_nhds (hsub hu))).hasDerivAt
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht]
        exact hd.continuousOn.mono hsub
    have hcont : ContinuousOn (fun u ↦ -deriv ψ u) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (hd.continuousOn.mono hsub).neg
    have hrem : -∫ p : ℝ≥0, w p * expRemainder (m + 1) p t ∂μ =
        -(ψ t - ψ 0) - ∑ j ∈ Finset.range m, b j * (t ^ (j + 1) / (j + 1)) := by
      rw [← integral_integral_mul_expRemainder hw m ht]
      calc ∫ u in (0)..t, ∫ p : ℝ≥0, w p * expRemainder m p u ∂μ
          = ∫ u in (0)..t, (-deriv ψ u - ∑ j ∈ Finset.range m, b j * u ^ j) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le ht] at hu
            exact (sub_eq_of_eq_add' (hb u hu.1)).symm
        _ = _ := by
            rw [intervalIntegral.integral_sub hcont.intervalIntegrable
              (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg,
              hftc, intervalIntegral.integral_finsetSum fun j _ ↦
                Continuous.intervalIntegrable (by fun_prop) _ _]
            simp [integral_pow]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      Nat.cast_add_one]
    have hsum : ∑ i ∈ Finset.range m, -(b i / (i + 1)) * t ^ (i + 1) =
        -∑ j ∈ Finset.range m, b j * (t ^ (j + 1) / (j + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    linarith

/-- For `p ≥ 0`, `p ^ m` times the `m`-fold iterated integral of `t ↦ e ^ (-p t)` differs from
`e ^ (-p t)` by a polynomial in `t` of degree `< m`. -/
private theorem exists_exp_eq_sum_add_expRemainder (m : ℕ) (p : ℝ≥0) :
    ∃ b : ℕ → ℝ, ∀ t, 0 ≤ t →
      Real.exp (-(p * t)) =
        ∑ j ∈ Finset.range m, b j * t ^ j + (p : ℝ) ^ m * expRemainder m p t := by
  -- this is the expansion of `t ↦ e ^ (-p t)` itself, for the Dirac mass at `p`
  have h := exists_eq_sum_add_integral_expRemainder (μ := Measure.dirac p)
    (w := fun _ ↦ (p : ℝ) ^ m) (integrable_const _) m (a := -1) (by norm_num)
    (ψ := fun t ↦ Real.exp (-(p * t))) (by fun_prop) fun t _ ↦ by
      simp only [← neg_mul]
      rw [iteratedDeriv_exp_const_mul, integral_dirac, ← mul_assoc, ← mul_pow]
      simp
  simpa only [integral_dirac] using h

/-! ### The quadratic form of a radial kernel -/

section Form

variable {d m : ℕ} {c : EuclideanSpace ℝ (Fin d) →₀ ℝ}

/-- The quadratic form at `c` of the kernel `f (‖x - y‖²)`. -/
private noncomputable def radialForm (c : EuclideanSpace ℝ (Fin d) →₀ ℝ) (f : ℝ → ℝ) : ℝ :=
  c.sum fun x a ↦ c.sum fun y b ↦ a * f (‖x - y‖ ^ 2) * b

/-- The form as a double sum over the support of `c`. -/
private theorem radialForm_eq (c : EuclideanSpace ℝ (Fin d) →₀ ℝ) (f : ℝ → ℝ) :
    radialForm c f = ∑ x ∈ c.support, ∑ y ∈ c.support, c x * f (‖x - y‖ ^ 2) * c y :=
  rfl

/-- The form is the quadratic form of `IsCondPosSemidef` and `IsCondPosDef` for the kernel
`f (‖x - y‖²)`. -/
private theorem radialForm_def (c : EuclideanSpace ℝ (Fin d) →₀ ℝ) (f : ℝ → ℝ) :
    radialForm c f = c.sum fun x a ↦ c.sum fun y b ↦ a * f (‖x - y‖ ^ 2) * b :=
  rfl

/-- The form depends only on the values of `f` on `[0, ∞)`. -/
private theorem radialForm_congr {f g : ℝ → ℝ} (h : ∀ t, 0 ≤ t → f t = g t) :
    radialForm c f = radialForm c g := by
  simp only [radialForm_eq]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [h _ (sq_nonneg _)]

/-- The form is additive in `f`. -/
private theorem radialForm_add (f g : ℝ → ℝ) :
    radialForm c (fun t ↦ f t + g t) = radialForm c f + radialForm c g := by
  simp only [radialForm_eq, mul_add, add_mul, Finset.sum_add_distrib]

/-- The form is homogeneous in `f`. -/
private theorem radialForm_const_mul (a : ℝ) (f : ℝ → ℝ) :
    radialForm c (fun t ↦ a * f t) = a * radialForm c f := by
  simp only [radialForm_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- The form commutes with integration over a parameter of `f`. -/
private theorem integrable_radialForm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ → ℝ} (hf : ∀ t, 0 ≤ t → Integrable (fun p ↦ f p t) μ) :
    Integrable (fun p ↦ radialForm c (f p)) μ ∧
      radialForm c (fun t ↦ ∫ p, f p t ∂μ) = ∫ p, radialForm c (f p) ∂μ := by
  have hi (x y : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun p ↦ c x * f p (‖x - y‖ ^ 2) * c y) μ :=
    ((hf _ (sq_nonneg _)).const_mul _).mul_const _
  simp only [radialForm_eq]
  refine ⟨integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hi x y, ?_⟩
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hi x y]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ hi x y]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_mul_const, integral_const_mul]

/-- The form of a polynomial of degree `< m` vanishes under the side conditions. -/
private theorem radialForm_sum_eq_zero (hc : AnnihilatesPolynomials m c) (b : ℕ → ℝ) :
    radialForm c (fun t ↦ ∑ j ∈ Finset.range m, b j * t ^ j) = 0 := by
  have h (j : ℕ) (hj : j ∈ Finset.range m) : radialForm c (fun t ↦ b j * t ^ j) = 0 := by
    rw [radialForm_const_mul, radialForm_def,
      hc.sum_sum_mul_norm_sub_sq_pow_mul_eq_zero (Finset.mem_range.1 hj), mul_zero]
  rw [← Finset.sum_eq_zero h]
  simp only [radialForm_eq, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- The form of the `m`-fold iterated integral of `t ↦ e ^ (-p t)` is positive for `p > 0`, by the
strict positive definiteness of the Gaussian kernel. -/
private theorem radialForm_expRemainder_pos (hc : AnnihilatesPolynomials m c) (hc0 : c ≠ 0)
    {p : ℝ≥0} (hp : 0 < p) : 0 < radialForm c (expRemainder m p) := by
  obtain ⟨b, hb⟩ := exists_exp_eq_sum_add_expRemainder m p
  have hG : 0 < radialForm c fun t ↦ Real.exp (-(p * t)) := by
    simpa only [radialForm_def, star_trivial] using
      (posDef_exp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) (NNReal.coe_pos.2 hp)).2 hc0
  rw [radialForm_congr hb, radialForm_add, radialForm_sum_eq_zero hc, zero_add,
    radialForm_const_mul] at hG
  exact pos_of_mul_pos_right hG (by positivity)

/-- The form of the `m`-fold iterated integral of `t ↦ e ^ (-p t)` is continuous in `p`. -/
private theorem continuous_radialForm_expRemainder :
    Continuous fun p : ℝ≥0 ↦ radialForm c (expRemainder m p) := by
  simp only [radialForm_eq]
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦ ?_
  exact (continuous_const.mul ((continuous_expRemainder m).comp
    (by fun_prop : Continuous fun p : ℝ≥0 ↦ ((p : ℝ), ‖x - y‖ ^ 2)))).mul continuous_const

/-- The form of the `m`-fold iterated integral of `t ↦ e ^ (-p t)` is nonnegative for `p ≥ 0`; at
`p = 0` this is the limit of the case `p > 0`. -/
private theorem radialForm_expRemainder_nonneg (hc : AnnihilatesPolynomials m c) (p : ℝ≥0) :
    0 ≤ radialForm c (expRemainder m p) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [radialForm_def, Finsupp.sum_zero_index]
  rcases eq_or_ne p 0 with rfl | hp
  · refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0))
      (continuous_radialForm_expRemainder.tendsto 0 |>.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (radialForm_expRemainder_pos hc hc0 hp).le
  · exact (radialForm_expRemainder_pos hc hc0 (pos_of_ne_zero hp)).le

end Form

/-! ### Micchelli's theorem -/

section Micchelli

variable {φ : ℝ → ℝ} {m d : ℕ}

/-- The expansion of the shift of `φ` by `ε > 0`, when the Laplace transform of `μ` is
`(-1) ^ m φ⁽ᵐ⁾`. -/
private theorem exists_shift_eq {μ : Measure ℝ≥0} (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hμ : RepresentsLaplaceOnIoi μ fun t ↦ (-1) ^ m * iteratedDeriv m φ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ → ℝ, ∀ t, 0 ≤ t → φ (t + ε) = ∑ j ∈ Finset.range m, b j * t ^ j +
      ∫ p : ℝ≥0, Real.exp (-(ε * p)) * expRemainder m p t ∂μ := by
  have := hμ.sigmaFinite
  refine exists_eq_sum_add_integral_expRemainder (hμ.integrable hε) m (neg_lt_zero.2 hε)
    (ψ := fun t ↦ φ (t + ε)) ?_ fun t ht ↦ ?_
  · refine hs.comp (by fun_prop) fun t ht ↦ ?_
    exact neg_lt_iff_pos_add.1 ht
  · rw [iteratedDeriv_comp_add_const, hμ.eq_laplaceTransform (by linarith : 0 < t + ε),
      laplaceTransform_apply]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    ring_nf

/-- The quadratic form of the shift of `φ` by `ε > 0`, as an integral over the measure of the
Laplace representation. -/
private theorem radialForm_shift_eq {c : EuclideanSpace ℝ (Fin d) →₀ ℝ} {μ : Measure ℝ≥0}
    (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hμ : RepresentsLaplaceOnIoi μ fun t ↦ (-1) ^ m * iteratedDeriv m φ t)
    (hc : AnnihilatesPolynomials m c) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ≥0 ↦ Real.exp (-(ε * p)) * radialForm c (expRemainder m p)) μ ∧
      radialForm c (fun t ↦ φ (t + ε)) =
        ∫ p : ℝ≥0, Real.exp (-(ε * p)) * radialForm c (expRemainder m p) ∂μ := by
  obtain ⟨b, hb⟩ := exists_shift_eq hs hμ hε
  have h := integrable_radialForm (c := c)
    (f := fun p : ℝ≥0 ↦ fun t ↦ Real.exp (-(ε * p)) * expRemainder m p t)
    fun t ht ↦ integrable_mul_expRemainder (hμ.integrable hε) m ht
  simp only [radialForm_const_mul] at h
  exact ⟨h.1, by rw [radialForm_congr hb, radialForm_add, radialForm_sum_eq_zero hc, zero_add, h.2]⟩

/-- The quadratic form of `φ` is at least that of its shift by `1`. -/
private theorem radialForm_shift_one_le {c : EuclideanSpace ℝ (Fin d) →₀ ℝ} {μ : Measure ℝ≥0}
    (hφ : ContinuousOn φ (Ici 0)) (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hμ : RepresentsLaplaceOnIoi μ fun t ↦ (-1) ^ m * iteratedDeriv m φ t)
    (hc : AnnihilatesPolynomials m c) :
    radialForm c (fun t ↦ φ (t + 1)) ≤ radialForm c φ := by
  have hlim : Tendsto (fun ε : ℝ ↦ radialForm c fun t ↦ φ (t + ε)) (𝓝[>] 0)
      (𝓝 (radialForm c φ)) := by
    simp only [radialForm_eq]
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦
      (Tendsto.const_mul _ ?_).mul_const _
    refine (hφ _ (mem_Ici.2 (sq_nonneg ‖x - y‖))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.add continuous_id).tendsto' 0 _ (add_zero _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact add_nonneg (sq_nonneg _) (le_of_lt hε)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
  obtain ⟨hi1, h1⟩ := radialForm_shift_eq hs hμ hc one_pos
  obtain ⟨hiε, hε'⟩ := radialForm_shift_eq hs hμ hc hε.1
  rw [h1, hε']
  refine integral_mono hi1 hiε fun p ↦ ?_
  have := radialForm_expRemainder_nonneg hc p
  have := hε.2
  dsimp only
  gcongr

/-- If the measure of the Laplace representation has no mass on `(0, ∞)`, then `φ` is a polynomial
of degree at most `m`. -/
private theorem exists_polynomial_of_ae_eq_zero {μ : Measure ℝ≥0}
    (hφ : ContinuousOn φ (Ici 0)) (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hμ : RepresentsLaplaceOnIoi μ fun t ↦ (-1) ^ m * iteratedDeriv m φ t)
    (h0 : ∀ᵐ p ∂μ, p = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ EqOn φ q.eval (Ici 0) := by
  -- on every half-line `[ε, ∞)` the expansion is a polynomial
  have key (ε : ℝ) (hε : 0 < ε) : ∃ q : ℝ[X], q.natDegree ≤ m ∧ EqOn φ q.eval (Ici ε) := by
    obtain ⟨b, hb⟩ := exists_shift_eq hs hμ hε
    obtain ⟨a, ha⟩ := exists_expRemainder_zero m
    set I := ∫ p : ℝ≥0, Real.exp (-(ε * p)) ∂μ
    refine ⟨(∑ j ∈ Finset.range m, Polynomial.C (b j) * Polynomial.X ^ j +
      Polynomial.C (I * a) * Polynomial.X ^ m).comp (Polynomial.X - Polynomial.C ε), ?_, ?_⟩
    · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
      refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
        (Polynomial.natDegree_C_mul_X_pow_le _ _)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hj).le
    · intro t ht
      have hint : ∫ p : ℝ≥0, Real.exp (-(ε * p)) * expRemainder m p (t - ε) ∂μ =
          I * a * (t - ε) ^ m := by
        rw [mul_assoc, ← ha, ← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [h0] with p hp
        rw [hp, NNReal.coe_zero]
      have h := hb (t - ε) (sub_nonneg.2 ht)
      rw [sub_add_cancel, hint] at h
      simp [h, Polynomial.eval_finsetSum]
  obtain ⟨q, hq, hφq⟩ := key 1 one_pos
  refine ⟨q, hq, EqOn.of_subset_closure (s := Ioi 0) (fun t ht ↦ ?_) hφ q.continuous.continuousOn
    Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).ge⟩
  obtain ⟨r, -, hφr⟩ := key t ht
  -- the two polynomials agree on a half-line, so they are equal
  have hqr : r = q := by
    refine Polynomial.eq_of_infinite_eval_eq r q ((Ici_infinite (max t 1)).mono fun u hu ↦ ?_)
    exact (hφr ((le_max_left _ _).trans hu)).symm.trans (hφq ((le_max_right _ _).trans hu))
  exact hqr ▸ hφr self_mem_Ici

/-- **Micchelli's theorem, sufficiency.** Let `φ` be continuous on `[0, ∞)` and `C ^ m` on
`(0, ∞)`, with `(-1) ^ m φ⁽ᵐ⁾` completely monotone on `(0, ∞)`. Then the kernel `φ (‖x - y‖²)` is
conditionally positive semidefinite of order `m` on every `ℝᵈ`. -/
theorem isCondPosSemidef_of_completelyMonotone (φ : ℝ → ℝ) (m : ℕ) (hφ : ContinuousOn φ (Ici 0))
    (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hcm : IsCompletelyMonotoneOnIoi fun t ↦ (-1) ^ m * iteratedDeriv m φ t) (d : ℕ) :
    IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  refine isCondPosSemidef_iff.2 fun c hc ↦ ?_
  rw [← radialForm_def c φ]
  refine le_trans ?_ (radialForm_shift_one_le hφ hs hμ hc)
  rw [(radialForm_shift_eq hs hμ hc one_pos).2]
  exact integral_nonneg fun p ↦
    mul_nonneg (Real.exp_pos _).le (radialForm_expRemainder_nonneg hc p)

/-- **Micchelli's theorem, sufficiency with strictness.** Let `φ` be continuous on `[0, ∞)` and
`C ^ m` on `(0, ∞)`, with `(-1) ^ m φ⁽ᵐ⁾` completely monotone on `(0, ∞)`. If `φ` agrees on
`[0, ∞)` with no polynomial of degree at most `m`, then the kernel `φ (‖x - y‖²)` is conditionally
positive definite of order `m` on every `ℝᵈ`. -/
theorem isCondPosDef_of_completelyMonotone (φ : ℝ → ℝ) (m : ℕ) (hφ : ContinuousOn φ (Ici 0))
    (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hcm : IsCompletelyMonotoneOnIoi fun t ↦ (-1) ^ m * iteratedDeriv m φ t)
    (hpoly : ¬∃ p : ℝ[X], p.natDegree ≤ m ∧ EqOn φ p.eval (Ici 0)) (d : ℕ) :
    IsCondPosDef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  refine isCondPosDef_iff.2 fun c hc0 hc ↦ ?_
  rw [← radialForm_def c φ]
  refine lt_of_lt_of_le ?_ (radialForm_shift_one_le hφ hs hμ hc)
  obtain ⟨hint, heq⟩ := radialForm_shift_eq hs hμ hc one_pos
  have hnonneg (p : ℝ≥0) : 0 ≤ Real.exp (-(1 * (p : ℝ))) * radialForm c (expRemainder m p) :=
    mul_nonneg (Real.exp_pos _).le (radialForm_expRemainder_nonneg hc p)
  rw [heq]
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun h ↦ hpoly ?_
  refine exists_polynomial_of_ae_eq_zero hφ hs hμ ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hint).1 h.symm] with p hp
  by_contra hp0
  exact (mul_pos (Real.exp_pos _)
    (radialForm_expRemainder_pos hc hc0 (pos_of_ne_zero hp0))).ne' hp

/-- Micchelli's theorem for a function whose `m`-th derivative is known on `(0, ∞)`: it suffices
that `(-1) ^ m` times it is completely monotone and nonconstant on `(0, ∞)`. -/
theorem isCondPosDef_of_iteratedDeriv_eq {ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hψ : IsCompletelyMonotoneOnIoi ψ)
    (h : ∀ t, 0 < t → (-1) ^ m * iteratedDeriv m φ t = ψ t)
    (hne : ∃ a b, 0 < a ∧ 0 < b ∧ ψ a ≠ ψ b) :
    IsCondPosDef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2) := by
  refine isCondPosDef_of_completelyMonotone φ m hφ hs (hψ.congr fun t ht ↦ h t ht) ?_ d
  rintro ⟨p, hp, hφp⟩
  -- The `m`-th derivative of a polynomial of degree at most `m` is constant.
  have hconst (t : ℝ) (ht : 0 < t) : ψ t = (-1) ^ m * (Polynomial.derivative^[m] p).coeff 0 := by
    have hev : φ =ᶠ[𝓝 t] p.eval :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hφp (Ioi_subset_Ici_self hs)
    have hdeg : (Polynomial.derivative^[m] p).natDegree ≤ 0 :=
      (p.natDegree_iterate_derivative m).trans (by omega)
    rw [← h t ht, hev.iteratedDeriv_eq m, p.iteratedDeriv,
      Polynomial.eq_C_of_natDegree_le_zero hdeg]
    simp
  obtain ⟨a, b, ha, hb, hab⟩ := hne
  exact hab ((hconst a ha).trans (hconst b hb).symm)

end Micchelli

/-! ### The converse -/

section Converse

variable {φ : ℝ → ℝ} {m d : ℕ}

/-- If `φ (‖x - y‖²)` is conditionally positive semidefinite of order `m + 1` on `ℝᵈ⁺¹` and
`h ≥ 0`, then `φ (‖x - y‖²) - φ (‖x - y‖² + h)` is conditionally positive semidefinite of order `m`
on `ℝᵈ`: up to the factor `2` it is the kernel on `ℝᵈ⁺¹` at two parallel copies of `ℝᵈ` at distance
`√h`, with opposite signs. -/
theorem IsCondPosSemidef.neg_fwdDiff_sq_norm
    (hφ : IsCondPosSemidef (m + 1) fun x y : EuclideanSpace ℝ (Fin (d + 1)) ↦ φ (‖x - y‖ ^ 2))
    {h : ℝ} (hh : 0 ≤ h) :
    IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦ -fwdDiff h φ (‖x - y‖ ^ 2) := by
  refine isCondPosSemidef_iff.2 fun c hc ↦ ?_
  let e (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) := EuclideanSpace.consEquivL ℝ d (a, x)
  have he (a b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
      ‖e a x - e b y‖ ^ 2 = ‖x - y‖ ^ 2 + (a - b) ^ 2 := by
    rw [← dist_eq_norm, EuclideanSpace.dist_consEquivL_sq, Real.dist_eq, sq_abs, dist_eq_norm,
      add_comm]
  have key := hφ.sum_sum_nonneg (ι := c.support ⊕ c.support)
    (Sum.elim (fun x ↦ e 0 x) fun x ↦ e √h x) (α := Sum.elim (fun x ↦ c x) fun x ↦ -c x)
    fun p hp ↦ by
      have hsum := hc.sum_mul_eval_cons_sub_eq_zero hp 0 √h
      rw [Finsupp.sum, ← Finset.sum_coe_sort] at hsum
      simp only [mul_sub, Finset.sum_sub_distrib] at hsum
      simpa only [e, EuclideanSpace.consEquivL_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hsum
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he, sub_self, zero_sub, sub_zero,
    neg_sq, Real.sq_sqrt hh, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    ← Finset.sum_add_distrib] at key
  refine nonneg_of_mul_nonneg_right (key.trans_eq ?_) two_pos
  simp only [Finsupp.sum, fwdDiff, Finset.mul_sum, ← Finset.sum_coe_sort c.support]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- For `φ` continuous on `[0, ∞)` and `φ (‖x - y‖²)` conditionally positive semidefinite of order
`m + 1` on `ℝᵈ⁺¹`, the difference of `φ` and its forward mean over intervals of length `1` gives a
conditionally positive semidefinite kernel of order `m` on `ℝᵈ`. -/
private theorem isCondPosSemidef_sub_integral (hφ : ContinuousOn φ (Ici 0))
    (h : IsCondPosSemidef (m + 1) fun x y : EuclideanSpace ℝ (Fin (d + 1)) ↦ φ (‖x - y‖ ^ 2)) :
    IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦
      φ (‖x - y‖ ^ 2) - ∫ u in ‖x - y‖ ^ 2..‖x - y‖ ^ 2 + 1, φ u := by
  refine isCondPosSemidef_iff.2 fun c hc ↦ ?_
  have hint (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (fun a ↦ φ (t + a)) volume 0 1 := by
    refine (hφ.comp (by fun_prop) fun a ha ↦ ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at ha
    exact add_nonneg ht ha.1
  have hmean (t : ℝ) (ht : 0 ≤ t) :
      φ t - ∫ u in t..t + 1, φ u = ∫ a in Ioc (0 : ℝ) 1, -fwdDiff a φ t := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [fwdDiff, neg_sub]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint t ht),
      intervalIntegral.integral_comp_add_left]
    simp
  rw [← radialForm_def c fun t ↦ φ t - ∫ u in t..t + 1, φ u, radialForm_congr hmean,
    (integrable_radialForm fun t ht ↦ ?_).2]
  · exact setIntegral_nonneg measurableSet_Ioc fun a ha ↦
      isCondPosSemidef_iff.1 (h.neg_fwdDiff_sq_norm ha.1.le) c hc
  · simp only [fwdDiff, neg_sub]
    exact (integrable_const _).sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hint t ht))

/-- **Micchelli's theorem, necessity.** Let `φ` be continuous on `[0, ∞)` and let the kernel
`φ (‖x - y‖²)` be conditionally positive semidefinite of order `m` on every `ℝᵈ`. Then `φ` is
smooth on `(0, ∞)`, and `(-1) ^ m φ⁽ᵐ⁾` is completely monotone there. -/
theorem contDiffOn_and_isCompletelyMonotoneOnIoi_of_isCondPosSemidef (φ : ℝ → ℝ) (m : ℕ)
    (hφ : ContinuousOn φ (Ici 0))
    (h : ∀ d, IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2)) :
    ContDiffOn ℝ ∞ φ (Ioi 0) ∧
      IsCompletelyMonotoneOnIoi fun t ↦ (-1) ^ m * iteratedDeriv m φ t := by
  induction m generalizing φ with
  | zero =>
    have hcm := (posSemidef_sq_norm_iff φ (hφ 0 self_mem_Ici)).1 fun d ↦
      (isCondPosSemidef_zero_iff fun x y ↦ by rw [norm_sub_rev]).1 (h d)
    exact ⟨hcm.contDiffOn, by simpa using hcm⟩
  | succ m ih =>
    have hmean : ContinuousOn (fun t ↦ φ t - ∫ u in t..t + 1, φ u) (Ici 0) := by
      have hint : ContinuousOn (fun t ↦ ∫ a in (0 : ℝ)..1, φ (t + a)) (Ici 0) :=
        continuousOn_parametric_intervalIntegral_of_continuousOn
          (hφ.comp (by fun_prop) fun z hz ↦ add_nonneg hz.1
            (uIcc_of_le (zero_le_one' ℝ) ▸ hz.2 : z.2 ∈ Icc 0 1).1)
      exact hφ.fun_sub (hint.congr fun t _ ↦ by simp)
    have hs : ContDiffOn ℝ ∞ φ (Ioi 0) := contDiffOn_of_contDiffOn_sub_intervalIntegral
      zero_le_one (hφ.mono Ioi_subset_Ici_self)
      (ih _ hmean fun d ↦ isCondPosSemidef_sub_integral hφ (h (d + 1))).1
    refine ⟨hs, isCompletelyMonotoneOnIoi_iteratedDeriv_succ_of_neg_fwdDiff hs fun a ha ↦ ?_⟩
    refine (ih _ ?_ fun d ↦ (h (d + 1)).neg_fwdDiff_sq_norm ha.le).2
    simp only [fwdDiff, neg_sub]
    exact hφ.fun_sub (hφ.comp (by fun_prop) fun t ht ↦ add_nonneg ht ha.le)

/-- **Micchelli's theorem.** For `φ` continuous on `[0, ∞)`, the kernel `φ (‖x - y‖²)` is
conditionally positive semidefinite of order `m` on `ℝᵈ` for every `d` exactly when `φ` is `C ^ m`
on `(0, ∞)` and `(-1) ^ m φ⁽ᵐ⁾` is completely monotone there. Wendland, *Scattered Data
Approximation*, Theorem 8.19. -/
theorem isCondPosSemidef_sq_norm_iff (φ : ℝ → ℝ) (m : ℕ) (hφ : ContinuousOn φ (Ici 0)) :
    (∀ d, IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2)) ↔
      ContDiffOn ℝ m φ (Ioi 0) ∧
        IsCompletelyMonotoneOnIoi fun t ↦ (-1) ^ m * iteratedDeriv m φ t := by
  refine ⟨fun h ↦ ?_, fun h d ↦ isCondPosSemidef_of_completelyMonotone φ m hφ h.1 h.2 d⟩
  obtain ⟨hs, hcm⟩ := contDiffOn_and_isCompletelyMonotoneOnIoi_of_isCondPosSemidef φ m hφ h
  exact ⟨hs.of_le (by exact_mod_cast le_top), hcm⟩

end Converse

end TauCeti
