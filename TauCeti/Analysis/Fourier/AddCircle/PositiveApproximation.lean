/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Approximation by positive trigonometric polynomials

A trigonometric polynomial on `AddCircle T` is written `x ↦ ∑ n ∈ s, a n * fourier n x` with
complex coefficients `a`; its real part is a real trigonometric polynomial. This file records
three approximation statements for such real parts.

* `ContinuousMap.exists_abs_re_sum_fourier_sub_lt`: every real continuous function is a uniform
  limit of real parts of trigonometric polynomials. This is the real form of the Stone–Weierstrass
  density `AddCircle.span_fourier_closure_eq_top`.
* `ContinuousMap.exists_abs_re_polynomial_eval_sub_lt`: the same with real parts of polynomials
  `Q z` in the circle variable `z = toCircle x`. Such a real part is the boundary value of a
  harmonic function on the disc, and of the logarithm of the modulus of `exp Q`.
* `MeasureTheory.MemLp.exists_pos_re_sum_fourier_eLpNorm_sub_lt`: for `p < ∞`, every almost
  everywhere nonnegative function in `Lᵖ` of a finite measure is an `Lᵖ` limit of everywhere
  strictly positive real trigonometric polynomials.

The last statement supplies the approximation needed to extend inequalities from strictly
positive smooth data to nonnegative `Lᵖ` data, when the inequalities are stable under the relevant
limits. One application is hypercontractivity obtained from a logarithmic Sobolev inequality.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal Polynomial

variable {T : ℝ} [Fact (0 < T)]

namespace ContinuousMap

/-- Every real continuous function on `AddCircle T` is uniformly approximated by real parts of
trigonometric polynomials. -/
theorem exists_abs_re_sum_fourier_sub_lt (g : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      ∀ x, |(∑ n ∈ s, a n * AddCircle.fourier n x).re - g x| < ε := by
  let gℂ : C(AddCircle T, ℂ) := ⟨fun x ↦ (g x : ℂ), by fun_prop⟩
  have hg : gℂ ∈ closure (Submodule.span ℂ (Set.range (AddCircle.fourier (T := T))) :
      Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hg ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨c.support, c, fun x ↦ ?_⟩
  have hx := (ContinuousMap.dist_apply_le_dist x).trans_lt hdist
  rw [dist_comm, Complex.dist_eq] at hx
  refine lt_of_le_of_lt ?_ hx
  simpa [gℂ, Finsupp.sum, FunLike.coe_sum] using
    Complex.abs_re_le_norm ((c.sum fun i a ↦ a • AddCircle.fourier i) x - (g x : ℂ))

/-- Every real continuous function on `AddCircle T` is uniformly approximated by real parts of
polynomials in the variable `z = toCircle x` of the unit circle. -/
theorem exists_abs_re_polynomial_eval_sub_lt (g : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ x, |(Q.eval (AddCircle.toCircle x : ℂ)).re - g x| < ε := by
  obtain ⟨s, a, h⟩ := g.exists_abs_re_sum_fourier_sub_lt hε
  -- On the circle, `a z⁻ⁿ` and `conj a zⁿ` have the same real part.
  refine ⟨∑ n ∈ s, .C (if 0 ≤ n then a n else conj (a n)) * .X ^ n.natAbs, fun x ↦ ?_⟩
  convert h x using 3
  simp only [Polynomial.eval_finsetSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [ite_eq_right (by omega), AddCircle.fourier_neg, ← Complex.conj_re (a _ * _)]
    simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]

end ContinuousMap

namespace MeasureTheory.MemLp

/-- For `p < ∞`, every almost everywhere nonnegative function in `Lᵖ` of a finite measure on
`AddCircle T` is approximated in `Lᵖ` by real parts of trigonometric polynomials which are
strictly positive at every point. -/
theorem exists_pos_re_sum_fourier_eLpNorm_sub_lt {μ : Measure (AddCircle T)}
    [IsFiniteMeasure μ] {f : AddCircle T → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ ∞) (hf : MemLp f p μ)
    (hf0 : 0 ≤ᵐ[μ] f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : AddCircle T, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) ∧
      eLpNorm (f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
        μ < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_Lp_half ℝ μ p hε
  -- A nonnegative continuous approximation `g` of `f`.
  obtain ⟨g₀, hg₀, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp hη.ne'
  let g : C(AddCircle T, ℝ) := ⟨fun x ↦ max (g₀ x) 0, by fun_prop⟩
  have hg_apply (x : AddCircle T) : g x = max (g₀ x) 0 := rfl
  have hfg : eLpNorm (f - ⇑g) p μ ≤ η := by
    refine (eLpNorm_mono_ae (hf.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable)
      ?_).trans hg₀
    filter_upwards [hf0] with x hx
    have h := abs_max_sub_max_le_abs (f x) (g₀ x) 0
    rw [Pi.zero_apply] at hx
    rw [max_eq_left hx] at h
    simpa [hg_apply, Real.norm_eq_abs] using h
  -- A strictly positive trigonometric polynomial within `δ` of `g` at every point, where `δ` is
  -- small enough that `δ * μ univ ^ p.toReal⁻¹ < η`.
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (measure_ne_top μ Set.univ)) hη.ne'
  obtain ⟨s, a, hsa⟩ :=
    (g + ContinuousMap.const _ ((δ : ℝ) / 2)).exists_abs_re_sum_fourier_sub_lt
      (half_pos (NNReal.coe_pos.mpr hδ))
  have hbd (x : AddCircle T) : g x < (∑ n ∈ s, a n * AddCircle.fourier n x).re ∧
      (∑ n ∈ s, a n * AddCircle.fourier n x).re < g x + δ := by
    have := abs_lt.mp (hsa x)
    simp only [add_apply, ContinuousMap.const_apply] at this
    constructor <;> linarith
  refine ⟨s, a, fun x ↦ ((le_max_right (g₀ x) 0).trans_eq (hg_apply x).symm).trans_lt (hbd x).1,
    ?_⟩
  have hgu : eLpNorm (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
      μ ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := (δ : ℝ)) (by fun_prop) (.of_forall fun x ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hbd x]
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hδη.le
  have hsum := hηε _ _ hfg hgu
  rwa [show (f - ⇑g) + (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) =
    f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re by ext x; simp] at hsum

end MeasureTheory.MemLp
