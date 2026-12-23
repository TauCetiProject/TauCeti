/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Approximation by positive trigonometric polynomials

A trigonometric polynomial on `AddCircle T` is written `x ↦ ∑ n ∈ s, a n * fourier n x` with
complex coefficients `a`; its real part is a real trigonometric polynomial. This file records
two approximation statements for such real parts.

* `ContinuousMap.exists_abs_re_sum_fourier_sub_lt`: every real continuous function is a uniform
  limit of real parts of trigonometric polynomials. This is the real form of the Stone–Weierstrass
  density `AddCircle.span_fourier_closure_eq_top`.
* `MeasureTheory.MemLp.exists_pos_re_sum_fourier_eLpNorm_sub_lt`: for `p < ∞`, every almost
  everywhere nonnegative function in `Lᵖ` of Haar measure is an `Lᵖ` limit of everywhere strictly
  positive real trigonometric polynomials.

The second statement extends inequalities that are first proved for strictly positive smooth data,
such as hypercontractive estimates obtained from a logarithmic Sobolev inequality, to all
nonnegative `Lᵖ` data.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory
open scoped ENNReal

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

end ContinuousMap

namespace MeasureTheory.MemLp

/-- For `p < ∞`, every almost everywhere nonnegative function in `Lᵖ` of Haar measure on
`AddCircle T` is approximated in `Lᵖ` by real parts of trigonometric polynomials which are
strictly positive at every point. -/
theorem exists_pos_re_sum_fourier_eLpNorm_sub_lt {f : AddCircle T → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ ∞) (hf : MemLp f p AddCircle.haarAddCircle)
    (hf0 : 0 ≤ᵐ[AddCircle.haarAddCircle] f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : AddCircle T, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) ∧
      eLpNorm (f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
        AddCircle.haarAddCircle < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_Lp_half ℝ (AddCircle.haarAddCircle (T := T)) p hε
  -- A nonnegative continuous approximation `g` of `f`.
  obtain ⟨g₀, hg₀, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp hη.ne'
  let g : C(AddCircle T, ℝ) := ⟨fun x ↦ max (g₀ x) 0, by fun_prop⟩
  have hfg : eLpNorm (f - ⇑g) p AddCircle.haarAddCircle ≤ η := by
    refine (eLpNorm_mono_ae (hf.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable)
      ?_).trans hg₀
    filter_upwards [hf0] with x hx
    have h := abs_max_sub_max_le_abs (f x) (g₀ x) 0
    rw [max_eq_left (show 0 ≤ f x from hx)] at h
    simpa [g, Real.norm_eq_abs] using h
  -- A strictly positive trigonometric polynomial within `δ` of `g` at every point.
  obtain ⟨δ, -, hδpos, hδη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδpos
  obtain ⟨s, a, hsa⟩ :=
    (g + ContinuousMap.const _ (δ / 2)).exists_abs_re_sum_fourier_sub_lt (half_pos hδ)
  have hbd (x : AddCircle T) : g x < (∑ n ∈ s, a n * AddCircle.fourier n x).re ∧
      (∑ n ∈ s, a n * AddCircle.fourier n x).re < g x + δ := by
    have := abs_lt.mp (hsa x)
    have hx : (g + ContinuousMap.const (AddCircle T) (δ / 2)) x = g x + δ / 2 := rfl
    constructor <;> linarith
  refine ⟨s, a, fun x ↦ (le_max_right (g₀ x) 0).trans_lt (hbd x).1, ?_⟩
  have hgu : eLpNorm (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
      AddCircle.haarAddCircle ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := δ) (by fun_prop) (.of_forall fun x ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hbd x]
    · simpa using hδη.le
  have hsum := hηε _ _ hfg hgu
  rwa [show (f - ⇑g) + (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) =
    f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re by ext x; simp] at hsum

end MeasureTheory.MemLp
