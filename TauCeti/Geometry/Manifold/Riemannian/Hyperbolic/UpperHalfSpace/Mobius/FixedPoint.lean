/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ComplexTrace

/-!
# Fixed points of elliptic and finite-order Möbius transformations of `ℍ³`

A matrix `A = (a b; c d)` of `SL(2, ℂ)` whose trace is a real number `r` with `-2 < r < 2`, an
elliptic element, fixes a point of hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ`
(`TauCeti.UpperHalfSpace.exists_smul_eq_self_of_trace_eq_ofReal`). The fixed points are the
points of a geodesic, the axis of `A`; an explicit one is

* `((a - d) / (2 c), √(4 - r²) / (2 |c|))` if `c ≠ 0`, the point of the axis above the midpoint
  of the two fixed points `(a - d ± √(r² - 4)) / (2 c)` of `A` on the Riemann sphere;
* `(a b / (1 - a²), 1)` if `c = 0`, when `|a| = 1` and `a² ≠ 1`, so that `A` acts as the rotation
  `w ↦ a² w + a b` of the horizontal coordinate, which fixes every height.

Since a nontrivial element of finite order of `PSL(2, ℂ)` has representatives of real trace in
`(-2, 2)` (`IsOfFinOrder.trace_mem_image_ofReal_Ioo`), every element of finite order of
`PSL(2, ℂ)` fixes a point of `ℍ³` (`TauCeti.UpperHalfSpace.exists_smul_eq_self_of_isOfFinOrder`).
This is the step showing that a discrete subgroup of `PSL(2, ℂ)` acts freely on `ℍ³` exactly when
it is torsion free.

## Main results

* `TauCeti.UpperHalfSpace.exists_smul_eq_self_of_trace_eq_ofReal`: an elliptic matrix of
  `SL(2, ℂ)` fixes a point of `ℍ³`.
* `TauCeti.UpperHalfSpace.exists_smul_eq_self_of_isOfFinOrder`: an element of finite order of
  `PSL(2, ℂ)` fixes a point of `ℍ³`.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1, §1 (the classification of elements of `PSL(2, ℂ)` by trace, and the fixed points of
  elliptic elements in `ℍ³`).
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §4.3.
-/

public section

open Matrix ComplexConjugate Set
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- An upper triangular elliptic matrix `(a b; 0 a⁻¹)`, `a + a⁻¹ ∈ (-2, 2)`, fixes the point
`(a b / (1 - a²), 1)`. -/
private theorem exists_smul_eq_self_of_apply_one_zero_eq_zero {A : SL(2, ℂ)} (hc : A 1 0 = 0)
    {r : ℝ} (htr : A 0 0 + A 1 1 = r) (hr : r ∈ Ioo (-2) 2) :
    ∃ p : UpperHalfSpace ℂ, A • p = p := by
  have hdet := SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hc
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, A 0 0 = ⟨x, y⟩ := ⟨_, _, rfl⟩
  have hd : A 1 1 = r - A 0 0 := eq_sub_of_add_eq' htr
  rw [hd, hxy] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at hre him
  -- `a = x + y i` is a root of `z² - r z + 1` with `r² < 4`, so `|a| = 1` and `a² ≠ 1`
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [hr.1, hr.2, sq_nonneg (2 * x - r)]
  have hx : r = 2 * x := by
    have : y * (r - 2 * x) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hy
    linarith
  have hnorm : Complex.normSq (A 0 0) = 1 := by
    rw [hxy, Complex.normSq_mk]
    subst hx
    linear_combination hre
  have hsq : 1 - A 0 0 ^ 2 ≠ 0 := by
    rw [hxy, sub_ne_zero]
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at h1 h2
    have hx0 : x = 0 := by
      have : (2 * x) * y = 0 := by linarith
      simpa [hy] using this
    subst hx0
    nlinarith
  set w := A 0 0 * A 0 1 / (1 - A 0 0 ^ 2) with hw
  let p := mk (WithLp.toLp 2 (w, 1)) one_pos
  have hpw : (p : WithLp 2 (ℂ × ℝ)).fst = w := congrArg WithLp.fst (coe_mk _ _)
  refine ⟨p, ext_fst_height ?_ ?_⟩
  · rw [fst_smul_of_apply_one_zero_eq_zero hc, hpw, hw]
    field_simp
    ring
  · rw [height_smul_of_apply_one_zero_eq_zero hc, hnorm, one_mul]

/-- A matrix `(a b; c d)` with `c ≠ 0` and real trace `r ∈ (-2, 2)` fixes the point
`((a - d) / (2 c), √(4 - r²) / (2 |c|))`. -/
private theorem exists_smul_eq_self_of_apply_one_zero_ne_zero {A : SL(2, ℂ)} (hc : A 1 0 ≠ 0)
    {r : ℝ} (htr : A 0 0 + A 1 1 = r) (hr : r ∈ Ioo (-2) 2) :
    ∃ p : UpperHalfSpace ℂ, A • p = p := by
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  have hcn : 0 < ‖A 1 0‖ := norm_pos_iff.mpr hc
  have h4 : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
  set w := (A 0 0 - A 1 1) / (2 * A 1 0) with hw
  set t := √(4 - r ^ 2) / (2 * ‖A 1 0‖) with ht
  have htpos : 0 < t := by positivity
  let p := mk (WithLp.toLp 2 (w, t)) htpos
  have hpw : (p : WithLp 2 (ℂ × ℝ)).fst = w := congrArg WithLp.fst (coe_mk _ _)
  have hpt : height p = t := height_mk _ _
  -- `c w + d = r / 2` and `|c|² t² = 1 - r² / 4`
  have hcwd : A 1 0 * w + A 1 1 = (r / 2 : ℝ) := by
    rw [hw]
    push_cast
    field_simp
    linear_combination htr
  have hct : Complex.normSq (A 1 0) * t ^ 2 = 1 - r ^ 2 / 4 := by
    rw [ht, div_pow, Real.sq_sqrt h4.le, Complex.normSq_eq_norm_sq]
    field_simp
    ring
  have hJ : denom A p = 1 := by
    rw [denom_def, hpw, hpt, hcwd, hct, Complex.normSq_ofReal]
    ring
  refine ⟨p, ext_fst_height ?_ ?_⟩
  · rw [fst_smul, hJ, hpw, hpt, hcwd]
    have hct' : (A 1 0 : ℂ) * conj (A 1 0) * ((t ^ 2 : ℝ) : ℂ) = ((1 - r ^ 2 / 4 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, ← Complex.ofReal_mul, hct]
    have key : A 0 0 * conj (A 1 0) * ((t ^ 2 : ℝ) : ℂ) =
        A 0 0 / A 1 0 * ((1 - r ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hct']
      field_simp
    rw [key, Complex.conj_ofReal, Complex.ofReal_one, div_one, hw]
    have hd : A 1 1 = r - A 0 0 := eq_sub_of_add_eq' htr
    rw [hd] at hdet ⊢
    push_cast
    field_simp
    linear_combination (-8 * (r : ℂ)) * hdet
  · rw [height_smul, hJ, div_one]

/-- **Elliptic matrices fix a point of `ℍ³`.** A matrix of `SL(2, ℂ)` whose trace is a real
number in `(-2, 2)` fixes a point of `ℍ³`. -/
theorem exists_smul_eq_self_of_trace_eq_ofReal {A : SL(2, ℂ)} {r : ℝ} (htr : A.val.trace = r)
    (hr : r ∈ Ioo (-2) 2) : ∃ p : UpperHalfSpace ℂ, A • p = p := by
  rw [trace_fin_two] at htr
  by_cases hc : A 1 0 = 0
  · exact exists_smul_eq_self_of_apply_one_zero_eq_zero hc htr hr
  · exact exists_smul_eq_self_of_apply_one_zero_ne_zero hc htr hr

/-- **Elements of finite order of `PSL(2, ℂ)` fix a point of `ℍ³`.** The identity fixes every
point, and a nontrivial element of finite order is elliptic. -/
theorem exists_smul_eq_self_of_isOfFinOrder {g : PSL(2, ℂ)} (hg : IsOfFinOrder g) :
    ∃ p : UpperHalfSpace ℂ, g • p = p := by
  induction g using QuotientGroup.induction_on with | H A =>
  by_cases h1 : (A : PSL(2, ℂ)) = 1
  · exact ⟨j, by rw [h1, one_smul]⟩
  obtain ⟨r, hr, htr⟩ := hg.trace_mem_image_ofReal_Ioo h1
  obtain ⟨p, hp⟩ := exists_smul_eq_self_of_trace_eq_ofReal htr.symm hr
  exact ⟨p, by rw [pslMk_smul, hp]⟩

end TauCeti.UpperHalfSpace
