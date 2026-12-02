/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.MeasureTheory.Group.TypeTags

/-!
# The support bound for convolution of test functions is attained

On `G = (ℝ, +)`, written multiplicatively as `Multiplicative ℝ` with Lebesgue measure, take the
nonnegative smooth bump `ψ` (Mathlib's `ContDiffBump`), positive exactly on `(0, 1)`,
as a test function (`TauCeti.LieTestFunctionChecks.unitBump`). Its convolution square
`(ψ * ψ)(g) = ∫ ψ(x) ψ(g - x) dx` is nonzero exactly on `(0, 2)`: for `g ∈ (0, 2)` the integrand
is continuous, nonnegative and positive at `x = g / 2`, and for other `g` it vanishes. So the
support bound `supp(a * b) ⊆ supp(a) supp(b)` of
`TauCeti.LieTestFunction.tsupport_convolution_subset` is an equality here:
`[0, 2] = [0, 1] + [0, 1]`.

## Main declarations

* `TauCeti.LieTestFunctionChecks.unitBump`: the bump `ψ` as a test function on `Multiplicative ℝ`.
* `TauCeti.LieTestFunctionChecks.tsupport_unitBump`: its support closure is `[0, 1]`.
* `TauCeti.LieTestFunctionChecks.support_convolution_unitBump`: `ψ * ψ` is nonzero exactly on
  `(0, 2)`.
* `TauCeti.LieTestFunctionChecks.tsupport_convolution_unitBump`: the support bound is attained,
  `tsupport (ψ * ψ) = tsupport ψ * tsupport ψ`.

## References

* J. R. Getz, *An introduction to automorphic representations*, §3.3, pp. 17–18.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.LieTestFunctionChecks

/-- Lebesgue measure on `G = (ℝ, +)`, written multiplicatively. -/
abbrev lebesgue : Measure (Multiplicative ℝ) := (volume : Measure ℝ)

/-- A smooth bump `ψ` on `ℝ`, nonnegative and positive exactly on `(0, 1)`: Mathlib's
`ContDiffBump` centred at `1 / 2` with outer radius `1 / 2`. -/
def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- `ψ` is nonzero exactly on `(0, 1)`. -/
theorem bump_ne_zero_iff {x : ℝ} : bump x ≠ 0 ↔ x ∈ Ioo 0 1 := by
  rw [← mem_support, bump.support_eq, Real.ball_eq_Ioo]
  norm_num [bump]

/-- **The bump `ψ` as a test function on `G = (ℝ, +)`**, written multiplicatively. -/
def unitBump : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ) where
  toFun g := bump g.toAdd
  contMDiff' := (Complex.ofRealCLM.contDiff.comp bump.contDiff).contMDiff.comp
    (Multiplicative.contMDiff_toAdd (I := 𝓘(ℝ)))
  hasCompactSupport' :=
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph Homeomorph.ofAdd.symm

/-- The test function `unitBump` is `ψ` read through `toAdd`. -/
theorem unitBump_apply (g : Multiplicative ℝ) : unitBump g = bump g.toAdd :=
  (rfl)

/-- `ψ` is nonzero exactly on `(0, 1)`. -/
theorem support_unitBump : support unitBump = Multiplicative.toAdd ⁻¹' Ioo 0 1 := by
  ext g
  simp only [mem_support, unitBump_apply, ne_eq, Complex.ofReal_eq_zero, mem_preimage]
  exact bump_ne_zero_iff

/-- Read through `toAdd`, the closure of an open interval of `ℝ` is the closed interval. -/
private theorem closure_toAdd_preimage_Ioo {a b : ℝ} (h : a ≠ b) :
    closure (Multiplicative.toAdd ⁻¹' Ioo a b) = Multiplicative.toAdd ⁻¹' Icc a b := by
  rw [← closure_Ioo h]
  exact (Homeomorph.ofAdd.symm.preimage_closure _).symm

/-- The support closure of `ψ` is `[0, 1]`. -/
theorem tsupport_unitBump : tsupport unitBump = Multiplicative.toAdd ⁻¹' Icc 0 1 := by
  rw [tsupport, support_unitBump, closure_toAdd_preimage_Ioo zero_ne_one]

/-- **`ψ * ψ` is nonzero exactly on `(0, 2)`**, for Lebesgue measure. -/
theorem support_convolution_unitBump :
    support (LieTestFunction.convolution lebesgue unitBump unitBump) =
      Multiplicative.toAdd ⁻¹' Ioo 0 2 := by
  ext g
  simp only [mem_support, LieTestFunction.convolution_apply, unitBump_apply, toAdd_mul, toAdd_inv,
    ← Complex.ofReal_mul, integral_complex_ofReal, ne_eq, Complex.ofReal_eq_zero, mem_preimage]
  constructor
  · intro h
    by_contra hg
    refine h (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    by_contra hx
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
    rw [bump_ne_zero_iff] at h1 h2
    exact hg ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · intro hg
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := Multiplicative.ofAdd (g.toAdd / 2)) ?_ ?_ (fun x ↦ ?_) ?_).ne'
    · have := bump.continuous
      fun_prop
    · exact (bump.hasCompactSupport.comp_homeomorph Homeomorph.ofAdd.symm).mul_right
    · exact mul_nonneg bump.nonneg bump.nonneg
    · refine mul_ne_zero (bump_ne_zero_iff.mpr ?_) (bump_ne_zero_iff.mpr ?_) <;>
        simp only [toAdd_ofAdd, mem_Ioo] <;> constructor <;> linarith [hg.1, hg.2]

/-- **The support bound for convolution is attained**: the support closure of `ψ * ψ` is
`[0, 2] = [0, 1] + [0, 1]`, the product of the support closures. -/
theorem tsupport_convolution_unitBump :
    tsupport (LieTestFunction.convolution lebesgue unitBump unitBump) =
      tsupport unitBump * tsupport unitBump := by
  rw [tsupport, support_convolution_unitBump, tsupport_unitBump,
    closure_toAdd_preimage_Ioo two_ne_zero.symm]
  ext g
  simp only [mem_preimage, mem_mul, mem_Icc]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hhalf : 0 ≤ (Multiplicative.ofAdd (g.toAdd / 2)).toAdd ∧
        (Multiplicative.ofAdd (g.toAdd / 2)).toAdd ≤ 1 := by
      rw [toAdd_ofAdd]
      exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
    refine ⟨_, hhalf, _, hhalf, ?_⟩
    rw [← ofAdd_add, add_halves, ofAdd_toAdd]
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [toAdd_mul]
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

end TauCeti.LieTestFunctionChecks
