/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Mathieu's equation and the modified Mathieu equation

Mathieu's equation is `w'' + (a - 2q cos 2z) w = 0` (DLMF 28.2.1) and the modified Mathieu
equation is `w'' - (a - 2q cosh 2z) w = 0` (DLMF 28.20.1), for complex parameters `a`, `q`. Their
coefficients are entire, so every solution is entire; the predicates of this file ask for an entire
solution on all of `ℂ`.

## Main definitions

* `TauCeti.IsMathieuSolution a q w`: `w` is an entire solution of Mathieu's equation.
* `TauCeti.IsModifiedMathieuSolution a q w`: `w` is an entire solution of the modified equation.

## Main results

* `TauCeti.isMathieuSolution_def`, `TauCeti.IsMathieuSolution.mk`,
  `TauCeti.IsMathieuSolution.differentiable`, `TauCeti.IsMathieuSolution.deriv_deriv_add`, and
  the same for `TauCeti.IsModifiedMathieuSolution`: the API of the two predicates.
* `TauCeti.IsMathieuSolution.hasDerivAt_deriv`: the equation as a derivative of `w'`.
* `TauCeti.IsMathieuSolution.add`, `TauCeti.IsMathieuSolution.smul`,
  `TauCeti.IsMathieuSolution.comp_neg`: solutions form a vector space, stable under `z ↦ -z`.
* `TauCeti.isModifiedMathieuSolution_comp_I_mul_iff`,
  `TauCeti.isMathieuSolution_comp_neg_I_mul_iff`: `z ↦ w (i z)` solves the modified equation if
  and only if `w` solves Mathieu's equation, and `z ↦ v (-i z)` solves Mathieu's equation if and
  only if `v` solves the modified equation.
* `TauCeti.mathieu_sin_sq_form`: with `ζ = sin² z`, Mathieu's equation becomes the algebraic form
  `ζ (1 - ζ) u'' + ½ (1 - 2ζ) u' + ¼ (a - 2q (1 - 2ζ)) u = 0` (DLMF 28.2.2).
* `TauCeti.mathieu_cos_form`: with `ζ = cos z`, it becomes
  `(1 - ζ²) u'' - ζ u' + (a + 2q - 4qζ²) u = 0` (DLMF 28.2.3).
* `TauCeti.modifiedMathieu_cosh_form`: with `ζ = cosh z`, the modified equation becomes
  `(ζ² - 1) u'' + ζ u' + (4qζ² - 2q - a) u = 0` (DLMF 28.20.2).

The algebraic forms are stated for `u = w ∘ g`, where `g` is a holomorphic right-inverse branch of
the change of variables `h` (`sin²`, `cos` or `cosh`) on an open set `U`. Differentiating
`h ∘ g = id` gives `h′(g) g′ = 1`, so `U` contains no critical value of `h`: these are the finite
singular points of the algebraic equations, `0` and `1` for DLMF 28.2.2 and `±1` for DLMF 28.2.3
and 28.20.2, where the formulations do not apply. For such a branch, the second-order chain rule
`TauCeti.deriv_deriv_comp_of_comp_eventuallyEq_id` gives
`h′(g ζ)² u′′(ζ) + h′′(g ζ) u′(ζ) = w′′(g ζ)`, and the equation for `w` turns into the one for `u`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.1, p. 406, and §19.5, p. 417.
* N. M. Temme, *Special Functions*, Wiley, 1996, §10.2.3, pp. 263–264.
* *NIST Digital Library of Mathematical Functions*, equations 28.2.1–28.2.3 and 28.20.1–28.20.2.

The computation of the algebraic forms follows lean-DLMF, `DLMF/Mathieu/Basic/Properties.lean`
(`DLMF.Mathieu.algebraic_form_sin_sq`, `DLMF.Mathieu.algebraic_form_cos`), which treats the
composition in the other direction, `z ↦ W (sin² z)`.
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- `w` is an entire solution of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0`
(DLMF 28.2.1). -/
def IsMathieuSolution (a q : ℂ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + (a - 2 * q * Complex.cos (2 * z)) * w z = 0

/-- `w` is an entire solution of the modified Mathieu equation `w'' - (a - 2q cosh 2z) w = 0`
(DLMF 28.20.1). -/
def IsModifiedMathieuSolution (a q : ℂ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z - (a - 2 * q * Complex.cosh (2 * z)) * w z = 0

variable {a q : ℂ} {w : ℂ → ℂ}

/-- Unfolding `IsMathieuSolution`. -/
theorem isMathieuSolution_def : IsMathieuSolution a q w ↔
    Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + (a - 2 * q * Complex.cos (2 * z)) * w z = 0 :=
  Iff.rfl

/-- An entire solution of Mathieu's equation is an `IsMathieuSolution`. -/
theorem IsMathieuSolution.mk (hw : Differentiable ℂ w)
    (h : ∀ z, deriv (deriv w) z + (a - 2 * q * Complex.cos (2 * z)) * w z = 0) :
    IsMathieuSolution a q w :=
  ⟨hw, h⟩

/-- A solution of Mathieu's equation is entire. -/
theorem IsMathieuSolution.differentiable (hw : IsMathieuSolution a q w) : Differentiable ℂ w :=
  hw.1

/-- A solution of Mathieu's equation satisfies `w'' + (a - 2q cos 2z) w = 0`. -/
theorem IsMathieuSolution.deriv_deriv_add (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv (deriv w) z + (a - 2 * q * Complex.cos (2 * z)) * w z = 0 :=
  hw.2 z

/-- The derivative of a solution `w` of Mathieu's equation has derivative
`-(a - 2q cos 2z) w(z)` at `z`. -/
theorem IsMathieuSolution.hasDerivAt_deriv (hw : IsMathieuSolution a q w) (z : ℂ) :
    HasDerivAt (deriv w) (-(a - 2 * q * Complex.cos (2 * z)) * w z) z := by
  convert (hw.differentiable.deriv z).hasDerivAt using 1
  linear_combination -hw.deriv_deriv_add z

/-- A sum of solutions of Mathieu's equation is a solution. -/
theorem IsMathieuSolution.add {u : ℂ → ℂ} (hu : IsMathieuSolution a q u)
    (hw : IsMathieuSolution a q w) : IsMathieuSolution a q (u + w) := by
  refine .mk (hu.differentiable.add hw.differentiable) fun z ↦ ?_
  rw [show u + w = fun y ↦ u y + w y from rfl, deriv_deriv_fun_add
    hu.differentiable.contDiff.contDiffAt hw.differentiable.contDiff.contDiffAt]
  linear_combination hu.deriv_deriv_add z + hw.deriv_deriv_add z

/-- A constant multiple of a solution of Mathieu's equation is a solution. -/
theorem IsMathieuSolution.smul (c : ℂ) (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q (c • w) := by
  refine .mk (hw.differentiable.const_smul c) fun z ↦ ?_
  have h : deriv (c • w) = c • deriv w := funext fun y ↦ deriv_const_smul c (hw.differentiable y)
  rw [h, deriv_const_smul c (hw.differentiable.deriv z)]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hw.deriv_deriv_add z

/-- The reflection `z ↦ w (-z)` of a solution of Mathieu's equation is a solution, since the
coefficient `a - 2q cos 2z` is even. -/
theorem IsMathieuSolution.comp_neg (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q fun z ↦ w (-z) := by
  refine .mk (hw.differentiable.comp differentiable_neg) fun z ↦ ?_
  have h := deriv_deriv_comp_mul_left (-1 : ℂ) w z
  simp only [neg_one_mul, neg_one_sq, one_smul] at h
  rw [h]
  simpa only [mul_neg, Complex.cos_neg] using hw.deriv_deriv_add (-z)

/-- Unfolding `IsModifiedMathieuSolution`. -/
theorem isModifiedMathieuSolution_def : IsModifiedMathieuSolution a q w ↔
    Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z - (a - 2 * q * Complex.cosh (2 * z)) * w z = 0 :=
  Iff.rfl

/-- An entire solution of the modified Mathieu equation is an `IsModifiedMathieuSolution`. -/
theorem IsModifiedMathieuSolution.mk (hw : Differentiable ℂ w)
    (h : ∀ z, deriv (deriv w) z - (a - 2 * q * Complex.cosh (2 * z)) * w z = 0) :
    IsModifiedMathieuSolution a q w :=
  ⟨hw, h⟩

/-- A solution of the modified Mathieu equation is entire. -/
theorem IsModifiedMathieuSolution.differentiable (hw : IsModifiedMathieuSolution a q w) :
    Differentiable ℂ w :=
  hw.1

/-- A solution of the modified Mathieu equation satisfies `w'' - (a - 2q cosh 2z) w = 0`. -/
theorem IsModifiedMathieuSolution.deriv_deriv_sub (hw : IsModifiedMathieuSolution a q w)
    (z : ℂ) : deriv (deriv w) z - (a - 2 * q * Complex.cosh (2 * z)) * w z = 0 :=
  hw.2 z

/-- If `w` solves Mathieu's equation, then `z ↦ w (i z)` solves the modified equation. -/
theorem IsMathieuSolution.isModifiedMathieuSolution_comp_I_mul (hw : IsMathieuSolution a q w) :
    IsModifiedMathieuSolution a q fun z ↦ w (I * z) := by
  refine .mk (hw.differentiable.comp (differentiable_id.const_mul I)) fun z ↦ ?_
  -- Put `I` on the right of the argument, where `cos_mul_I` applies.
  have harg : 2 * (I * z) = 2 * z * I := by ring
  have h := hw.deriv_deriv_add (I * z)
  rw [harg, cos_mul_I] at h
  rw [deriv_deriv_comp_mul_left, I_sq, smul_eq_mul]
  linear_combination -h

/-- If `v` solves the modified Mathieu equation, then `z ↦ v (-i z)` solves Mathieu's
equation. -/
theorem IsModifiedMathieuSolution.isMathieuSolution_comp_neg_I_mul {v : ℂ → ℂ}
    (hv : IsModifiedMathieuSolution a q v) : IsMathieuSolution a q fun z ↦ v (-I * z) := by
  refine .mk (hv.differentiable.comp (differentiable_id.const_mul (-I))) fun z ↦ ?_
  -- Put `I` on the right of the argument, where `cosh_mul_I` applies.
  have harg : 2 * (-I * z) = -(2 * z * I) := by ring
  have h := hv.deriv_deriv_sub (-I * z)
  rw [harg, cosh_neg, cosh_mul_I] at h
  rw [deriv_deriv_comp_mul_left, neg_sq, I_sq, smul_eq_mul]
  linear_combination -h

/-- `z ↦ w (i z)` solves the modified Mathieu equation if and only if `w` solves Mathieu's
equation. -/
@[simp]
theorem isModifiedMathieuSolution_comp_I_mul_iff :
    IsModifiedMathieuSolution a q (fun z ↦ w (I * z)) ↔ IsMathieuSolution a q w := by
  refine ⟨fun h ↦ ?_, IsMathieuSolution.isModifiedMathieuSolution_comp_I_mul⟩
  have h' := h.isMathieuSolution_comp_neg_I_mul
  have hw : (fun z ↦ w (I * (-I * z))) = w := by
    ext z
    congr 1
    linear_combination (-z) * I_sq
  rwa [hw] at h'

/-- `z ↦ v (-i z)` solves Mathieu's equation if and only if `v` solves the modified Mathieu
equation. -/
@[simp]
theorem isMathieuSolution_comp_neg_I_mul_iff {v : ℂ → ℂ} :
    IsMathieuSolution a q (fun z ↦ v (-(I * z))) ↔ IsModifiedMathieuSolution a q v := by
  simp only [← neg_mul]
  refine ⟨fun h ↦ ?_, IsModifiedMathieuSolution.isMathieuSolution_comp_neg_I_mul⟩
  have h' := h.isModifiedMathieuSolution_comp_I_mul
  have hv : (fun z ↦ v (-I * (I * z))) = v := by
    ext z
    congr 1
    linear_combination (-z) * I_sq
  rwa [hv] at h'

/-- **The algebraic form in `ζ = sin² z`** (DLMF 28.2.2). If `w` solves Mathieu's equation and `g`
is a holomorphic right-inverse branch of `z ↦ sin² z` on an open set `U` (which then contains
neither `0` nor `1`), then `u = w ∘ g` solves
`ζ (1 - ζ) u'' + ½ (1 - 2ζ) u' + ¼ (a - 2q (1 - 2ζ)) u = 0` on `U`. -/
theorem mathieu_sin_sq_form (hw : IsMathieuSolution a q w) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hgU : ∀ ζ ∈ U, Complex.sin (g ζ) ^ 2 = ζ) (ζ : ℂ)
    (hζ : ζ ∈ U) :
    ζ * (1 - ζ) * deriv (deriv (w ∘ g)) ζ + (1 - 2 * ζ) / 2 * deriv (w ∘ g) ζ +
      (a - 2 * q * (1 - 2 * ζ)) / 4 * (w ∘ g) ζ = 0 := by
  have hid : (fun z ↦ Complex.sin z ^ 2) ∘ g =ᶠ[𝓝 ζ] id :=
    eventually_of_mem (hU.mem_nhds hζ) hgU
  have h := deriv_deriv_comp_of_comp_eventuallyEq_id (by fun_prop)
    (hg.analyticAt (hU.mem_nhds hζ)).contDiffAt hw.differentiable.contDiff.contDiffAt hid
  -- The derivatives of `sin²` are `2 sin cos` and `2 cos² - 2 sin²`.
  have hd₁ : deriv (fun z ↦ Complex.sin z ^ 2) = fun z ↦ 2 * Complex.sin z * Complex.cos z :=
    funext fun z ↦ by rw [((hasDerivAt_sin z).fun_pow 2).deriv]; ring
  have hd₂ : deriv (fun z ↦ 2 * Complex.sin z * Complex.cos z) (g ζ) =
      2 * Complex.cos (g ζ) ^ 2 - 2 * Complex.sin (g ζ) ^ 2 := by
    rw [(((hasDerivAt_sin (g ζ)).const_mul 2).fun_mul (hasDerivAt_cos (g ζ))).deriv]; ring
  rw [hd₁, hd₂] at h
  rw [Function.comp_apply]
  linear_combination (h + hw.deriv_deriv_add (g ζ)) / 4 +
    (q * w (g ζ) - Complex.sin (g ζ) ^ 2 * deriv (deriv (w ∘ g)) ζ - deriv (w ∘ g) ζ / 2) *
      Complex.sin_sq_add_cos_sq (g ζ) +
    q * w (g ζ) / 2 * Complex.cos_two_mul (g ζ) -
    ((1 - ζ - Complex.sin (g ζ) ^ 2) * deriv (deriv (w ∘ g)) ζ - deriv (w ∘ g) ζ +
      q * w (g ζ)) * hgU ζ hζ

/-- **The algebraic form in `ζ = cos z`** (DLMF 28.2.3). If `w` solves Mathieu's equation and `g`
is a holomorphic right-inverse branch of `cos` on an open set `U` (which then contains neither `1`
nor `-1`), then `u = w ∘ g` solves `(1 - ζ²) u'' - ζ u' + (a + 2q - 4qζ²) u = 0` on `U`. -/
theorem mathieu_cos_form (hw : IsMathieuSolution a q w) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hgU : ∀ ζ ∈ U, Complex.cos (g ζ) = ζ) (ζ : ℂ) (hζ : ζ ∈ U) :
    (1 - ζ ^ 2) * deriv (deriv (w ∘ g)) ζ - ζ * deriv (w ∘ g) ζ +
      (a + 2 * q - 4 * q * ζ ^ 2) * (w ∘ g) ζ = 0 := by
  have hid : Complex.cos ∘ g =ᶠ[𝓝 ζ] id := eventually_of_mem (hU.mem_nhds hζ) hgU
  have h := deriv_deriv_comp_of_comp_eventuallyEq_id (by fun_prop)
    (hg.analyticAt (hU.mem_nhds hζ)).contDiffAt hw.differentiable.contDiff.contDiffAt hid
  -- The derivatives of `cos` are `-sin` and `-cos`.
  rw [Complex.deriv_cos', (hasDerivAt_sin (g ζ)).fun_neg.deriv] at h
  rw [Function.comp_apply]
  linear_combination h + hw.deriv_deriv_add (g ζ) - deriv (deriv (w ∘ g)) ζ *
      Complex.sin_sq_add_cos_sq (g ζ) + 2 * q * w (g ζ) * Complex.cos_two_mul (g ζ) +
    ((Complex.cos (g ζ) + ζ) * deriv (deriv (w ∘ g)) ζ + deriv (w ∘ g) ζ +
      4 * q * (ζ + Complex.cos (g ζ)) * w (g ζ)) * hgU ζ hζ

/-- **The algebraic form of the modified equation in `ζ = cosh z`** (DLMF 28.20.2). If `w` solves
the modified Mathieu equation and `g` is a holomorphic right-inverse branch of `cosh` on an open
set `U` (which then contains neither `1` nor `-1`), then `u = w ∘ g` solves
`(ζ² - 1) u'' + ζ u' + (4qζ² - 2q - a) u = 0` on `U`. -/
theorem modifiedMathieu_cosh_form (hw : IsModifiedMathieuSolution a q w) {U : Set ℂ}
    (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hgU : ∀ ζ ∈ U, Complex.cosh (g ζ) = ζ) (ζ : ℂ) (hζ : ζ ∈ U) :
    (ζ ^ 2 - 1) * deriv (deriv (w ∘ g)) ζ + ζ * deriv (w ∘ g) ζ +
      (4 * q * ζ ^ 2 - 2 * q - a) * (w ∘ g) ζ = 0 := by
  have hid : Complex.cosh ∘ g =ᶠ[𝓝 ζ] id := eventually_of_mem (hU.mem_nhds hζ) hgU
  have h := deriv_deriv_comp_of_comp_eventuallyEq_id (by fun_prop)
    (hg.analyticAt (hU.mem_nhds hζ)).contDiffAt hw.differentiable.contDiff.contDiffAt hid
  -- The derivatives of `cosh` are `sinh` and `cosh`.
  rw [Complex.deriv_cosh, Complex.deriv_sinh] at h
  rw [Function.comp_apply]
  linear_combination h + hw.deriv_deriv_sub (g ζ) + (deriv (deriv (w ∘ g)) ζ + 2 * q * w (g ζ)) *
      Complex.cosh_sq_sub_sinh_sq (g ζ) - 2 * q * w (g ζ) * Complex.cosh_two_mul (g ζ) -
    ((ζ + Complex.cosh (g ζ)) * deriv (deriv (w ∘ g)) ζ + deriv (w ∘ g) ζ +
      4 * q * (ζ + Complex.cosh (g ζ)) * w (g ζ)) * hgU ζ hζ

end TauCeti
