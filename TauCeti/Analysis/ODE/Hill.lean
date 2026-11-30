/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.ODE.Propagator
import TauCeti.Analysis.ODE.Propagator.Holomorphic.Basic
import TauCeti.Analysis.ODE.SecondOrder.Linear
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hill's equation on the real line

Let `Q : ℝ → ℝ` be continuous and `λ : ℂ`. This file develops the basic theory of Hill's
equation

  `w'' + (λ + Q(x)) w = 0`

for `C²` functions `w : ℝ → ℂ` on `ℝ` (`TauCeti.IsHillSolution`):

* characteristic API, linearity, complex conjugation, real-valued reduction, translation,
  reflection, and linear rescaling (`TauCeti.isHillSolution_comp_const_mul_iff`);
* global existence and uniqueness from Cauchy data at any point (`TauCeti.exists_isHillSolution`,
  `TauCeti.IsHillSolution.eq_of_eq_of_deriv_eq`), and constancy of the Wronskian
  (`TauCeti.IsHillSolution.wronskian_eq`);
* the fundamental pair `TauCeti.hillWI Q λ` (`w(0) = 1`, `w'(0) = 0`) and `TauCeti.hillWII Q λ`
  (`w(0) = 0`, `w'(0) = 1`), the basis expansion (`TauCeti.IsHillSolution.eq_add`), and the unit
  Wronskian identity (`TauCeti.hillWI_mul_deriv_hillWII_sub`);
* the period-shift formulas for a `T`-periodic potential (`TauCeti.hillWI_add_of_periodic`,
  `TauCeti.hillWII_add_of_periodic`), parity for an even potential (`TauCeti.hillWI_neg`,
  `TauCeti.hillWII_neg`), and reality for real `λ` (`TauCeti.hillWI_ofReal_im`,
  `TauCeti.hillWII_ofReal_im`);
* entire dependence of `hillWI`, `hillWII` and their `x`-derivatives on `λ`
  (`TauCeti.differentiable_hillWI`, `TauCeti.differentiable_deriv_hillWI`,
  `TauCeti.differentiable_hillWII`, `TauCeti.differentiable_deriv_hillWII`) via the affine
  propagator (`TauCeti.differentiable_propagator_smul_add`);
* variation-of-constants integral formulas
  (`TauCeti.IsHillSolution.eq_cos_add_sin_div_sub_integral`,
  `TauCeti.IsHillSolution.deriv_eq_neg_sin_add_cos_sub_integral`) and the uniform exponential growth
  bounds for `|λ| ≥ 1` (`TauCeti.norm_hillWI_le`, `TauCeti.norm_hillWII_le_div`,
  `TauCeti.norm_hillWII_le`);
* explicit formulas when `Q = 0`, including `w_I(π, -1) = cosh π`
  (`TauCeti.hillWI_zero_potential`, `TauCeti.hillWII_zero_potential`,
  `TauCeti.hillWI_zero_potential_neg_one_pi`).

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §19.12.
* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, §1.4, §2.6.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Set MeasureTheory
open scoped Real

namespace TauCeti

section Solution

variable {Q : ℝ → ℝ} {lam : ℂ} {u w : ℝ → ℂ}

/-- A `C²` function `w : ℝ → ℂ` solves Hill's equation `w'' + (λ + Q(x)) w = 0` on `ℝ`. -/
def IsHillSolution (Q : ℝ → ℝ) (lam : ℂ) (w : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 w ∧ ∀ x, deriv (deriv w) x + (lam + Q x) * w x = 0

/-- Unfolding `TauCeti.IsHillSolution`. -/
theorem isHillSolution_iff :
    IsHillSolution Q lam w ↔
      ContDiff ℝ 2 w ∧ ∀ x, deriv (deriv w) x + (lam + Q x) * w x = 0 :=
  (Iff.rfl)

/-- A solution of Hill's equation is `C²` on `ℝ`. -/
theorem IsHillSolution.contDiff (hw : IsHillSolution Q lam w) : ContDiff ℝ 2 w :=
  hw.1

/-- Pointwise differential equation satisfied by a Hill solution. -/
theorem IsHillSolution.eq (hw : IsHillSolution Q lam w) (x : ℝ) :
    deriv (deriv w) x + (lam + Q x) * w x = 0 :=
  hw.2 x

/-- A Hill solution is differentiable with derivative `deriv w`. -/
theorem IsHillSolution.hasDerivAt (hw : IsHillSolution Q lam w) (x : ℝ) :
    HasDerivAt w (deriv w x) x :=
  (hw.contDiff.contDiffOn.hasDerivAt_and_hasDerivAt_deriv isOpen_univ (mem_univ x)).1

/-- The derivative of a Hill solution has derivative `-(λ + Q(x)) w(x)` at `x`. -/
theorem IsHillSolution.hasDerivAt_deriv (hw : IsHillSolution Q lam w) (x : ℝ) :
    HasDerivAt (deriv w) (-(lam + Q x) * w x) x := by
  have h := (hw.contDiff.contDiffOn.hasDerivAt_and_hasDerivAt_deriv isOpen_univ (mem_univ x)).2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  exact h.congr_deriv (by linear_combination hw.eq x)

/-- A Hill solution is differentiable on `ℝ`. -/
theorem IsHillSolution.differentiable (hw : IsHillSolution Q lam w) : Differentiable ℝ w :=
  fun x ↦ (hw.hasDerivAt x).differentiableAt

/-- The derivative of a Hill solution is differentiable on `ℝ`. -/
theorem IsHillSolution.differentiable_deriv (hw : IsHillSolution Q lam w) :
    Differentiable ℝ (deriv w) :=
  fun x ↦ (hw.hasDerivAt_deriv x).differentiableAt

/-- A Hill solution is continuous on `ℝ`. -/
theorem IsHillSolution.continuous (hw : IsHillSolution Q lam w) : Continuous w :=
  hw.differentiable.continuous

/-- The derivative of a Hill solution is continuous on `ℝ`. -/
theorem IsHillSolution.continuous_deriv (hw : IsHillSolution Q lam w) : Continuous (deriv w) :=
  hw.differentiable_deriv.continuous

/-- Second iterated derivative of a Hill solution. -/
theorem IsHillSolution.iteratedDeriv_two (hw : IsHillSolution Q lam w) (x : ℝ) :
    iteratedDeriv 2 w x = -(lam + Q x) * w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linear_combination hw.eq x

/-- Characterization of `TauCeti.IsHillSolution` in terms of `iteratedDeriv 2`. -/
theorem isHillSolution_iff_iteratedDeriv :
    IsHillSolution Q lam w ↔
      ContDiff ℝ 2 w ∧ ∀ x, iteratedDeriv 2 w x = -(lam + Q x) * w x := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one, add_eq_zero_iff_eq_neg, neg_mul]

private lemma continuousOn_neg_add_potential (hQ : Continuous Q) (lam : ℂ) :
    ContinuousOn (fun x : ℝ ↦ -(lam + (Q x : ℂ))) univ :=
  (continuousOn_const.add (Complex.continuous_ofReal.comp hQ).continuousOn).neg

/-- A pair `(w, v)` solving the first-order system `w' = v`, `v' = -(λ + Q(x)) w` with continuous
`Q` gives a `C²` Hill solution. -/
theorem isHillSolution_of_hasDerivAt (hQ : Continuous Q) {v : ℝ → ℂ}
    (hw : ∀ x, HasDerivAt w (v x) x) (hv : ∀ x, HasDerivAt v (-(lam + Q x) * w x) x) :
    IsHillSolution Q lam w := by
  obtain ⟨hc, heq⟩ := contDiffOn_two_of_hasDerivAt isOpen_univ
    (continuousOn_neg_add_potential hQ lam) (fun x _ ↦ hw x)
    (fun x _ ↦ (hv x).congr_deriv (by ring))
  exact isHillSolution_iff_iteratedDeriv.2 ⟨contDiffOn_univ.1 hc, fun x ↦ by
    simpa [neg_mul] using heq x (mem_univ x)⟩

/-- The zero function solves Hill's equation. -/
@[simp]
theorem isHillSolution_zero (Q : ℝ → ℝ) (lam : ℂ) : IsHillSolution Q lam 0 := by
  refine ⟨contDiff_const, fun x ↦ ?_⟩
  simp

/-- The sum of two Hill solutions is a Hill solution. -/
theorem IsHillSolution.add (hu : IsHillSolution Q lam u) (hw : IsHillSolution Q lam w) :
    IsHillSolution Q lam (u + w) := by
  refine ⟨hu.contDiff.add hw.contDiff, fun x ↦ ?_⟩
  have hd1 : deriv (u + w) = deriv u + deriv w :=
    funext fun y ↦ deriv_add (hu.differentiable y) (hw.differentiable y)
  have hd : deriv (deriv (u + w)) x = deriv (deriv u) x + deriv (deriv w) x := by
    rw [hd1]
    exact deriv_add (hu.differentiable_deriv x) (hw.differentiable_deriv x)
  rw [hd, Pi.add_apply]
  linear_combination hu.eq x + hw.eq x

/-- Negating a Hill solution gives a Hill solution. -/
theorem IsHillSolution.neg (hw : IsHillSolution Q lam w) : IsHillSolution Q lam (-w) := by
  refine ⟨hw.contDiff.neg, fun x ↦ ?_⟩
  have hd1 : deriv (-w) = -deriv w := funext fun y ↦ deriv.neg
  have hd : deriv (deriv (-w)) x = -deriv (deriv w) x := by
    rw [hd1]
    exact deriv.neg
  rw [hd, Pi.neg_apply]
  linear_combination -hw.eq x

/-- The difference of two Hill solutions is a Hill solution. -/
theorem IsHillSolution.sub (hu : IsHillSolution Q lam u) (hw : IsHillSolution Q lam w) :
    IsHillSolution Q lam (u - w) :=
  sub_eq_add_neg u w ▸ hu.add hw.neg

/-- Scaling a Hill solution by a complex constant gives a Hill solution. -/
theorem IsHillSolution.smul (c : ℂ) (hw : IsHillSolution Q lam w) :
    IsHillSolution Q lam (c • w) := by
  refine ⟨hw.contDiff.const_smul c, fun x ↦ ?_⟩
  have hd1 : deriv (c • w) = c • deriv w :=
    funext fun y ↦ deriv_const_smul c (hw.differentiable y)
  have hd : deriv (deriv (c • w)) x = c * deriv (deriv w) x := by
    rw [hd1]
    exact deriv_const_smul c (hw.differentiable_deriv x)
  rw [hd, Pi.smul_apply, smul_eq_mul]
  linear_combination c * hw.eq x

/-- Translating a Hill solution by `a` shifts the potential by `a`. -/
theorem IsHillSolution.comp_add (hw : IsHillSolution Q lam w) (a : ℝ) :
    IsHillSolution (fun x ↦ Q (x + a)) lam (fun x ↦ w (x + a)) := by
  refine isHillSolution_iff_iteratedDeriv.2 ⟨hw.contDiff.comp (contDiff_id.add contDiff_const),
    fun x ↦ ?_⟩
  rw [congrFun (iteratedDeriv_comp_add_const 2 w a) x, hw.iteratedDeriv_two (x + a)]

/-- Translating a solution of Hill's equation by a period `T` of `Q` gives another solution. -/
theorem IsHillSolution.comp_add_of_periodic {T : ℝ} (hper : Function.Periodic Q T)
    (hw : IsHillSolution Q lam w) : IsHillSolution Q lam (fun x ↦ w (x + T)) := by
  simpa only [hper _] using hw.comp_add T

/-- Reflecting `x ↦ w (-x)` transforms `Q` to `x ↦ Q (-x)`. -/
theorem IsHillSolution.comp_neg (hw : IsHillSolution Q lam w) :
    IsHillSolution (fun x ↦ Q (-x)) lam (fun x ↦ w (-x)) := by
  refine isHillSolution_iff_iteratedDeriv.2 ⟨hw.contDiff.comp contDiff_neg, fun x ↦ ?_⟩
  rw [iteratedDeriv_comp_neg 2 w x, neg_one_sq, one_smul, hw.iteratedDeriv_two (-x)]

/-- For an even potential `Q`, `x ↦ w (-x)` is again a solution. -/
theorem IsHillSolution.comp_neg_of_even (heven : ∀ x, Q (-x) = Q x)
    (hw : IsHillSolution Q lam w) : IsHillSolution Q lam (fun x ↦ w (-x)) := by
  simpa only [heven] using hw.comp_neg

/-- Reflecting `x ↦ w (a - x)` transforms `Q` to `x ↦ Q (a - x)`. -/
theorem IsHillSolution.comp_const_sub (hw : IsHillSolution Q lam w) (a : ℝ) :
    IsHillSolution (fun x ↦ Q (a - x)) lam (fun x ↦ w (a - x)) := by
  refine isHillSolution_iff_iteratedDeriv.2 ⟨hw.contDiff.comp (contDiff_const.sub contDiff_id),
    fun x ↦ ?_⟩
  rw [congrFun (iteratedDeriv_comp_const_sub 2 w a) x, neg_one_sq, one_smul,
    hw.iteratedDeriv_two (a - x)]

/-- Rescaling the independent variable by `c : ℝ` rescales `λ` and `Q(c ·)` by `c²`. -/
theorem IsHillSolution.comp_const_mul (hw : IsHillSolution Q lam w) (c : ℝ) :
    IsHillSolution (fun x ↦ c ^ 2 * Q (c * x)) ((c : ℂ) ^ 2 * lam) (fun x ↦ w (c * x)) := by
  refine isHillSolution_iff_iteratedDeriv.2 ⟨hw.contDiff.comp (contDiff_const.mul contDiff_id),
    fun x ↦ ?_⟩
  have h := congrFun (iteratedDeriv_comp_const_smul hw.contDiff c) x
  rw [h, hw.iteratedDeriv_two (c * x), Complex.real_smul, Complex.ofReal_pow]
  push_cast
  ring

/-- For `c ≠ 0`, `w` solves Hill's equation for `(λ, Q)` if and only if `x ↦ w (c * x)` solves
Hill's equation for `(c² λ, c² Q(c ·))`. -/
theorem isHillSolution_comp_const_mul_iff {c : ℝ} (hc : c ≠ 0) :
    IsHillSolution (fun x ↦ c ^ 2 * Q (c * x)) ((c : ℂ) ^ 2 * lam) (fun x ↦ w (c * x)) ↔
      IsHillSolution Q lam w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_const_mul c⟩
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hinv := h.comp_const_mul c⁻¹
  have hQ : (fun x ↦ c⁻¹ ^ 2 * (c ^ 2 * Q (c * (c⁻¹ * x)))) = Q :=
    funext fun x ↦ by field_simp
  have hw : (fun x ↦ w (c * (c⁻¹ * x))) = w := funext fun x ↦ by field_simp
  have hlam : (c⁻¹ : ℂ) ^ 2 * ((c : ℂ) ^ 2 * lam) = lam := by field_simp
  simpa only [hQ, hw, hlam, Complex.ofReal_inv] using hinv

/-- Complex conjugation maps a solution for `λ` to a solution for `star λ`. -/
theorem IsHillSolution.star (hw : IsHillSolution Q lam w) :
    IsHillSolution Q (star lam) (fun x ↦ star (w x)) := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw.contDiff, fun x ↦ ?_⟩
  have hd1 : deriv (fun y ↦ Star.star (w y)) = fun y ↦ Star.star (deriv w y) :=
    funext fun y ↦ deriv.star (f := w) (x := y)
  rw [hd1, deriv.star]
  have h := congrArg Star.star (hw.eq x)
  simpa [star_add, star_mul, mul_comm] using h

/-- A real-valued function `w : ℝ → ℝ` lifts to a Hill solution for real `λ` if and only if
it is `C²` and satisfies `w'' + (λ + Q(x)) w = 0` in `ℝ`. -/
theorem isHillSolution_ofReal_iff (lam : ℝ) (w : ℝ → ℝ) :
    IsHillSolution Q (lam : ℂ) (fun x ↦ (w x : ℂ)) ↔
      ContDiff ℝ 2 w ∧ ∀ x, deriv (deriv w) x + (lam + Q x) * w x = 0 := by
  have hderiv : ∀ u : ℝ → ℝ, Differentiable ℝ u →
      deriv (fun x : ℝ ↦ (u x : ℂ)) = fun x : ℝ ↦ ((deriv u x : ℝ) : ℂ) :=
    fun u hu ↦ funext fun x ↦ (hu x).hasDerivAt.ofReal_comp.deriv
  have hderiv2 : ContDiff ℝ 2 w → deriv (deriv (fun x : ℝ ↦ (w x : ℂ))) =
      fun x : ℝ ↦ ((deriv (deriv w) x : ℝ) : ℂ) := fun hcR ↦ by
    have hd1 := hderiv w (hcR.differentiable (by norm_num))
    have hdd : Differentiable ℝ (deriv w) := fun x ↦
      (hcR.contDiffOn.hasDerivAt_and_hasDerivAt_deriv isOpen_univ (mem_univ x)).2.differentiableAt
    rw [hd1]
    exact hderiv (deriv w) hdd
  constructor
  · rintro ⟨hc, heq⟩
    have hcR : ContDiff ℝ 2 w := Complex.reCLM.contDiff.comp hc
    refine ⟨hcR, fun x ↦ ?_⟩
    have hx := heq x
    rw [hderiv2 hcR] at hx
    dsimp only at hx
    exact_mod_cast hx
  · rintro ⟨hcR, heq⟩
    refine ⟨Complex.ofRealCLM.contDiff.comp hcR, fun x ↦ ?_⟩
    rw [hderiv2 hcR]
    dsimp only
    exact_mod_cast heq x

end Solution

section ExistenceUniqueness

variable {Q : ℝ → ℝ} {lam : ℂ} {u w : ℝ → ℂ}

/-- **Existence of Hill solutions.** For continuous `Q : ℝ → ℝ`, any `λ : ℂ`, basepoint
`x₀ : ℝ`, and initial data `(w₀, w₁)`, there is a global `C²` solution satisfying
`w(x₀) = w₀` and `w'(x₀) = w₁`. -/
theorem exists_isHillSolution (hQ : Continuous Q) (lam : ℂ) (x₀ : ℝ) (w₀ w₁ : ℂ) :
    ∃ w, IsHillSolution Q lam w ∧ w x₀ = w₀ ∧ deriv w x₀ = w₁ := by
  obtain ⟨w, hwc, hweq, h0, h1⟩ := exists_contDiffOn_iteratedDeriv_eq_mul isOpen_univ
    ordConnected_univ (continuousOn_neg_add_potential hQ lam) (mem_univ x₀) w₀ w₁
  refine ⟨w, isHillSolution_iff_iteratedDeriv.2
    ⟨contDiffOn_univ.1 hwc, fun x ↦ ?_⟩, h0, h1⟩
  simpa [neg_mul] using hweq x (mem_univ x)

/-- **Uniqueness of Hill solutions.** If `Q` is continuous, two solutions agreeing in value and
derivative at some point `x₀` are equal everywhere on `ℝ`. -/
theorem IsHillSolution.eq_of_eq_of_deriv_eq (hQ : Continuous Q) (hu : IsHillSolution Q lam u)
    (hw : IsHillSolution Q lam w) {x₀ : ℝ} (h₀ : u x₀ = w x₀)
    (h₁ : deriv u x₀ = deriv w x₀) : u = w := by
  have huq := isHillSolution_iff_iteratedDeriv.1 hu
  have hwq := isHillSolution_iff_iteratedDeriv.1 hw
  refine funext fun x ↦ eqOn_of_iteratedDeriv_eq_mul isOpen_univ ordConnected_univ
    (continuousOn_neg_add_potential hQ lam)
    huq.1.contDiffOn (fun y _ ↦ by simpa [neg_mul] using huq.2 y)
    hwq.1.contDiffOn (fun y _ ↦ by simpa [neg_mul] using hwq.2 y)
    (mem_univ x₀) h₀ h₁ (mem_univ x)

/-- A Hill solution vanishing together with its derivative at some point is identically zero. -/
theorem IsHillSolution.eq_zero_of_eq_zero (hQ : Continuous Q) (hw : IsHillSolution Q lam w)
    {x₀ : ℝ} (h₀ : w x₀ = 0) (h₁ : deriv w x₀ = 0) : w = 0 :=
  hw.eq_of_eq_of_deriv_eq hQ (isHillSolution_zero Q lam) h₀ (by simpa using h₁)

/-- **Constancy of the Wronskian.** The Wronskian `u w' - u' w` of two Hill solutions is
independent of `x`, with no regularity assumption on `Q`. -/
theorem IsHillSolution.wronskian_eq (hu : IsHillSolution Q lam u)
    (hw : IsHillSolution Q lam w) (x y : ℝ) :
    u x * deriv w x - deriv u x * w x = u y * deriv w y - deriv u y * w y := by
  have huq := isHillSolution_iff_iteratedDeriv.1 hu
  have hwq := isHillSolution_iff_iteratedDeriv.1 hw
  exact wronskian_eq_of_iteratedDeriv_eq_mul (𝕜 := ℝ) (𝔸 := ℂ) isOpen_univ
    isPreconnected_univ huq.1.contDiffOn (fun t _ ↦ by simpa [neg_mul] using huq.2 t)
    hwq.1.contDiffOn (fun t _ ↦ by simpa [neg_mul] using hwq.2 t) (mem_univ x) (mem_univ y)

end ExistenceUniqueness

section BasicSolutions

/-- For continuous `Q`, the basic solution `w_I(x, λ)` of Hill's equation satisfying `w(0) = 1`
and `w'(0) = 0`. When `Q` is not continuous, the value is unspecified (an arbitrary solution with
these Cauchy data if one exists, and `0` otherwise). -/
noncomputable def hillWI (Q : ℝ → ℝ) (lam : ℂ) : ℝ → ℂ :=
  open scoped Classical in
  if h : ∃ w, IsHillSolution Q lam w ∧ w 0 = 1 ∧ deriv w 0 = 0 then h.choose else 0

/-- For continuous `Q`, the basic solution `w_II(x, λ)` of Hill's equation satisfying `w(0) = 0`
and `w'(0) = 1`. When `Q` is not continuous, the value is unspecified (an arbitrary solution with
these Cauchy data if one exists, and `0` otherwise). -/
noncomputable def hillWII (Q : ℝ → ℝ) (lam : ℂ) : ℝ → ℂ :=
  open scoped Classical in
  if h : ∃ w, IsHillSolution Q lam w ∧ w 0 = 0 ∧ deriv w 0 = 1 then h.choose else 0

/-- Definition of `TauCeti.hillWI`. -/
theorem hillWI_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillWI Q lam =
      (open scoped Classical in
        if h : ∃ w, IsHillSolution Q lam w ∧ w 0 = 1 ∧ deriv w 0 = 0 then h.choose else 0) :=
  (rfl)

/-- Definition of `TauCeti.hillWII`. -/
theorem hillWII_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillWII Q lam =
      (open scoped Classical in
        if h : ∃ w, IsHillSolution Q lam w ∧ w 0 = 0 ∧ deriv w 0 = 1 then h.choose else 0) :=
  (rfl)

variable {Q : ℝ → ℝ}

private lemma hillWI_spec (hQ : Continuous Q) (lam : ℂ) :
    IsHillSolution Q lam (hillWI Q lam) ∧ hillWI Q lam 0 = 1 ∧ deriv (hillWI Q lam) 0 = 0 := by
  classical
  have hex := exists_isHillSolution hQ lam 0 1 0
  rw [hillWI_def, dite_eq_left hex]
  exact hex.choose_spec

private lemma hillWII_spec (hQ : Continuous Q) (lam : ℂ) :
    IsHillSolution Q lam (hillWII Q lam) ∧ hillWII Q lam 0 = 0 ∧ deriv (hillWII Q lam) 0 = 1 := by
  classical
  have hex := exists_isHillSolution hQ lam 0 0 1
  rw [hillWII_def, dite_eq_left hex]
  exact hex.choose_spec

/-- `hillWI Q λ` solves Hill's equation. -/
theorem isHillSolution_hillWI (hQ : Continuous Q) (lam : ℂ) :
    IsHillSolution Q lam (hillWI Q lam) :=
  (hillWI_spec hQ lam).1

/-- `hillWII Q λ` solves Hill's equation. -/
theorem isHillSolution_hillWII (hQ : Continuous Q) (lam : ℂ) :
    IsHillSolution Q lam (hillWII Q lam) :=
  (hillWII_spec hQ lam).1

/-- Initial value `w_I(0, λ) = 1`. -/
@[simp]
theorem hillWI_zero (hQ : Continuous Q) (lam : ℂ) : hillWI Q lam 0 = 1 :=
  (hillWI_spec hQ lam).2.1

/-- Initial derivative `w_I'(0, λ) = 0`. -/
@[simp]
theorem deriv_hillWI_zero (hQ : Continuous Q) (lam : ℂ) : deriv (hillWI Q lam) 0 = 0 :=
  (hillWI_spec hQ lam).2.2

/-- Initial value `w_II(0, λ) = 0`. -/
@[simp]
theorem hillWII_zero (hQ : Continuous Q) (lam : ℂ) : hillWII Q lam 0 = 0 :=
  (hillWII_spec hQ lam).2.1

/-- Initial derivative `w_II'(0, λ) = 1`. -/
@[simp]
theorem deriv_hillWII_zero (hQ : Continuous Q) (lam : ℂ) : deriv (hillWII Q lam) 0 = 1 :=
  (hillWII_spec hQ lam).2.2

/-- Uniqueness characterization of `hillWI`: any Hill solution with `w(0) = 1`, `w'(0) = 0` equals
`hillWI Q λ`. -/
theorem eq_hillWI (hQ : Continuous Q) {lam : ℂ} {w : ℝ → ℂ} (hw : IsHillSolution Q lam w)
    (h0 : w 0 = 1) (h1 : deriv w 0 = 0) : w = hillWI Q lam :=
  hw.eq_of_eq_of_deriv_eq hQ (isHillSolution_hillWI hQ lam)
    (by rw [h0, hillWI_zero hQ]) (by rw [h1, deriv_hillWI_zero hQ])

/-- Uniqueness characterization of `hillWII`: any Hill solution with `w(0) = 0`, `w'(0) = 1` equals
`hillWII Q λ`. -/
theorem eq_hillWII (hQ : Continuous Q) {lam : ℂ} {w : ℝ → ℂ} (hw : IsHillSolution Q lam w)
    (h0 : w 0 = 0) (h1 : deriv w 0 = 1) : w = hillWII Q lam :=
  hw.eq_of_eq_of_deriv_eq hQ (isHillSolution_hillWII hQ lam)
    (by rw [h0, hillWII_zero hQ]) (by rw [h1, deriv_hillWII_zero hQ])

/-- **Basis expansion.** Every solution of Hill's equation is `w(0) w_I + w'(0) w_II`. -/
theorem IsHillSolution.eq_add (hQ : Continuous Q) {lam : ℂ} {w : ℝ → ℂ}
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    w x = w 0 * hillWI Q lam x + deriv w 0 * hillWII Q lam x := by
  set rhs : ℝ → ℂ := w 0 • hillWI Q lam + deriv w 0 • hillWII Q lam
  have hrhs : IsHillSolution Q lam rhs :=
    ((isHillSolution_hillWI hQ lam).smul (w 0)).add
      ((isHillSolution_hillWII hQ lam).smul (deriv w 0))
  have hI := isHillSolution_hillWI hQ lam
  have hII := isHillSolution_hillWII hQ lam
  have h0 : w 0 = rhs 0 := by simp [rhs, hQ]
  have h1 : deriv w 0 = deriv rhs 0 := by
    have hd :
        deriv rhs 0 = deriv (w 0 • hillWI Q lam) 0 + deriv (deriv w 0 • hillWII Q lam) 0 :=
      deriv_add ((hI.smul _).differentiable 0) ((hII.smul _).differentiable 0)
    rw [hd, deriv_const_smul _ (hI.differentiable 0), deriv_const_smul _ (hII.differentiable 0)]
    simp [hQ]
  exact congrFun (hw.eq_of_eq_of_deriv_eq hQ hrhs h0 h1) x

/-- **Unit Wronskian of the basic solutions.** `w_I w_II' - w_I' w_II = 1`, with no periodicity
needed on `Q`. -/
theorem hillWI_mul_deriv_hillWII_sub (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    hillWI Q lam x * deriv (hillWII Q lam) x - deriv (hillWI Q lam) x * hillWII Q lam x = 1 := by
  rw [(isHillSolution_hillWI hQ lam).wronskian_eq (isHillSolution_hillWII hQ lam) x 0,
    hillWI_zero hQ, deriv_hillWII_zero hQ, deriv_hillWI_zero hQ, hillWII_zero hQ]
  ring

/-- **Period shift of `w_I`** (DLMF 28.29.4 for general period `T`):
`w_I(x + T) = w_I(T) w_I(x) + w_I'(T) w_II(x)`. -/
theorem hillWI_add_of_periodic (hQ : Continuous Q) {T : ℝ} (hper : Function.Periodic Q T)
    (lam : ℂ) (x : ℝ) :
    hillWI Q lam (x + T) =
      hillWI Q lam T * hillWI Q lam x + deriv (hillWI Q lam) T * hillWII Q lam x := by
  have hs := ((isHillSolution_hillWI hQ lam).comp_add_of_periodic hper).eq_add hQ x
  have hd : deriv (fun t ↦ hillWI Q lam (t + T)) 0 = deriv (hillWI Q lam) T := by
    rw [deriv_comp_add_const, zero_add]
  simpa only [zero_add, hd] using hs

/-- **Period shift of `w_II`** (DLMF 28.29.5 for general period `T`):
`w_II(x + T) = w_II(T) w_I(x) + w_II'(T) w_II(x)`. -/
theorem hillWII_add_of_periodic (hQ : Continuous Q) {T : ℝ} (hper : Function.Periodic Q T)
    (lam : ℂ) (x : ℝ) :
    hillWII Q lam (x + T) =
      hillWII Q lam T * hillWI Q lam x + deriv (hillWII Q lam) T * hillWII Q lam x := by
  have hs := ((isHillSolution_hillWII hQ lam).comp_add_of_periodic hper).eq_add hQ x
  have hd : deriv (fun t ↦ hillWII Q lam (t + T)) 0 = deriv (hillWII Q lam) T := by
    rw [deriv_comp_add_const, zero_add]
  simpa only [zero_add, hd] using hs

/-- For an even potential, `w_I(-x, λ) = w_I(x, λ)`. -/
theorem hillWI_neg (hQ : Continuous Q) (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) (x : ℝ) :
    hillWI Q lam (-x) = hillWI Q lam x := by
  have hs := (isHillSolution_hillWI hQ lam).comp_neg_of_even heven
  have h1 : deriv (fun t ↦ hillWI Q lam (-t)) 0 = 0 := by
    rw [deriv_comp_neg, neg_zero, deriv_hillWI_zero hQ, neg_zero]
  exact congrFun (eq_hillWI hQ hs (by simp [hillWI_zero hQ]) h1) x

/-- For an even potential, `w_II(-x, λ) = -w_II(x, λ)`. -/
theorem hillWII_neg (hQ : Continuous Q) (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) (x : ℝ) :
    hillWII Q lam (-x) = -hillWII Q lam x := by
  have hs := ((isHillSolution_hillWII hQ lam).comp_neg_of_even heven).neg
  have h1 : deriv (fun t ↦ -hillWII Q lam (-t)) 0 = 1 := by
    have hneg : (fun t ↦ -hillWII Q lam (-t)) = -(fun t ↦ hillWII Q lam (-t)) := rfl
    rw [hneg, deriv.neg, deriv_comp_neg, neg_zero, neg_neg, deriv_hillWII_zero hQ]
  exact neg_eq_iff_eq_neg.mp (congrFun (eq_hillWII hQ hs (by simp [hillWII_zero hQ]) h1) x)

/-- Conjugation symmetry of `w_I`: `w_I(x, conj λ) = conj (w_I(x, λ))`. -/
theorem hillWI_star (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    hillWI Q (star lam) x = star (hillWI Q lam x) := by
  have hs := (isHillSolution_hillWI hQ lam).star
  have hd : deriv (fun t ↦ star (hillWI Q lam t)) 0 = 0 := by
    rw [deriv.star, deriv_hillWI_zero hQ, star_zero]
  exact (congrFun (eq_hillWI hQ hs (by simp [hillWI_zero hQ]) hd) x).symm

/-- Conjugation symmetry of `w_II`: `w_II(x, conj λ) = conj (w_II(x, λ))`. -/
theorem hillWII_star (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    hillWII Q (star lam) x = star (hillWII Q lam x) := by
  have hs := (isHillSolution_hillWII hQ lam).star
  have hd : deriv (fun t ↦ star (hillWII Q lam t)) 0 = 1 := by
    rw [deriv.star, deriv_hillWII_zero hQ, star_one]
  exact (congrFun (eq_hillWII hQ hs (by simp [hillWII_zero hQ]) hd) x).symm

/-- For real `λ`, `star (w_I(x, λ)) = w_I(x, λ)`. -/
theorem star_hillWI_ofReal (hQ : Continuous Q) (lam x : ℝ) :
    star (hillWI Q lam x) = hillWI Q lam x := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using (hillWI_star hQ lam x).symm

/-- For real `λ`, `star (w_II(x, λ)) = w_II(x, λ)`. -/
theorem star_hillWII_ofReal (hQ : Continuous Q) (lam x : ℝ) :
    star (hillWII Q lam x) = hillWII Q lam x := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using (hillWII_star hQ lam x).symm

/-- For real `λ`, `w_I(x, λ)` is real. -/
@[simp]
theorem hillWI_ofReal_im (hQ : Continuous Q) (lam x : ℝ) : (hillWI Q lam x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, star_hillWI_ofReal hQ]

/-- For real `λ`, `w_II(x, λ)` is real. -/
@[simp]
theorem hillWII_ofReal_im (hQ : Continuous Q) (lam x : ℝ) : (hillWII Q lam x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, star_hillWII_ofReal hQ]

/-- For real `λ`, `w_I'(x, λ)` is real. -/
@[simp]
theorem deriv_hillWI_ofReal_im (hQ : Continuous Q) (lam x : ℝ) :
    (deriv (hillWI Q lam) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ← deriv.star]
  simp only [star_hillWI_ofReal hQ]

/-- For real `λ`, `w_II'(x, λ)` is real. -/
@[simp]
theorem deriv_hillWII_ofReal_im (hQ : Continuous Q) (lam x : ℝ) :
    (deriv (hillWII Q lam) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ← deriv.star]
  simp only [star_hillWII_ofReal hQ]

end BasicSolutions

section Holomorphic

variable {Q : ℝ → ℝ}

private noncomputable def hillA : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearMap.prod 0 (-ContinuousLinearMap.fst ℂ ℂ ℂ)

private noncomputable def hillB₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.snd ℂ ℂ ℂ) 0

private noncomputable def hillB (Q : ℝ → ℝ) (r : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  hillB₀ + (Q r : ℂ) • hillA

private lemma hillA_apply (p : ℂ × ℂ) : hillA p = (0, -p.1) := rfl

private lemma hillB_apply (Q : ℝ → ℝ) (r : ℝ) (p : ℂ × ℂ) :
    hillB Q r p = (p.2, -(Q r : ℂ) * p.1) := by
  simp [hillB, hillB₀, hillA]

private lemma continuous_hillB (hQ : Continuous Q) : Continuous (hillB Q) :=
  continuous_const.add ((Complex.continuous_ofReal.comp hQ).smul continuous_const)

/-- The affine linear-system representation `(w, w')' = (λ A + B(r))(w, w')` of Hill's equation,
expressing `(w x, w' x)` via `TauCeti.propagator`. -/
private lemma eq_propagator_of_isHillSolution (hQ : Continuous Q) (lam : ℂ) {w : ℝ → ℂ}
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    (w x, deriv w x) =
      propagator (fun r : ℝ ↦ lam • hillA + hillB Q r) x 0 (w 0, deriv w 0) := by
  set P : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun r ↦ lam • hillA + hillB Q r
  have hPc : Continuous P := continuous_const.add (continuous_hillB hQ)
  have hP : IntegrableOn P (Icc (min 0 x) (max 0 x)) := hPc.continuousOn.integrableOn_Icc
  have hY : ContinuousOn (fun t ↦ (w t, deriv w t)) (Icc (min 0 x) (max 0 x)) :=
    (hw.continuous.prodMk hw.continuous_deriv).continuousOn
  refine eq_propagator_apply hP ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ hY fun r _ ↦ ?_
  have hd : ∀ t ∈ uIcc 0 r,
      HasDerivAt (fun s ↦ (w s, deriv w s)) (P t (w t, deriv w t)) t := by
    intro t _
    refine ((hw.hasDerivAt t).prodMk (hw.hasDerivAt_deriv t)).congr_deriv ?_
    ext <;> simp [P, hillA_apply, hillB_apply, add_mul]; ring
  have hI : IntervalIntegrable (fun t ↦ P t (w t, deriv w t)) volume 0 r :=
    (hPc.clm_apply (hw.continuous.prodMk hw.continuous_deriv)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI]
  abel

private lemma differentiable_propagator_hill (hQ : Continuous Q) (x : ℝ) :
    Differentiable ℂ
      fun lam : ℂ ↦ propagator (fun r : ℝ ↦ lam • hillA + hillB Q r) x 0 :=
  differentiable_propagator_smul_add hillA (continuous_hillB hQ).continuousOn.integrableOn_Icc
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

private lemma differentiable_pair_of_isHillSolution (hQ : Continuous Q) {w : ℂ → ℝ → ℂ}
    (hw : ∀ lam, IsHillSolution Q lam (w lam)) {c₀ c₁ : ℂ}
    (h0 : ∀ lam, w lam 0 = c₀) (h1 : ∀ lam, deriv (w lam) 0 = c₁) (x : ℝ) :
    Differentiable ℂ fun lam ↦ (w lam x, deriv (w lam) x) := by
  have heq : (fun lam ↦ (w lam x, deriv (w lam) x)) =
      fun lam ↦ propagator (fun r : ℝ ↦ lam • hillA + hillB Q r) x 0 (c₀, c₁) := by
    funext lam
    simpa only [h0 lam, h1 lam] using eq_propagator_of_isHillSolution hQ lam (hw lam) x
  rw [heq]
  exact (differentiable_propagator_hill hQ x).clm_apply (differentiable_const (c₀, c₁))

/-- For fixed `x`, `λ ↦ w_I(x, λ)` is entire. -/
theorem differentiable_hillWI (hQ : Continuous Q) (x : ℝ) :
    Differentiable ℂ fun lam ↦ hillWI Q lam x :=
  (differentiable_pair_of_isHillSolution hQ (isHillSolution_hillWI hQ)
    (hillWI_zero hQ) (deriv_hillWI_zero hQ) x).fst

/-- For fixed `x`, `λ ↦ w_I'(x, λ)` is entire. -/
theorem differentiable_deriv_hillWI (hQ : Continuous Q) (x : ℝ) :
    Differentiable ℂ fun lam ↦ deriv (hillWI Q lam) x :=
  (differentiable_pair_of_isHillSolution hQ (isHillSolution_hillWI hQ)
    (hillWI_zero hQ) (deriv_hillWI_zero hQ) x).snd

/-- For fixed `x`, `λ ↦ w_II(x, λ)` is entire. -/
theorem differentiable_hillWII (hQ : Continuous Q) (x : ℝ) :
    Differentiable ℂ fun lam ↦ hillWII Q lam x :=
  (differentiable_pair_of_isHillSolution hQ (isHillSolution_hillWII hQ)
    (hillWII_zero hQ) (deriv_hillWII_zero hQ) x).fst

/-- For fixed `x`, `λ ↦ w_II'(x, λ)` is entire. -/
theorem differentiable_deriv_hillWII (hQ : Continuous Q) (x : ℝ) :
    Differentiable ℂ fun lam ↦ deriv (hillWII Q lam) x :=
  (differentiable_pair_of_isHillSolution hQ (isHillSolution_hillWII hQ)
    (hillWII_zero hQ) (deriv_hillWII_zero hQ) x).snd

end Holomorphic

section GrowthBound

variable {Q : ℝ → ℝ}

private lemma hasDerivAt_const_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
  simpa using Complex.ofRealCLM.hasDerivAt.const_mul μ

private lemma hasDerivAt_const_mul_sub_ofReal (μ : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ μ * ((x : ℂ) - s)) (-μ) t :=
  (((hasDerivAt_id t).ofReal_comp.const_sub (x : ℂ)).const_mul μ).congr_deriv (by simp)

private lemma continuous_potential_mul_of_isHillSolution {lam : ℂ} {w : ℝ → ℂ}
    (hw : IsHillSolution Q lam w) : Continuous (fun t ↦ (Q t : ℂ) * w t) := by
  have heq : (fun t ↦ (Q t : ℂ) * w t) = fun t ↦ -(iteratedDeriv 2 w t + lam * w t) := by
    funext t
    rw [hw.iteratedDeriv_two t]
    ring
  rw [heq]
  exact ((hw.contDiff.continuous_iteratedDeriv (m := 2) (by norm_num)).add
    (continuous_const.mul hw.continuous)).neg

/-- **Variation of constants for Hill's equation.** For any `μ ≠ 0` with `μ² = λ`, a solution
`w` satisfies `w(x) = w(0) cos(μx) + w'(0) sin(μx)/μ - ∫₀ˣ Q(t) w(t) sin(μ(x - t))/μ dt`. -/
theorem IsHillSolution.eq_cos_add_sin_div_sub_integral {lam μ : ℂ}
    (hμ : μ ≠ 0) (hsq : μ ^ 2 = lam) {w : ℝ → ℂ} (hw : IsHillSolution Q lam w)
    (x : ℝ) :
    w x = w 0 * Complex.cos (μ * x) + deriv w 0 * (Complex.sin (μ * x) / μ) -
      ∫ t in (0 : ℝ)..x, Q t * w t * (Complex.sin (μ * (x - t)) / μ) := by
  set F : ℝ → ℂ := fun t ↦
    deriv w t * (Complex.sin (μ * (x - t)) / μ) + w t * Complex.cos (μ * (x - t))
  have hF : ∀ t ∈ uIcc 0 x,
      HasDerivAt F (-((Q t : ℂ) * w t * (Complex.sin (μ * (x - t)) / μ))) t := by
    intro t _
    have harg := hasDerivAt_const_mul_sub_ofReal μ x t
    have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin (μ * (x - s)) / μ)
        (-Complex.cos (μ * (x - t))) t := by
      have hc := (Complex.hasDerivAt_sin (μ * (x - t))).comp t harg
      exact (hc.div_const μ).congr_deriv
        (by rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hμ])
    have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos (μ * (x - s)))
        (μ * Complex.sin (μ * (x - t))) t := by
      have hc := (Complex.hasDerivAt_cos (μ * (x - t))).comp t harg
      exact hc.congr_deriv (by ring)
    refine (((hw.hasDerivAt_deriv t).mul hsin).add ((hw.hasDerivAt t).mul hcos)).congr_deriv ?_
    rw [← hsq]
    field_simp
    ring
  have hI : IntervalIntegrable
      (fun t ↦ -((Q t : ℂ) * w t * (Complex.sin (μ * (x - t)) / μ))) volume 0 x :=
    ((continuous_potential_mul_of_isHillSolution hw).mul
      ((Complex.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub Complex.continuous_ofReal))).div_const μ)).neg.intervalIntegrable 0 x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI
  simp only [F, intervalIntegral.integral_neg, sub_self, mul_zero, Complex.sin_zero, zero_div,
    Complex.cos_zero, mul_one, zero_add, Complex.ofReal_zero, sub_zero] at hFTC
  linear_combination -hFTC

/-- **Variation of constants for the derivative.** For any `μ` with `μ² = λ`
(including `μ = 0`), a solution `w` satisfies
`w'(x) = -w(0) μ sin(μx) + w'(0) cos(μx) - ∫₀ˣ Q(t) w(t) cos(μ(x - t)) dt`. -/
theorem IsHillSolution.deriv_eq_neg_sin_add_cos_sub_integral {lam μ : ℂ}
    (hsq : μ ^ 2 = lam) {w : ℝ → ℂ} (hw : IsHillSolution Q lam w) (x : ℝ) :
    deriv w x = -w 0 * μ * Complex.sin (μ * x) + deriv w 0 * Complex.cos (μ * x) -
      ∫ t in (0 : ℝ)..x, Q t * w t * Complex.cos (μ * (x - t)) := by
  set G : ℝ → ℂ := fun t ↦
    deriv w t * Complex.cos (μ * (x - t)) - w t * μ * Complex.sin (μ * (x - t))
  have hG : ∀ t ∈ uIcc 0 x,
      HasDerivAt G (-((Q t : ℂ) * w t * Complex.cos (μ * (x - t)))) t := by
    intro t _
    have harg := hasDerivAt_const_mul_sub_ofReal μ x t
    have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos (μ * (x - s)))
        (μ * Complex.sin (μ * (x - t))) t := by
      have hc := (Complex.hasDerivAt_cos (μ * (x - t))).comp t harg
      exact hc.congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin (μ * (x - s)))
        (-μ * Complex.cos (μ * (x - t))) t := by
      have hs := (Complex.hasDerivAt_sin (μ * (x - t))).comp t harg
      exact hs.congr_deriv (by ring)
    refine (((hw.hasDerivAt_deriv t).mul hcos).sub
      (((hw.hasDerivAt t).mul_const μ).mul hsin)).congr_deriv ?_
    rw [← hsq]
    ring
  have hI : IntervalIntegrable
      (fun t ↦ -((Q t : ℂ) * w t * Complex.cos (μ * (x - t)))) volume 0 x :=
    ((continuous_potential_mul_of_isHillSolution hw).mul
      (Complex.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub Complex.continuous_ofReal)))).neg.intervalIntegrable 0 x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hI
  simp only [G, intervalIntegral.integral_neg, sub_self, mul_zero, Complex.cos_zero, mul_one,
    Complex.sin_zero, sub_zero, Complex.ofReal_zero] at hFTC
  linear_combination -hFTC

private lemma abs_im_mul_ofReal (μ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    |(μ * (t : ℂ)).im| = t * |μ.im| := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    abs_mul, abs_of_nonneg ht, mul_comm |μ.im| t]

private lemma norm_sin_mul_ofReal_le (μ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.sin (μ * t)‖ ≤ Real.exp (t * |μ.im|) := by
  simpa only [abs_im_mul_ofReal μ ht] using Complex.norm_sin_le_exp_abs_im (μ * t)

private lemma norm_cos_mul_ofReal_le (μ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.cos (μ * t)‖ ≤ Real.exp (t * |μ.im|) := by
  have hc : ‖Complex.cos (μ * t)‖ ≤ Real.exp |(μ * t).im| := by
    simpa [Complex.sin_pi_div_two_sub] using
      Complex.norm_sin_le_exp_abs_im ((π : ℂ) / 2 - μ * t)
  rwa [abs_im_mul_ofReal μ ht] at hc

private lemma one_le_norm_cpow_half {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    1 ≤ ‖lam ^ (1 / 2 : ℂ)‖ := by
  have hsqn : ‖lam ^ (1 / 2 : ℂ)‖ ^ 2 = ‖lam‖ := by
    rw [← norm_pow, one_div, Complex.cpow_ofNat_inv_pow]
  nlinarith [norm_nonneg (lam ^ (1 / 2 : ℂ))]

private lemma norm_integral_sin_div_le {Q : ℝ → ℝ} {w : ℝ → ℂ} (hw : Continuous w)
    {M s : ℝ} (hM : 0 ≤ M) (hs0 : 0 ≤ s) (hQM : ∀ t ∈ Icc 0 s, |Q t| ≤ M) {μ : ℂ}
    (hμ : 1 ≤ ‖μ‖) :
    ‖∫ t in (0 : ℝ)..s, Q t * w t * (Complex.sin (μ * (s - t)) / μ)‖ ≤
      M * Real.exp (s * |μ.im|) * ∫ t in (0 : ℝ)..s, ‖w t‖ * Real.exp (-t * |μ.im|) := by
  set u : ℝ → ℝ := fun t ↦ ‖w t‖ * Real.exp (-t * |μ.im|)
  have hu_cont : Continuous u :=
    hw.norm.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
  have hsub : ∀ t ∈ Icc 0 s,
      ‖(Q t : ℂ) * w t * (Complex.sin (μ * (s - t)) / μ)‖ ≤
        M * Real.exp (s * |μ.im|) * u t := by
    intro t ht
    have hst : 0 ≤ s - t := sub_nonneg.mpr ht.2
    have hsin_t : ‖Complex.sin (μ * (s - t)) / μ‖ ≤ Real.exp ((s - t) * |μ.im|) := by
      rw [norm_div, ← Complex.ofReal_sub]
      exact div_le_of_le_mul₀ (norm_nonneg μ) (Real.exp_pos _).le
        ((norm_sin_mul_ofReal_le μ hst).trans (le_mul_of_one_le_right (Real.exp_pos _).le hμ))
    have hQt : ‖(Q t : ℂ)‖ ≤ M := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hQM t ht
    calc ‖(Q t : ℂ) * w t * (Complex.sin (μ * (s - t)) / μ)‖
        = ‖(Q t : ℂ)‖ * ‖w t‖ * ‖Complex.sin (μ * (s - t)) / μ‖ := by
          simp only [norm_mul]
      _ ≤ M * ‖w t‖ * Real.exp ((s - t) * |μ.im|) := by gcongr
      _ = M * Real.exp (s * |μ.im|) * u t := by
          have hexp : Real.exp ((s - t) * |μ.im|) =
              Real.exp (s * |μ.im|) * Real.exp (-t * |μ.im|) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          simp only [u]
          ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le hs0
    (ae_of_all volume fun t ht ↦ hsub t ⟨ht.1.le, ht.2⟩)
    ((hu_cont.const_mul (M * Real.exp (s * |μ.im|))).intervalIntegrable (μ := volume) 0 s)
  simpa only [intervalIntegral.integral_const_mul] using hi

/-- Pointwise Grönwall step for `u t = ‖w t‖ * exp(-t * |Im √λ|)` from variation of constants. -/
private lemma exp_neg_mul_norm_le_integral {Q : ℝ → ℝ} {M s : ℝ} (hM : 0 ≤ M) (hs0 : 0 ≤ s)
    (hQM : ∀ t ∈ Icc 0 s, |Q t| ≤ M) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {w : ℝ → ℂ}
    (hw : IsHillSolution Q lam w) :
    ‖w s‖ * Real.exp (-s * |(lam ^ (1 / 2 : ℂ)).im|) ≤
      (‖w 0‖ + ‖deriv w 0‖ / ‖lam ^ (1 / 2 : ℂ)‖) +
        M * ∫ t in (0 : ℝ)..s, ‖w t‖ * Real.exp (-t * |(lam ^ (1 / 2 : ℂ)).im|) := by
  set μ : ℂ := lam ^ (1 / 2 : ℂ)
  have hμ_ge : 1 ≤ ‖μ‖ := one_le_norm_cpow_half hlam
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hμ_ge)
  have hvoc := hw.eq_cos_add_sin_div_sub_integral hμ0
    (by dsimp only [μ]; rw [one_div, Complex.cpow_ofNat_inv_pow]) s
  have h1 : ‖w 0 * Complex.cos (μ * s)‖ ≤ ‖w 0‖ * Real.exp (s * |μ.im|) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_cos_mul_ofReal_le μ hs0) (norm_nonneg _)
  have h2 : ‖deriv w 0 * (Complex.sin (μ * s) / μ)‖ ≤
      (‖deriv w 0‖ / ‖μ‖) * Real.exp (s * |μ.im|) := by
    rw [norm_mul, norm_div, mul_div_left_comm, mul_comm (‖deriv w 0‖ / ‖μ‖)]
    exact mul_le_mul_of_nonneg_right (norm_sin_mul_ofReal_le μ hs0)
      (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint_bound := norm_integral_sin_div_le hw.continuous hM hs0 hQM hμ_ge
  have hvoc_norm : ‖w s‖ ≤
      ‖w 0 * Complex.cos (μ * s)‖ + ‖deriv w 0 * (Complex.sin (μ * s) / μ)‖ +
        ‖∫ t in (0 : ℝ)..s, Q t * w t * (Complex.sin (μ * (s - t)) / μ)‖ := by
    rw [hvoc]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  set α : ℝ := ‖w 0‖ + ‖deriv w 0‖ / ‖μ‖
  set I : ℝ := ∫ t in (0 : ℝ)..s, ‖w t‖ * Real.exp (-t * |μ.im|)
  have hnorm_ws : ‖w s‖ ≤ (α + M * I) * Real.exp (s * |μ.im|) := by
    calc ‖w s‖
        ≤ ‖w 0‖ * Real.exp (s * |μ.im|) + (‖deriv w 0‖ / ‖μ‖) * Real.exp (s * |μ.im|) +
            M * Real.exp (s * |μ.im|) * I := by linarith
      _ = (α + M * I) * Real.exp (s * |μ.im|) := by simp only [α]; ring
  calc ‖w s‖ * Real.exp (-s * |μ.im|)
      ≤ (α + M * I) * Real.exp (s * |μ.im|) * Real.exp (-s * |μ.im|) :=
        mul_le_mul_of_nonneg_right hnorm_ws (Real.exp_pos _).le
    _ = α + M * I := by
        rw [mul_assoc, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, mul_one]

private lemma norm_le_of_isHillSolution_nonneg {Q : ℝ → ℝ} {X M : ℝ}
    (hM : 0 ≤ M) (hQM : ∀ t ∈ Icc 0 X, |Q t| ≤ M) {lam : ℂ} (hlam : 1 ≤ ‖lam‖)
    {w : ℝ → ℂ} (hw : IsHillSolution Q lam w) {x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    ‖w x‖ ≤ Real.exp (M * X) * (‖w 0‖ + ‖deriv w 0‖ / ‖lam ^ (1 / 2 : ℂ)‖) *
      Real.exp (x * |(lam ^ (1 / 2 : ℂ)).im|) := by
  set μ : ℂ := lam ^ (1 / 2 : ℂ)
  -- Exponentially weighted norm `u(t) = ‖w(t)‖ exp(-t |Im √λ|)`.
  set u : ℝ → ℝ := fun t ↦ ‖w t‖ * Real.exp (-t * |μ.im|)
  have hu_cont : Continuous u :=
    hw.continuous.norm.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
  set α : ℝ := ‖w 0‖ + ‖deriv w 0‖ / ‖μ‖
  -- Variation of constants gives the integral inequality `u(s) ≤ α + M ∫₀ˢ u(t) dt`.
  have hstep : ∀ s ∈ Icc 0 X, u s ≤ α + M * ∫ t in (0 : ℝ)..s, u t := fun s hs ↦
    exp_neg_mul_norm_le_integral hM hs.1 (fun t ht ↦ hQM t ⟨ht.1, ht.2.trans hs.2⟩) hlam hw
  -- Grönwall's inequality yields `u(x) ≤ α exp(Mx) ≤ exp(MX) α`, and undoing the weight closes.
  have hgron := le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn.integrableOn_Icc hM
    (ae_restrict_of_forall_mem measurableSet_Icc hstep) ⟨hx0, hxX⟩ (hstep x ⟨hx0, hxX⟩)
  have hle : u x ≤ Real.exp (M * X) * α := calc
    u x ≤ α * Real.exp (M * (x - 0)) := hgron
    _ ≤ α * Real.exp (M * X) := by gcongr; simp [hxX]
    _ = Real.exp (M * X) * α := mul_comm _ _
  have hx_mul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (x * |μ.im|)).le
  simpa only [u, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    using hx_mul

/-- **Uniform exponential growth bound for Hill solutions.** For continuous `Q` and any `X : ℝ`,
there is `C ≥ 0` such that for all `lam` with `1 ≤ ‖lam‖`, all Hill solutions `w`, and all
`x` with `|x| ≤ X`,
`‖w x‖ ≤ C * (‖w 0‖ + ‖deriv w 0‖ / ‖√λ‖) * exp(|x| * |Im √λ|)`. -/
theorem norm_le_of_isHillSolution (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {lam : ℂ} {w : ℝ → ℂ}, 1 ≤ ‖lam‖ → IsHillSolution Q lam w →
        ∀ x : ℝ, |x| ≤ X →
          ‖w x‖ ≤ C * (‖w 0‖ + ‖deriv w 0‖ / ‖lam ^ (1 / 2 : ℂ)‖) *
            Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := -max X 0) (b := max X 0)).exists_bound_of_continuousOn hQ.continuousOn
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hQM : ∀ t ∈ Icc (-max X 0) (max X 0), |Q t| ≤ M := fun t ht ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hM₀ t ht) (le_max_left M₀ 0)
  refine ⟨Real.exp (M * max X 0), (Real.exp_pos _).le, fun {lam} {w} hlam hw x hx ↦ ?_⟩
  have hX : |x| ≤ max X 0 := hx.trans (le_max_left _ _)
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hX ⊢
    exact norm_le_of_isHillSolution_nonneg hM
      (fun t ht ↦ hQM t ⟨(neg_nonpos.mpr (le_max_right _ _)).trans ht.1, ht.2⟩)
      hlam hw hx0 hX
  · have hQMneg : ∀ t ∈ Icc 0 (max X 0), |Q (-t)| ≤ M := fun t ht ↦
      hQM (-t) ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans (le_max_right _ _)⟩
    have hwneg : IsHillSolution (fun t ↦ Q (-t)) lam (fun t ↦ w (-t)) := hw.comp_neg
    have hbound := norm_le_of_isHillSolution_nonneg hM hQMneg hlam hwneg (neg_nonneg.mpr hx0)
      (by simpa only [abs_of_nonpos hx0] using hX)
    have hd0 : deriv (fun t ↦ w (-t)) 0 = -deriv w 0 := by
      rw [deriv_comp_neg, neg_zero]
    simpa only [neg_zero, hd0, norm_neg, neg_neg, abs_of_nonpos hx0] using hbound

/-- Uniform growth bound `|w_I(x, λ)| ≤ C exp(|x| |Im √λ|)` for `|x| ≤ X` and
`|λ| ≥ 1`. -/
theorem norm_hillWI_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, |x| ≤ X →
      ‖hillWI Q lam x‖ ≤ C * Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) := by
  obtain ⟨C, hC0, hC⟩ := norm_le_of_isHillSolution hQ X
  refine ⟨C, hC0, fun lam hlam x hx ↦ ?_⟩
  simpa only [hillWI_zero hQ, deriv_hillWI_zero hQ, norm_one, norm_zero, zero_div, add_zero,
    mul_one] using hC hlam (isHillSolution_hillWI hQ lam) x hx

/-- Uniform growth bound `|w_II(x, λ)| ≤ C exp(|x| |Im √λ|) / |√λ|` for `|x| ≤ X` and
`|λ| ≥ 1`. -/
theorem norm_hillWII_le_div (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, |x| ≤ X →
      ‖hillWII Q lam x‖ ≤
        C * Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) / ‖lam ^ (1 / 2 : ℂ)‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_le_of_isHillSolution hQ X
  refine ⟨C, hC0, fun lam hlam x hx ↦ ?_⟩
  have h := hC hlam (isHillSolution_hillWII hQ lam) x hx
  simp only [hillWII_zero hQ, deriv_hillWII_zero hQ, norm_zero, norm_one, zero_add] at h
  calc ‖hillWII Q lam x‖
      ≤ C * (1 / ‖lam ^ (1 / 2 : ℂ)‖) * Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) := h
    _ = C * Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) / ‖lam ^ (1 / 2 : ℂ)‖ := by ring

/-- Uniform growth bound `|w_II(x, λ)| ≤ C exp(|x| |Im √λ|)` for `|x| ≤ X` and
`|λ| ≥ 1`. -/
theorem norm_hillWII_le (hQ : Continuous Q) (X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ x : ℝ, |x| ≤ X →
      ‖hillWII Q lam x‖ ≤ C * Real.exp (|x| * |(lam ^ (1 / 2 : ℂ)).im|) := by
  obtain ⟨C, hC0, hC⟩ := norm_le_of_isHillSolution hQ X
  refine ⟨C, hC0, fun lam hlam x hx ↦ ?_⟩
  have h := hC hlam (isHillSolution_hillWII hQ lam) x hx
  simp only [hillWII_zero hQ, deriv_hillWII_zero hQ, norm_zero, norm_one, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC0
      (div_le_one_of_le₀ (one_le_norm_cpow_half hlam) (norm_nonneg _)))
    (Real.exp_pos _).le)

end GrowthBound

section ZeroPotential

/-- For `Q = 0`, `w_I(x, λ) = cos(√λ x)` for every `λ : ℂ`. -/
theorem hillWI_zero_potential (lam : ℂ) (x : ℝ) :
    hillWI 0 lam x = Complex.cos (lam ^ (1 / 2 : ℂ) * x) := by
  set μ : ℂ := lam ^ (1 / 2 : ℂ)
  set w : ℝ → ℂ := fun t ↦ Complex.cos (μ * t)
  have hd1 (t : ℝ) : HasDerivAt w (-μ * Complex.sin (μ * t)) t := by
    have hc := (Complex.hasDerivAt_cos (μ * t)).comp t (hasDerivAt_const_mul_ofReal μ t)
    exact hc.congr_deriv (by ring)
  have hd2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -μ * Complex.sin (μ * s)) (-lam * w t) t := by
    have hs := ((Complex.hasDerivAt_sin (μ * t)).comp t
      (hasDerivAt_const_mul_ofReal μ t)).const_mul (-μ)
    refine hs.congr_deriv ?_
    calc -μ * (Complex.cos (μ * t) * μ)
        = -(μ ^ 2) * Complex.cos (μ * t) := by ring
      _ = -lam * w t := by simp [μ, one_div, w]
  have hw : IsHillSolution 0 lam w := isHillSolution_of_hasDerivAt continuous_zero hd1 fun t ↦ by
    simpa [Pi.zero_apply] using hd2 t
  have h1 : deriv w 0 = 0 := by simpa using (hd1 0).deriv
  exact (congrFun (eq_hillWI continuous_zero hw (by simp [w]) h1) x).symm

/-- For `Q = 0` and `λ = 0`, `w_II(x, 0) = x`. -/
theorem hillWII_zero_potential_zero (x : ℝ) : hillWII 0 0 x = x := by
  have hw : IsHillSolution 0 0 (fun t : ℝ ↦ (t : ℂ)) :=
    isHillSolution_of_hasDerivAt continuous_zero
      (fun t ↦ Complex.ofRealCLM.hasDerivAt (x := t))
      (fun t ↦ by simpa using hasDerivAt_const t (1 : ℂ))
  have h1 : deriv (fun t : ℝ ↦ (t : ℂ)) 0 = 1 := Complex.ofRealCLM.hasDerivAt.deriv
  exact (congrFun (eq_hillWII continuous_zero hw (by simp) h1) x).symm

/-- For `Q = 0` and `λ ≠ 0`, `w_II(x, λ) = sin(√λ x) / √λ`. -/
theorem hillWII_zero_potential {lam : ℂ} (hlam : lam ≠ 0) (x : ℝ) :
    hillWII 0 lam x = Complex.sin (lam ^ (1 / 2 : ℂ) * x) / lam ^ (1 / 2 : ℂ) := by
  set μ : ℂ := lam ^ (1 / 2 : ℂ)
  have hμsq : μ ^ 2 = lam := by
    dsimp only [μ]
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have hμ : μ ≠ 0 := by
    intro h
    apply hlam
    rw [← hμsq, h, zero_pow two_ne_zero]
  set w : ℝ → ℂ := fun t ↦ Complex.sin (μ * t) / μ
  have hd1 (t : ℝ) : HasDerivAt w (Complex.cos (μ * t)) t := by
    have hs := ((Complex.hasDerivAt_sin (μ * t)).comp t
      (hasDerivAt_const_mul_ofReal μ t)).div_const μ
    exact hs.congr_deriv (by rw [mul_div_cancel_right₀ _ hμ])
  have hd2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.cos (μ * s)) (-lam * w t) t := by
    have hc := (Complex.hasDerivAt_cos (μ * t)).comp t (hasDerivAt_const_mul_ofReal μ t)
    refine hc.congr_deriv ?_
    calc -Complex.sin (μ * t) * μ
        = -(μ ^ 2) * (Complex.sin (μ * t) / μ) := by field_simp
      _ = -lam * w t := by simp only [hμsq, w]
  have hw : IsHillSolution 0 lam w := isHillSolution_of_hasDerivAt continuous_zero hd1 fun t ↦ by
    simpa [Pi.zero_apply] using hd2 t
  have h1 : deriv w 0 = 1 := by simpa using (hd1 0).deriv
  exact (congrFun (eq_hillWII continuous_zero hw (by simp [w]) h1) x).symm

/-- Sign check for `Q = 0`, `λ = -1`: `w_I(π, -1) = cosh π`. -/
theorem hillWI_zero_potential_neg_one_pi : hillWI 0 (-1) π = Real.cosh π := by
  have hsqrt : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    have hmul : (π * Complex.I) * (1 / 2 : ℂ) = (π / 2 : ℝ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hillWI_zero_potential, hsqrt, mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

end ZeroPotential

end TauCeti
