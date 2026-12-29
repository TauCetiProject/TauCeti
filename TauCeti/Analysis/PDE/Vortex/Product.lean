/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ZeroMultiplicity
public import TauCeti.Analysis.PDE.Vortex.Deformation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.PDE.Vortex.Zeros

/-!
# Tensor products of plane vortex fields

The tensor product adds the connection components of two fields and multiplies their complex
sections. The Leibniz rule for the covariant Cauchy–Riemann equation preserves the two
holomorphicity rows, and the zero multiplicities of the product section add.

If a third field satisfies the same holomorphicity rows and its section has the summed
multiplicities, its section differs from the product section by a nowhere-vanishing scalar factor.
For connection coefficients of class `C^k` with `1 ≤ k`, that factor is also of class `C^k`.

## Main definitions

* `TauCeti.Vortex.mulField x y`: the tensor product field, with connection `a_x + a_y` and section
  `α_x α_y`.

## Main results

* `TauCeti.Vortex.sectionValue_mulField`: the section of the product field is `α_x α_y`.
* `TauCeti.Vortex.contDiff_mulField`, `TauCeti.Vortex.differentiable_mulField`: the product field
  is as regular as its factors.
* `TauCeti.Vortex.equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero`: the product field
  satisfies the holomorphicity rows when both factors do.
* `TauCeti.Vortex.isZeroMultiplicity_sectionValue_mulField`: the zero multiplicities of the
  product field are the sums of those of the factors.
* `TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`: `α_x = h α_{y₁} α_{y₂}` with
  `h` of class `C^k` and nowhere zero, for `C^k` solutions of the holomorphicity rows with
  zero multiplicities `m₁ + m₂`, `m₁` and `m₂`.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex
open scoped ContDiff

namespace TauCeti.Vortex

/-- **The tensor product of two fields.** Its connection is the sum `a_x + a_y` of the
connections and its section is the product `α_x α_y` of the sections
(`TauCeti.Vortex.sectionValue_mulField`). -/
def mulField (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x z 0 + y z 0, x z 1 + y z 1, (sectionValue x z * sectionValue y z).re / 2,
    (sectionValue x z * sectionValue y z).im / 2]

section MulField

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

@[simp]
theorem mulField_apply_zero (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 0 = x z 0 + y z 0 := (rfl)

@[simp]
theorem mulField_apply_one (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 1 = x z 1 + y z 1 := (rfl)

@[simp]
theorem mulField_apply_two (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 2 = (sectionValue x z * sectionValue y z).re / 2 := (rfl)

@[simp]
theorem mulField_apply_three (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 3 = (sectionValue x z * sectionValue y z).im / 2 := (rfl)

/-- The section of the product field is the product of the sections. -/
@[simp]
theorem sectionValue_mulField (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (mulField x y) z = sectionValue x z * sectionValue y z := by
  rw [sectionValue_apply, mulField_apply_two, mulField_apply_three]
  apply Complex.ext <;> simp <;> ring

/-- The tensor product of fields is commutative. -/
theorem mulField_comm (x y : ℂ → EuclideanSpace ℝ (Fin 4)) : mulField x y = mulField y x := by
  funext z
  ext i
  fin_cases i <;> simp [add_comm, mul_comm]

/-- The section coordinates of the product field are differentiable where those of the factors
are. -/
theorem differentiableAt_mulField_apply_two {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z) :
    DifferentiableAt ℝ (fun w ↦ mulField x y w 2) z := by
  simpa only [mulField_apply_two, div_eq_mul_inv, Function.comp_apply, reCLM_apply,
    Pi.mul_apply] using
    (reCLM.differentiableAt.comp z ((differentiableAt_sectionValue hxp hxq).mul
      (differentiableAt_sectionValue hyp hyq))).mul_const (2⁻¹ : ℝ)

/-- The section coordinates of the product field are differentiable where those of the factors
are. -/
theorem differentiableAt_mulField_apply_three {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z) :
    DifferentiableAt ℝ (fun w ↦ mulField x y w 3) z := by
  simpa only [mulField_apply_three, div_eq_mul_inv, Function.comp_apply, imCLM_apply,
    Pi.mul_apply] using
    (imCLM.differentiableAt.comp z ((differentiableAt_sectionValue hxp hxq).mul
      (differentiableAt_sectionValue hyp hyq))).mul_const (2⁻¹ : ℝ)

/-- The product field is differentiable when both factors are. -/
theorem differentiable_mulField (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    Differentiable ℝ (mulField x y) := by
  have hc {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : Differentiable ℝ u) (i : Fin 4) :
      Differentiable ℝ fun w ↦ u w i :=
    (differentiable_piLp 2).1 hu i
  have h₀ : Differentiable ℝ fun w ↦ mulField x y w 0 := by
    simpa only [mulField_apply_zero] using (hc hx 0).fun_add (hc hy 0)
  have h₁ : Differentiable ℝ fun w ↦ mulField x y w 1 := by
    simpa only [mulField_apply_one] using (hc hx 1).fun_add (hc hy 1)
  have h₂ : Differentiable ℝ fun w ↦ mulField x y w 2 := fun w ↦
    differentiableAt_mulField_apply_two (hc hx 2 w) (hc hx 3 w) (hc hy 2 w) (hc hy 3 w)
  have h₃ : Differentiable ℝ fun w ↦ mulField x y w 3 := fun w ↦
    differentiableAt_mulField_apply_three (hc hx 2 w) (hc hx 3 w) (hc hy 2 w) (hc hy 3 w)
  -- `fin_cases` writes the index as `⟨i, _⟩`, which is the numeral `i` up to `rfl`.
  refine (differentiable_piLp 2).2 fun i ↦ ?_
  fin_cases i <;> assumption

/-- The product field is `C^n` when both factors are. -/
theorem contDiff_mulField {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (mulField x y) := by
  have hc {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ n u) (i : Fin 4) :
      ContDiff ℝ n fun w ↦ u w i :=
    (contDiff_piLp 2).1 hu i
  have hs : ContDiff ℝ n fun w ↦ sectionValue x w * sectionValue y w :=
    (contDiff_sectionValue (hc hx 2) (hc hx 3)).mul (contDiff_sectionValue (hc hy 2) (hc hy 3))
  have h₀ : ContDiff ℝ n fun w ↦ mulField x y w 0 := by
    simpa only [mulField_apply_zero] using (hc hx 0).add (hc hy 0)
  have h₁ : ContDiff ℝ n fun w ↦ mulField x y w 1 := by
    simpa only [mulField_apply_one] using (hc hx 1).add (hc hy 1)
  have h₂ : ContDiff ℝ n fun w ↦ mulField x y w 2 := by
    simpa only [mulField_apply_two, Function.comp_apply, reCLM_apply] using
      (reCLM.contDiff.comp hs).div_const (2 : ℝ)
  have h₃ : ContDiff ℝ n fun w ↦ mulField x y w 3 := by
    simpa only [mulField_apply_three, Function.comp_apply, imCLM_apply] using
      (imCLM.contDiff.comp hs).div_const (2 : ℝ)
  -- `fin_cases` writes the index as `⟨i, _⟩`, which is the numeral `i` up to `rfl`.
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i <;> assumption

/-- **The product of two holomorphic fields is holomorphic.** If `x` and `y` satisfy the
holomorphicity rows `∂bar_a α = 0` of the vortex equation at `z`, so does their tensor product
`mulField x y`, by the Leibniz rule for `∂bar`. -/
theorem equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy : equation y z 1 = 0 ∧ equation y z 2 = 0) :
    equation (mulField x y) z 1 = 0 ∧ equation (mulField x y) z 2 = 0 := by
  refine (conjWirtingerDeriv_apply_one_section_eq_mul_iff
    (differentiableAt_mulField_apply_two hxp hxq hyp hyq)
    (differentiableAt_mulField_apply_three hxp hxq hyp hyq)).1 ?_
  have hsec : sectionValue (mulField x y) = fun w ↦ sectionValue x w * sectionValue y w :=
    funext (sectionValue_mulField x y)
  rw [hsec, conjWirtingerDeriv_fun_mul (differentiableAt_sectionValue hxp hxq)
    (differentiableAt_sectionValue hyp hyq), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul,
    conjWirtingerDeriv_apply_one_section_eq_mul hxp hxq hx.1 hx.2,
    conjWirtingerDeriv_apply_one_section_eq_mul hyp hyq hy.1 hy.2, mulField_apply_zero,
    mulField_apply_one]
  push_cast
  ring

/-- **The zero divisor of the product field.** The zero multiplicities of the section of
`mulField x y` are the sums of those of `x` and `y`. -/
theorem isZeroMultiplicity_sectionValue_mulField {m₁ m₂ : ℂ → ℕ}
    (h₁ : IsZeroMultiplicity (sectionValue x) m₁) (h₂ : IsZeroMultiplicity (sectionValue y) m₂) :
    IsZeroMultiplicity (sectionValue (mulField x y)) (m₁ + m₂) := by
  rw [show sectionValue (mulField x y) = fun w ↦ sectionValue x w * sectionValue y w from
    funext (sectionValue_mulField x y)]
  exact h₁.mul h₂

end MulField

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **Factoring a section through the product field.** Suppose the plane fields `y₁`, `y₂` and a
third field `x` satisfy the two holomorphicity rows, with `C^k` connections (`1 ≤ k`) and
differentiable section components. If the zero multiplicities of their sections are `m₁`, `m₂`
and `m₁ + m₂`, respectively, then `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C^k`
function `h`. -/
theorem exists_contDiff_sectionValue_eq_mul_mul_of_add {k : ℕ∞} (hk : 1 ≤ k) {m₁ m₂ : ℂ → ℕ}
    (hxb₁ : ContDiff ℝ k (fun w ↦ x w 0)) (hxb₂ : ContDiff ℝ k (fun w ↦ x w 1))
    (hxp : Differentiable ℝ (fun w ↦ x w 2)) (hxq : Differentiable ℝ (fun w ↦ x w 3))
    (hxhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hy₁b₁ : ContDiff ℝ k (fun w ↦ y₁ w 0)) (hy₁b₂ : ContDiff ℝ k (fun w ↦ y₁ w 1))
    (hy₁p : Differentiable ℝ (fun w ↦ y₁ w 2)) (hy₁q : Differentiable ℝ (fun w ↦ y₁ w 3))
    (hy₁hol : ∀ w, equation y₁ w 1 = 0 ∧ equation y₁ w 2 = 0)
    (hy₂b₁ : ContDiff ℝ k (fun w ↦ y₂ w 0)) (hy₂b₂ : ContDiff ℝ k (fun w ↦ y₂ w 1))
    (hy₂p : Differentiable ℝ (fun w ↦ y₂ w 2)) (hy₂q : Differentiable ℝ (fun w ↦ y₂ w 3))
    (hy₂hol : ∀ w, equation y₂ w 1 = 0 ∧ equation y₂ w 2 = 0)
    (hm : IsZeroMultiplicity (sectionValue x) (m₁ + m₂))
    (hm₁ : IsZeroMultiplicity (sectionValue y₁) m₁)
    (hm₂ : IsZeroMultiplicity (sectionValue y₂) m₂) :
    ∃ h : ℂ → ℂ, ContDiff ℝ k h ∧ (∀ z, h z ≠ 0) ∧
      ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z) := by
  -- The connection components of the product field are the sums of those of the factors.
  have hb₁ : ContDiff ℝ k fun w ↦ mulField y₁ y₂ w 0 := by
    simpa only [mulField_apply_zero] using hy₁b₁.add hy₂b₁
  have hb₂ : ContDiff ℝ k fun w ↦ mulField y₁ y₂ w 1 := by
    simpa only [mulField_apply_one] using hy₁b₂.add hy₂b₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul hk hxb₁ hxb₂ hxp hxq hxhol hb₁ hb₂
    (fun w ↦ differentiableAt_mulField_apply_two (hy₁p w) (hy₁q w) (hy₂p w) (hy₂q w))
    (fun w ↦ differentiableAt_mulField_apply_three (hy₁p w) (hy₁q w) (hy₂p w) (hy₂q w))
    (fun w ↦ equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero (hy₁p w) (hy₁q w)
      (hy₂p w) (hy₂q w) (hy₁hol w) (hy₂hol w))
    (isZeroMultiplicity_iff.1 hm)
    (isZeroMultiplicity_iff.1 (isZeroMultiplicity_sectionValue_mulField hm₁ hm₂))
  exact ⟨h, hh, hh₀, fun z ↦ by rw [hα z, sectionValue_mulField]⟩

end TauCeti.Vortex
