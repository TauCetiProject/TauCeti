/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
public import TauCeti.Analysis.PDE.Wave.NullForm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Lebesgue.NullCoordinates

/-!
# The null form of the one-dimensional wave equation

On the line, the null form is `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ`, and every `C²` solution of the wave
equation `∂ₜ²u = ∂ₓ²u` is a superposition `A(x + t) + B(x - t)` of a left-moving and a
right-moving wave (d'Alembert's formula, `TauCeti.PDE.exists_eq_comp_add_add_comp_sub`). For
`φ = A(x + t) + B(x - t)` and `ψ = C(x + t) + D(x - t)`,

`Q₀(φ, ψ)(t, x) = -2 (A'(x + t) D'(x - t) + C'(x + t) B'(x - t))`,

so `Q₀` pairs only waves travelling in opposite directions: two waves travelling in the same
direction do not interact. In the null coordinates `x + t`, `x - t` each product separates, and
`2 ∫∫ |F(x + t) G(x - t)|² dx dt = ‖F‖₂² ‖G‖₂²`. This gives the **Klainerman–Machedon estimate in
one space dimension**, with constant one: for `C²` solutions `φ, ψ` of the wave equation,

`∫∫ |Q₀(φ, ψ)|² dx dt ≤ (‖∂ₜφ(0)‖₂² + ‖∂ₓφ(0)‖₂²) (‖∂ₜψ(0)‖₂² + ‖∂ₓψ(0)‖₂²)`,

the right side being the product of the squared `L² × \dot H¹` norms of the data, that is, of the
conserved energies of the two waves. No decay or integrability is assumed: the integrals are
lower integrals, and the bound is void when an energy is infinite.

## Main statements

* `TauCeti.nullFormQ₀_comp_add_add_comp_sub`: the null form of two superpositions of travelling
  waves.
* `TauCeti.nullFormQ₀_comp_add_eq_zero`: two left-moving waves do not interact.
* `TauCeti.lintegral_nullFormQ₀_comp_add_add_comp_sub_sq_le`: the space-time `L²` bound of the null
  form of two superpositions of travelling waves by the `L²` norms of their profiles' derivatives.
* `TauCeti.lintegral_nullFormQ₀_sq_le_real`: the Klainerman–Machedon estimate on the line, for
  `C²` solutions of the wave equation.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Exercise 6.23, p. 298.
* S. Klainerman and M. Machedon, *Space-time estimates for null forms and the local existence
  theorem*, Comm. Pure Appl. Math. 46 (1993) 1221-1268, Theorem 2.3, for the estimate in three
  space dimensions.
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal

namespace TauCeti

variable {A B C D : ℝ → ℝ}

/-- **The null form of travelling waves.** For `φ = A(x + t) + B(x - t)` and
`ψ = C(x + t) + D(x - t)` on the line, `Q₀(φ, ψ) = -2 (A'(x + t) D'(x - t) + C'(x + t) B'(x - t))`
at every point `(t, x)` where the four profiles are differentiable: only waves travelling in
opposite directions interact. -/
theorem nullFormQ₀_comp_add_add_comp_sub {t x : ℝ} (hA : DifferentiableAt ℝ A (x + t))
    (hB : DifferentiableAt ℝ B (x - t)) (hC : DifferentiableAt ℝ C (x + t))
    (hD : DifferentiableAt ℝ D (x - t)) :
    nullFormQ₀ (fun s y ↦ A (y + s) + B (y - s)) (fun s y ↦ C (y + s) + D (y - s)) t x =
      -2 * (deriv A (x + t) * deriv D (x - t) + deriv C (x + t) * deriv B (x - t)) := by
  rw [nullFormQ₀_real, timeDeriv_def, timeDeriv_def,
    ((hA.hasDerivAt.comp_const_add x t).fun_add (hB.hasDerivAt.comp_const_sub x t)).deriv,
    ((hA.hasDerivAt.comp_add_const x t).fun_add (hB.hasDerivAt.comp_sub_const x t)).deriv,
    ((hC.hasDerivAt.comp_const_add x t).fun_add (hD.hasDerivAt.comp_const_sub x t)).deriv,
    ((hC.hasDerivAt.comp_add_const x t).fun_add (hD.hasDerivAt.comp_sub_const x t)).deriv]
  ring

/-- **Waves travelling in the same direction do not interact.** On the line, the null form of two
left-moving waves `A(x + t)` and `C(x + t)` vanishes, whether or not `A` and `C` are
differentiable. -/
theorem nullFormQ₀_comp_add_eq_zero (A C : ℝ → ℝ) (t x : ℝ) :
    nullFormQ₀ (fun s y ↦ A (y + s)) (fun s y ↦ C (y + s)) t x = 0 := by
  rw [nullFormQ₀_real, timeDeriv_def, timeDeriv_def, deriv_comp_const_add, deriv_comp_const_add,
    deriv_comp_add_const, deriv_comp_add_const, sub_self]

/-- The pointwise bound `|2 (p q + r s)|² ≤ 8 |p|² |q|² + 8 |r|² |s|²`, in `ℝ≥0∞`. -/
private theorem enorm_neg_two_mul_add_sq_le (p q r s : ℝ) :
    ‖-2 * (p * q + r * s)‖ₑ ^ 2 ≤ 8 * (‖p‖ₑ ^ 2 * ‖q‖ₑ ^ 2) + 8 * (‖r‖ₑ ^ 2 * ‖s‖ₑ ^ 2) := by
  have h (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
  rw [h, h p, h q, h r, h s, ← ENNReal.ofReal_mul (sq_nonneg p),
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_ofNat 8,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p * q - r * s)])

/-- **The null-form estimate for travelling waves.** For differentiable `A, B, C, D` and
`φ = A(x + t) + B(x - t)`, `ψ = C(x + t) + D(x - t)` on the line,
`∫∫ |Q₀(φ, ψ)|² dx dt ≤ 4 (‖A'‖₂² + ‖B'‖₂²) (‖C'‖₂² + ‖D'‖₂²)`. -/
theorem lintegral_nullFormQ₀_comp_add_add_comp_sub_sq_le (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ₀ (fun s y ↦ A (y + s) + B (y - s))
        (fun s y ↦ C (y + s) + D (y - s)) t x‖ₑ ^ 2 ≤
      4 * ((∫⁻ z, ‖deriv A z‖ₑ ^ 2) + ∫⁻ z, ‖deriv B z‖ₑ ^ 2) *
        ((∫⁻ z, ‖deriv C z‖ₑ ^ 2) + ∫⁻ z, ‖deriv D z‖ₑ ^ 2) := by
  have mA := measurable_deriv A
  have mB := measurable_deriv B
  have mC := measurable_deriv C
  have mD := measurable_deriv D
  -- `∫∫ 8 |F(x + t)|² |G(x - t)|² dx dt = 4 ‖F‖₂² ‖G‖₂²` in null coordinates
  have hnull {F G : ℝ → ℝ} (mF : Measurable F) (mG : Measurable G) :
      ∫⁻ t, ∫⁻ x, 8 * (‖F (x + t)‖ₑ ^ 2 * ‖G (x - t)‖ₑ ^ 2) =
        4 * ((∫⁻ z, ‖F z‖ₑ ^ 2) * ∫⁻ z, ‖G z‖ₑ ^ 2) := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    rw [← two_mul_lintegral_lintegral_mul_comp_add_comp_sub (by fun_prop) (by fun_prop),
      ← mul_assoc]
    norm_num
  have hmeas {F G : ℝ → ℝ} (mF : Measurable F) (mG : Measurable G) :
      Measurable fun t ↦ ∫⁻ x, 8 * (‖F (x + t)‖ₑ ^ 2 * ‖G (x - t)‖ₑ ^ 2) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ 8 * (‖F (p.2 + p.1)‖ₑ ^ 2 * ‖G (p.2 - p.1)‖ₑ ^ 2)) (by fun_prop)
  calc ∫⁻ t, ∫⁻ x, ‖nullFormQ₀ (fun s y ↦ A (y + s) + B (y - s))
        (fun s y ↦ C (y + s) + D (y - s)) t x‖ₑ ^ 2
      ≤ ∫⁻ t, ∫⁻ x, (8 * (‖deriv A (x + t)‖ₑ ^ 2 * ‖deriv D (x - t)‖ₑ ^ 2) +
          8 * (‖deriv C (x + t)‖ₑ ^ 2 * ‖deriv B (x - t)‖ₑ ^ 2)) := by
        gcongr with t x
        rw [nullFormQ₀_comp_add_add_comp_sub (hA _) (hB _) (hC _) (hD _)]
        exact enorm_neg_two_mul_add_sq_le _ _ _ _
    _ = 4 * ((∫⁻ z, ‖deriv A z‖ₑ ^ 2) * ∫⁻ z, ‖deriv D z‖ₑ ^ 2) +
          4 * ((∫⁻ z, ‖deriv C z‖ₑ ^ 2) * ∫⁻ z, ‖deriv B z‖ₑ ^ 2) := by
        have hin (t : ℝ) : ∫⁻ x, (8 * (‖deriv A (x + t)‖ₑ ^ 2 * ‖deriv D (x - t)‖ₑ ^ 2) +
            8 * (‖deriv C (x + t)‖ₑ ^ 2 * ‖deriv B (x - t)‖ₑ ^ 2)) =
            (∫⁻ x, 8 * (‖deriv A (x + t)‖ₑ ^ 2 * ‖deriv D (x - t)‖ₑ ^ 2)) +
              ∫⁻ x, 8 * (‖deriv C (x + t)‖ₑ ^ 2 * ‖deriv B (x - t)‖ₑ ^ 2) :=
          lintegral_add_left (by fun_prop) _
        simp_rw [hin]
        rw [lintegral_add_left (hmeas mA mD), hnull mA mD, hnull mC mB]
    _ ≤ 4 * ((∫⁻ z, ‖deriv A z‖ₑ ^ 2) + ∫⁻ z, ‖deriv B z‖ₑ ^ 2) *
          ((∫⁻ z, ‖deriv C z‖ₑ ^ 2) + ∫⁻ z, ‖deriv D z‖ₑ ^ 2) := by
        set a := ∫⁻ z, ‖deriv A z‖ₑ ^ 2
        set b := ∫⁻ z, ‖deriv B z‖ₑ ^ 2
        set c := ∫⁻ z, ‖deriv C z‖ₑ ^ 2
        set d := ∫⁻ z, ‖deriv D z‖ₑ ^ 2
        calc 4 * (a * d) + 4 * (c * b) ≤ 4 * (a * d) + 4 * (c * b) + 4 * (a * c + b * d) :=
              le_self_add
          _ = 4 * (a + b) * (c + d) := by ring

/-- The energy `∫ |∂ₜu(0)|² + |∂ₓu(0)|²` of `u = A(x + t) + B(x - t)` is `2 ‖A'‖₂² + 2 ‖B'‖₂²`. -/
private theorem lintegral_timeDeriv_sq_add_deriv_sq_comp_add_add_comp_sub
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) :
    ∫⁻ x, (‖timeDeriv (fun s y ↦ A (y + s) + B (y - s)) 0 x‖ₑ ^ 2 +
        ‖deriv (fun y ↦ A (y + 0) + B (y - 0)) x‖ₑ ^ 2) =
      2 * (∫⁻ z, ‖deriv A z‖ₑ ^ 2) + 2 * ∫⁻ z, ‖deriv B z‖ₑ ^ 2 := by
  have h (x : ℝ) := PDE.hasDerivAt_comp_add_add_comp_sub (fun z ↦ (hA z).hasDerivAt)
    (fun z ↦ (hB z).hasDerivAt) 0 x
  simp_rw [timeDeriv_def, fun x ↦ (h x).1.deriv, fun x ↦ (h x).2.deriv]
  exact PDE.lintegral_enorm_sub_sq_add_enorm_add_sq (measurable_deriv A).aestronglyMeasurable
    (measurable_deriv B).aestronglyMeasurable 0

/-- **The Klainerman–Machedon estimate on the line.** For `C²` solutions `φ, ψ` of the wave
equation `∂ₜ²u = ∂ₓ²u` on the plane, the null form `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ` satisfies

`∫∫ |Q₀(φ, ψ)|² dx dt ≤ (‖∂ₜφ(0)‖₂² + ‖∂ₓφ(0)‖₂²) (‖∂ₜψ(0)‖₂² + ‖∂ₓψ(0)‖₂²)`,

the product of the squared `L² × \dot H¹` norms of the data of `φ` and `ψ`. -/
theorem lintegral_nullFormQ₀_sq_le_real {φ ψ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (uncurry φ))
    (hψ : ContDiff ℝ 2 (uncurry ψ)) (hφw : ∀ t x, waveOp φ t x = 0)
    (hψw : ∀ t x, waveOp ψ t x = 0) :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ₀ φ ψ t x‖ₑ ^ 2 ≤
      (∫⁻ x, (‖timeDeriv φ 0 x‖ₑ ^ 2 + ‖deriv (φ 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv ψ 0 x‖ₑ ^ 2 + ‖deriv (ψ 0) x‖ₑ ^ 2) := by
  have hwave {u : ℝ → ℝ → ℝ} (hu : ∀ t x, waveOp u t x = 0) (t x : ℝ) :
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x :=
    sub_eq_zero.1 ((waveOp_real u t x).symm.trans (hu t x))
  obtain ⟨A, B, hA, hB, rfl⟩ := PDE.exists_eq_comp_add_add_comp_sub hφ (hwave hφw)
  obtain ⟨C, D, hC, hD, rfl⟩ := PDE.exists_eq_comp_add_add_comp_sub hψ (hwave hψw)
  have hA' : Differentiable ℝ A := fun z ↦ (hA z).differentiableAt
  have hB' : Differentiable ℝ B := fun z ↦ (hB z).differentiableAt
  have hC' : Differentiable ℝ C := fun z ↦ (hC z).differentiableAt
  have hD' : Differentiable ℝ D := fun z ↦ (hD z).differentiableAt
  rw [lintegral_timeDeriv_sq_add_deriv_sq_comp_add_add_comp_sub hA' hB',
    lintegral_timeDeriv_sq_add_deriv_sq_comp_add_add_comp_sub hC' hD']
  calc _ ≤ _ := lintegral_nullFormQ₀_comp_add_add_comp_sub_sq_le hA' hB' hC' hD'
    _ = _ := by ring

end TauCeti
