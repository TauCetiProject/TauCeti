/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Hermite–Biehler functions

An entire function `H : ℂ → ℂ` is *Hermite–Biehler* when its reflection
`H#(z) = conj (H (conj z))` is strictly smaller than `H` in modulus on the open upper half-plane:
`|H#(z)| < |H(z)|` for `Im z > 0` (`TauCeti.IsHermiteBiehler`). Since `|H#(z)| = |H(conj z)|`,
the condition is stated as `‖H (conj z)‖ < ‖H z‖`.

These are the functions from which de Branges spaces and meromorphic inner functions are built.
The basic consequences recorded here are that a Hermite–Biehler function has no zeros in the
upper half-plane (`TauCeti.IsHermiteBiehler.ne_zero`) and that the quotient `H#/H` is bounded
by `1` there (`TauCeti.IsHermiteBiehler.norm_div_lt_one`), with zeros at the conjugates of the
zeros of `H` in the lower half-plane (`TauCeti.IsHermiteBiehler.conj_div_eq_zero_iff`). A constant
function is not Hermite–Biehler (`TauCeti.not_isHermiteBiehler_const`), `e^{-itz}` is
Hermite–Biehler exactly when `t > 0` (`TauCeti.isHermiteBiehler_cexp_iff`), and `z - conj λ` is
Hermite–Biehler exactly when `Im λ > 0` (`TauCeti.isHermiteBiehler_sub_conj_iff`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- An entire function `H` is **Hermite–Biehler** when its reflection `H#(z) = conj (H (conj z))`
satisfies `|H#(z)| < |H(z)|` for every `z` in the open upper half-plane. As
`|H#(z)| = |H(conj z)|`, the inequality is stated as `‖H (conj z)‖ < ‖H z‖`. -/
def IsHermiteBiehler (H : ℂ → ℂ) : Prop :=
  Differentiable ℂ H ∧ ∀ z : ℂ, 0 < z.im → ‖H (conj z)‖ < ‖H z‖

variable {H : ℂ → ℂ}

/-- The defining property of a Hermite–Biehler function: `H` is entire and
`‖H (conj z)‖ < ‖H z‖` for `Im z > 0`. -/
theorem isHermiteBiehler_iff :
    IsHermiteBiehler H ↔ Differentiable ℂ H ∧ ∀ z : ℂ, 0 < z.im → ‖H (conj z)‖ < ‖H z‖ :=
  Iff.rfl

namespace IsHermiteBiehler

/-- A Hermite–Biehler function is entire. -/
theorem differentiable (hH : IsHermiteBiehler H) : Differentiable ℂ H :=
  hH.1

/-- The defining inequality `|H#(z)| < |H(z)|` of a Hermite–Biehler function, for `Im z > 0`. -/
theorem norm_lt (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) : ‖H (conj z)‖ < ‖H z‖ :=
  hH.2 z hz

/-- A Hermite–Biehler function has no zeros in the open upper half-plane. -/
theorem ne_zero (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) : H z ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt (hH.norm_lt hz))

/-- A Hermite–Biehler function is not the zero function. -/
theorem ne_zero_fun (hH : IsHermiteBiehler H) : H ≠ 0 :=
  fun h ↦ hH.ne_zero (z := Complex.I) (by simp) (by simp [h])

/-- For a Hermite–Biehler function `H`, the quotient `H#/H` is bounded by `1` on the open upper
half-plane: `|H#(z) / H(z)| < 1` for `Im z > 0`. -/
theorem norm_div_lt_one (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    ‖conj (H (conj z)) / H z‖ < 1 := by
  rw [norm_div, RCLike.norm_conj, div_lt_one (norm_pos_iff.2 (hH.ne_zero hz))]
  exact hH.norm_lt hz

/-- The zeros of `H#/H` in the open upper half-plane are the conjugates of the zeros of `H` in the
open lower half-plane. -/
theorem conj_div_eq_zero_iff (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    conj (H (conj z)) / H z = 0 ↔ H (conj z) = 0 := by
  simp [hH.ne_zero hz]

end IsHermiteBiehler

/-- A constant function is not Hermite–Biehler, since `|H#(z)| = |H(z)|` for a constant `H`. -/
theorem not_isHermiteBiehler_const (c : ℂ) : ¬ IsHermiteBiehler fun _ ↦ c := fun h ↦
  (h.norm_lt (z := Complex.I) (by simp)).false

/-- `e^{-itz}` is Hermite–Biehler exactly when `t > 0`: at `z = x + iy`,
`|e^{-itz}| = e^{ty}` and `|e^{-it conj z}| = e^{-ty}`. -/
theorem isHermiteBiehler_cexp_iff (t : ℝ) :
    (IsHermiteBiehler fun z ↦ Complex.exp (-Complex.I * t * z)) ↔ 0 < t := by
  constructor
  · intro h
    have := h.norm_lt (z := Complex.I) (by simp)
    simp only [norm_cexp_neg_I_mul, Complex.conj_I, Complex.neg_im, Complex.I_im] at this
    nlinarith [Real.exp_lt_exp.1 this]
  · intro ht
    refine isHermiteBiehler_iff.2 ⟨by fun_prop, fun z hz ↦ ?_⟩
    simp only [norm_cexp_neg_I_mul, Complex.conj_im]
    exact Real.exp_lt_exp.2 (by nlinarith)

/-- The function `z - conj λ` is Hermite–Biehler exactly when `λ` lies in the upper half-plane.
Its quotient `H# / H` is the Blaschke factor `(z - λ) / (z - conj λ)`. -/
theorem isHermiteBiehler_sub_conj_iff {l : ℂ} :
    (IsHermiteBiehler fun z ↦ z - conj l) ↔ 0 < l.im := by
  have key (z : ℂ) : ‖conj z - conj l‖ < ‖z - conj l‖ ↔ 0 < z.im * l.im := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    simpa using (key Complex.I).1 (h.norm_lt (z := Complex.I) (by simp))
  · exact fun h ↦ isHermiteBiehler_iff.2
      ⟨differentiable_id.sub_const _, fun z hz ↦ (key z).2 (mul_pos hz h)⟩

end TauCeti
