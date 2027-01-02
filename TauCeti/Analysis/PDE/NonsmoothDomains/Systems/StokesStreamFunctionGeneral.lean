/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Biharmonic stream functions in an angle for general `λ`

At a general complex exponent `λ`, the biharmonic functions in an angle are
`r^(λ+1) F(θ)` with
`F(θ) = c₀ cos((λ+1)θ) + c₁ sin((λ+1)θ) + c₂ cos((λ-1)θ) + c₃ sin((λ-1)θ)`.
The four boundary conditions `F(0) = F′(0) = F(ω) = F′(ω) = 0` have a nonzero solution `c` if
and only if `sin²(λω) = λ² sin²ω`. Eliminating `c₂ = -c₀` and `c₃ = -((λ+1)/(λ-1)) c₁` leaves a
two-by-two system whose determinant is
`(4/(λ-1)) (λ² sin²ω - sin²(λω))`.

The equivalence below is stated for every real `ω` and complex `λ`, dropping the roadmap
restrictions `ω > 0` and `λ ∉ {0, 1, -1}`. At `λ = 1` the displayed formula is degenerate and the
equivalence is proved directly; at `λ = 0` and `λ = -1` the basis also degenerates, but the
algebraic equivalence still holds.

## References

* H. K. Moffatt, *Viscous and resistive eddies near a sharp corner*, J. Fluid Mech. 18 (1964),
  1–18.
-/

public section

namespace TauCeti.PDE

private theorem stokes_streamFunction_general_det_eq (ω : ℝ) {lam : ℂ} (hlam1 : lam ≠ 1) :
    (lam + 1) * (Complex.cos ((lam + 1) * ω) - Complex.cos ((lam - 1) * ω)) ^ 2 -
      (Complex.sin ((lam + 1) * ω) -
          (lam + 1) / (lam - 1) * Complex.sin ((lam - 1) * ω)) *
        (-(lam + 1) * Complex.sin ((lam + 1) * ω) +
          (lam - 1) * Complex.sin ((lam - 1) * ω)) =
      (4 / (lam - 1)) * (lam ^ 2 * Complex.sin (ω : ℂ) ^ 2 -
        Complex.sin ((lam * ω : ℂ)) ^ 2) := by
  have hb : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have h1 : (lam + 1) * (ω : ℂ) = lam * (ω : ℂ) + (ω : ℂ) := by ring
  have h2 : (lam - 1) * (ω : ℂ) = lam * (ω : ℂ) - (ω : ℂ) := by ring
  simp only [h1, h2, Complex.cos_add, Complex.cos_sub, Complex.sin_add, Complex.sin_sub]
  have hsc : Complex.sin (ω : ℂ) ^ 2 + Complex.cos (ω : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (ω : ℂ)
  have hsc2 : Complex.sin (lam * (ω : ℂ)) ^ 2 + Complex.cos (lam * (ω : ℂ)) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (lam * (ω : ℂ))
  field_simp [hb]
  linear_combination 4 * lam ^ 2 * Complex.sin (ω : ℂ) ^ 2 * hsc2 -
    4 * Complex.sin (lam * (ω : ℂ)) ^ 2 * hsc


private theorem stokes_streamFunction_general_det_zero (lam A B C c0 c1 : ℂ)
    (hc : c0 ≠ 0 ∨ c1 ≠ 0) (hEq1 : A * c0 + B * c1 = 0)
    (hEq2 : C * c0 + (lam + 1) * A * c1 = 0) :
    (lam + 1) * A ^ 2 - B * C = 0 := by
  by_cases hc0 : c0 = 0
  · have hc1 : c1 ≠ 0 := by
      rcases hc with h | h
      · exact absurd hc0 h
      · exact h
    have hB0 : B = 0 := by
      have : B * c1 = 0 := by simpa [hc0] using hEq1
      exact (mul_eq_zero.mp this).resolve_right hc1
    have hLA : (lam + 1) * A = 0 := by
      have : ((lam + 1) * A) * c1 = 0 := by
        have := hEq2
        rw [hc0, mul_zero, zero_add] at this
        simpa [mul_assoc] using this
      exact (mul_eq_zero.mp this).resolve_right hc1
    rw [hB0]
    linear_combination A * hLA
  · have hdet0 : ((lam + 1) * A ^ 2 - B * C) * c0 = 0 := by
      linear_combination (lam + 1) * A * hEq1 - B * hEq2
    exact (mul_eq_zero.mp hdet0).resolve_right hc0

private theorem stokes_streamFunction_general_forward (ω : ℝ) {lam : ℂ} (hlam1 : lam ≠ 1)
    {c : Fin 4 → ℂ} (hcne : c ≠ 0) (h0 : c 0 + c 2 = 0)
    (h1 : (lam + 1) * c 1 + (lam - 1) * c 3 = 0)
    (h2 : c 0 * Complex.cos ((lam + 1) * (ω : ℂ)) +
        c 1 * Complex.sin ((lam + 1) * (ω : ℂ)) +
        c 2 * Complex.cos ((lam - 1) * (ω : ℂ)) +
        c 3 * Complex.sin ((lam - 1) * (ω : ℂ)) = 0)
    (h3 : -(lam + 1) * c 0 * Complex.sin ((lam + 1) * (ω : ℂ)) +
        (lam + 1) * c 1 * Complex.cos ((lam + 1) * (ω : ℂ)) -
        (lam - 1) * c 2 * Complex.sin ((lam - 1) * (ω : ℂ)) +
        (lam - 1) * c 3 * Complex.cos ((lam - 1) * (ω : ℂ)) = 0) :
    Complex.sin ((lam * (ω : ℂ)) : ℂ) ^ 2 = lam ^ 2 * (Real.sin ω : ℂ) ^ 2 := by
  have hb : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  set A : ℂ := Complex.cos ((lam + 1) * (ω : ℂ)) - Complex.cos ((lam - 1) * (ω : ℂ))
    with hAdef
  set B : ℂ := Complex.sin ((lam + 1) * (ω : ℂ)) -
      (lam + 1) / (lam - 1) * Complex.sin ((lam - 1) * (ω : ℂ)) with hBdef
  set C : ℂ := -(lam + 1) * Complex.sin ((lam + 1) * (ω : ℂ)) +
      (lam - 1) * Complex.sin ((lam - 1) * (ω : ℂ)) with hCdef
  have hc2 : c 2 = -c 0 := by linear_combination h0
  have hc3 : c 3 = -((lam + 1) / (lam - 1)) * c 1 := by
    have h := congrArg (fun x : ℂ => x / (lam - 1)) h1
    field_simp [hb] at h ⊢
    linear_combination h
  have hEqA : A * c 0 + B * c 1 = 0 := by
    rw [hc2, hc3] at h2
    rw [hAdef, hBdef]
    linear_combination h2
  have hEqB : C * c 0 + (lam + 1) * A * c 1 = 0 := by
    rw [hc2, hc3] at h3
    rw [hAdef, hCdef]
    field_simp [hb] at h3 ⊢
    linear_combination h3
  have hpair : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hc2' : c 2 = 0 := by simpa [h.1] using hc2
    have hc3' : c 3 = 0 := by simpa [h.2] using hc3
    apply hcne
    funext i
    fin_cases i <;> simp [h.1, h.2, hc2', hc3']
  have hdet : (lam + 1) * A ^ 2 - B * C = 0 :=
    stokes_streamFunction_general_det_zero lam A B C (c 0) (c 1) hpair hEqA hEqB
  have hdet_eq := stokes_streamFunction_general_det_eq ω hlam1
  have h4 : (4 / (lam - 1)) * (lam ^ 2 * Complex.sin (ω : ℂ) ^ 2 -
      Complex.sin (lam * (ω : ℂ)) ^ 2) = 0 := by
    rw [← hdet_eq]
    exact hdet
  have h4ne : (4 / (lam - 1) : ℂ) ≠ 0 := div_ne_zero (by norm_num) hb
  have hzero : lam ^ 2 * Complex.sin (ω : ℂ) ^ 2 -
      Complex.sin (lam * (ω : ℂ)) ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left h4ne
  rw [Complex.ofReal_sin]
  linear_combination -hzero

private theorem stokes_streamFunction_general_backward (ω : ℝ) {lam : ℂ} (hlam1 : lam ≠ 1)
    (hzero : Complex.sin (lam * (ω : ℂ)) ^ 2 = lam ^ 2 * Complex.sin (ω : ℂ) ^ 2) :
    ∃ c : Fin 4 → ℂ, c ≠ 0 ∧ c 0 + c 2 = 0 ∧
      (lam + 1) * c 1 + (lam - 1) * c 3 = 0 ∧
      c 0 * Complex.cos ((lam + 1) * (ω : ℂ)) +
        c 1 * Complex.sin ((lam + 1) * (ω : ℂ)) +
        c 2 * Complex.cos ((lam - 1) * (ω : ℂ)) +
        c 3 * Complex.sin ((lam - 1) * (ω : ℂ)) = 0 ∧
      -(lam + 1) * c 0 * Complex.sin ((lam + 1) * (ω : ℂ)) +
        (lam + 1) * c 1 * Complex.cos ((lam + 1) * (ω : ℂ)) -
        (lam - 1) * c 2 * Complex.sin ((lam - 1) * (ω : ℂ)) +
        (lam - 1) * c 3 * Complex.cos ((lam - 1) * (ω : ℂ)) = 0 := by
  have hb : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  set A : ℂ := Complex.cos ((lam + 1) * (ω : ℂ)) - Complex.cos ((lam - 1) * (ω : ℂ))
    with hAdef
  set B : ℂ := Complex.sin ((lam + 1) * (ω : ℂ)) -
      (lam + 1) / (lam - 1) * Complex.sin ((lam - 1) * (ω : ℂ)) with hBdef
  set C : ℂ := -(lam + 1) * Complex.sin ((lam + 1) * (ω : ℂ)) +
      (lam - 1) * Complex.sin ((lam - 1) * (ω : ℂ)) with hCdef
  have hD : (lam + 1) * A ^ 2 - B * C = 0 := by
    rw [hAdef, hBdef, hCdef, stokes_streamFunction_general_det_eq ω hlam1, hzero, sub_self,
      mul_zero]
  by_cases hAB : A = 0 ∧ B = 0
  · have hA0 : Complex.cos ((lam + 1) * (ω : ℂ)) - Complex.cos ((lam - 1) * (ω : ℂ)) = 0 := by
      simpa [hAdef] using hAB.1
    refine ⟨![0, 1, 0, -((lam + 1) / (lam - 1))], ?_, ?_, ?_, ?_, ?_⟩
    · intro hc
      have h10 : (1 : ℂ) = 0 := by simpa using congrFun hc 1
      norm_num at h10
    · simp
    · simp
      field_simp [hb]
      ring
    · simpa [hBdef, sub_eq_add_neg] using hAB.2
    · simp only [neg_add_rev, Fin.isValue, Matrix.cons_val_zero, mul_zero, zero_mul,
        Matrix.cons_val_one, mul_one, zero_add, Matrix.cons_val, sub_zero, mul_neg, neg_mul]
      have hAeq : Complex.cos ((lam - 1) * (ω : ℂ)) =
          Complex.cos ((lam + 1) * (ω : ℂ)) := by linear_combination -hA0
      rw [hAeq]
      have hbcoef : (lam - 1) * ((lam + 1) / (lam - 1)) = lam + 1 := by field_simp [hb]
      linear_combination (-Complex.cos ((lam + 1) * (ω : ℂ))) * hbcoef
  · refine ⟨![B, -A, -B, (lam + 1) * A / (lam - 1)], ?_, ?_, ?_, ?_, ?_⟩
    · intro hc
      by_cases hB0 : B = 0
      · have hAne : A ≠ 0 := fun hA0 => hAB ⟨hA0, hB0⟩
        have hnegA0 : -A = 0 := by simpa using congrFun hc 1
        exact hAne (neg_eq_zero.mp hnegA0)
      · have hB0' : B = 0 := by simpa using congrFun hc 0
        exact hB0 hB0'
    · simp
    · simp
      field_simp [hb]
      ring
    · simp [A, B]
      ring
    · simp only [neg_add_rev, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, neg_mul, Matrix.cons_val, sub_neg_eq_add]
      have hcoef : (lam - 1) * ((lam + 1) * A / (lam - 1)) = (lam + 1) * A := by
        field_simp [hb]
      rw [hcoef]
      linear_combination -hD

/-- **Biharmonic stream functions in an angle for general `λ`.** The four boundary conditions on
`F(θ) = c₀ cos((λ+1)θ) + c₁ sin((λ+1)θ) + c₂ cos((λ-1)θ) + c₃ sin((λ-1)θ)` have a nonzero
solution if and only if `sin²(λω) = λ² sin²ω`. -/
theorem stokes_streamFunction_iff {ω : ℝ} {lam : ℂ} :
    (∃ c : Fin 4 → ℂ, c ≠ 0 ∧ c 0 + c 2 = 0 ∧
        (lam + 1) * c 1 + (lam - 1) * c 3 = 0 ∧
        c 0 * Complex.cos ((lam + 1) * (ω : ℂ)) +
          c 1 * Complex.sin ((lam + 1) * (ω : ℂ)) +
          c 2 * Complex.cos ((lam - 1) * (ω : ℂ)) +
          c 3 * Complex.sin ((lam - 1) * (ω : ℂ)) = 0 ∧
        -(lam + 1) * c 0 * Complex.sin ((lam + 1) * (ω : ℂ)) +
          (lam + 1) * c 1 * Complex.cos ((lam + 1) * (ω : ℂ)) -
          (lam - 1) * c 2 * Complex.sin ((lam - 1) * (ω : ℂ)) +
          (lam - 1) * c 3 * Complex.cos ((lam - 1) * (ω : ℂ)) = 0) ↔
      Complex.sin ((lam * (ω : ℂ)) : ℂ) ^ 2 = lam ^ 2 * (Real.sin ω : ℂ) ^ 2 := by
  by_cases hlam1 : lam = 1
  · subst lam
    constructor
    · intro _
      simp only [one_mul, one_pow]
      rw [Complex.ofReal_sin]
    · intro _
      refine ⟨![0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
      · intro hc
        have h10 : (1 : ℂ) = 0 := by simpa using congrFun hc 3
        norm_num at h10
      · simp
      · simp
      · simp [Complex.cos_zero, Complex.sin_zero]
      · simp [Complex.cos_zero, Complex.sin_zero]
  · constructor
    · rintro ⟨c, hcne, h0, h1, h2, h3⟩
      exact stokes_streamFunction_general_forward ω hlam1 hcne h0 h1 h2 h3
    · intro hzero
      rw [Complex.ofReal_sin] at hzero
      exact stokes_streamFunction_general_backward ω hlam1 hzero

end TauCeti.PDE
