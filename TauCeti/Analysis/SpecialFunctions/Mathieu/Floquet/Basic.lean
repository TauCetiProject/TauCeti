/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations

/-!
# Floquet's theorem and the characteristic exponents of Mathieu's equation

The coefficient `a - 2q cos 2z` of Mathieu's equation has period `π`, so the translate by `π` of a
solution is a solution. A solution `w` with `w(z + π) = e^{iπν} w(z)` for some `ν ∈ ℂ` is a
*Floquet solution* with respect to `ν` (DLMF 28.2.14). The translation by `π` acts on the Cauchy
data `(w(0), w'(0))` of the solutions through the matrix

  `M = [[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]`

of DLMF 28.2.15 (`TauCeti.mathieuMonodromy`), whose determinant is the Wronskian `1` of the basic
solutions and whose trace is `w_I(π) + w_II'(π) = 2 w_I(π)` (DLMF 28.2.9). So the Floquet solutions
with respect to `ν` are governed by the characteristic equation `cos πν = w_I(π; a, q)`
(DLMF 28.2.16), whose solutions `ν` are the *characteristic exponents*.

## Main results

* `TauCeti.det_mathieuMonodromy`, `TauCeti.trace_mathieuMonodromy`,
  `TauCeti.charpoly_mathieuMonodromy`, `TauCeti.mem_spectrum_mathieuMonodromy_iff`: `det M = 1` and
  `tr M = 2 w_I(π)`, so the eigenvalues of `M` are the roots of `ρ² - 2 w_I(π) ρ + 1`.
* `TauCeti.IsMathieuSolution.mathieuMonodromy_mulVec`: `M` maps the Cauchy data of a solution at
  `0` to those at `π`; `TauCeti.IsMathieuSolution.forall_add_pi_eq_mul_iff_mulVec`: a solution
  has `w(z + π) = ρ w(z)` iff its Cauchy data at `0` satisfy the eigenvector equation of `M` for
  `ρ`; `TauCeti.IsMathieuSolution.eq_zero_iff`: a solution vanishes iff its Cauchy data at `0` do.
* `TauCeti.exists_mathieuSolution_forall_add_pi_eq_mul_iff`: a nontrivial solution with
  `w(z + π) = ρ w(z)` exists iff `ρ² - 2 w_I(π) ρ + 1 = 0`.
* `TauCeti.exists_mathieuFloquet_iff` (DLMF 28.2.14–28.2.16): a nontrivial solution with
  `w(z + π) = e^{iπν} w(z)` exists iff `cos πν = w_I(π; a, q)`, and
  `TauCeti.exists_mathieuFloquet_iff_mem_spectrum`: iff `e^{iπν}` is an eigenvalue of `M`.
* `TauCeti.exists_re_mem_Icc_forall_cos_pi_mul_eq_mathieuWI_pi_iff`: the characteristic exponents
  are the numbers `±ν₀ + 2n`, `n ∈ ℤ`, for some `ν₀` with `0 ≤ Re ν₀ ≤ 1`, and
  `TauCeti.analyticOrderAt_cos_pi_mul_sub_mathieuWI_pi_eq_two_iff`: a characteristic exponent `ν`
  is a double root of the characteristic equation iff `ν ∈ ℤ` (otherwise it is a simple root, by
  `Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`).
* `TauCeti.IsMathieuSolution.add_pi_add_sub_pi` (DLMF 28.2.17): every solution satisfies
  `w(z + π) + w(z - π) = 2 w_I(π) w(z)`, that is `2 cos(πν) w(z)` for a characteristic exponent
  `ν`; `TauCeti.IsMathieuSolution.floquet_or`: for a characteristic exponent `ν`, every solution
  `w` is a Floquet solution with respect to `ν`, or `w(z + π) - e^{iπν} w(z)` is a nontrivial
  Floquet solution with respect to `-ν`.
* `TauCeti.IsMathieuSolution.exists_eq_add_floquet`: if `ν ∉ ℤ`, every solution is the sum of a
  Floquet solution with respect to `ν` and one with respect to `-ν`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§19.4, 19.41, pp. 412–414.
* *NIST Digital Library of Mathematical Functions*, equations 28.2.14–28.2.17,
  <https://dlmf.nist.gov/28.2>.

The Floquet theorem, the characteristic equation, the connection formula and the dichotomy are
adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Mathieu/Basic/Floquet.lean` (`DLMF.Mathieu.exists_isFloquetSolution_iff`,
`exists_isFloquetSolution_iff_charExp`, `IsMathieuSolution.add_pi_add_sub_pi`,
`IsMathieuSolution.isFloquet_or`), and the description of the characteristic exponents from
`DLMF/Mathieu/Properties/FloquetExponents.lean` (`DLMF.Mathieu.isMathieuCharExp_iff`,
`re_arccosPrincipal_mathieuWI_div_pi_mem`, `isMathieuCharExp_double_iff`) of the same project.
-/

public section

open Complex Matrix Polynomial
open scoped Real

namespace TauCeti

variable {a q : ℂ} {w : ℂ → ℂ}

/-! ### The matrix of the translation by `π` -/

section Monodromy

/-- The matrix `M = [[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]` of Mathieu's equation
(DLMF 28.2.15). It maps the Cauchy data at `0` of a solution to its Cauchy data at `π`
(`TauCeti.IsMathieuSolution.mathieuMonodromy_mulVec`). -/
noncomputable def mathieuMonodromy (a q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π]

variable (a q) in
/-- Definition of `TauCeti.mathieuMonodromy`. -/
theorem mathieuMonodromy_def :
    mathieuMonodromy a q =
      !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π] :=
  (rfl)

variable (a q) in
/-- The trace of the matrix 28.2.15 is `w_I(π) + w_II'(π) = 2 w_I(π)`. -/
@[simp]
theorem trace_mathieuMonodromy : (mathieuMonodromy a q).trace = 2 * mathieuWI a q π := by
  rw [mathieuMonodromy_def, trace_fin_two_of, ← mathieuWI_pi_eq_deriv_mathieuWII_pi, two_mul]

variable (a q) in
/-- `det (M - μ I) = μ² - 2 w_I(π) μ + 1` for the matrix 28.2.15. -/
theorem det_mathieuMonodromy_sub_smul (μ : ℂ) :
    (mathieuMonodromy a q - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      μ ^ 2 - 2 * mathieuWI a q π * μ + 1 := by
  have hM : mathieuMonodromy a q - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![mathieuWI a q π - μ, mathieuWII a q π;
        deriv (mathieuWI a q) π, deriv (mathieuWII a q) π - μ] := by
    rw [mathieuMonodromy_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, det_fin_two_of]
  linear_combination wronskian_mathieuWI_mathieuWII a q π +
    μ * mathieuWI_pi_eq_deriv_mathieuWII_pi a q

variable (a q) in
/-- The determinant of the matrix 28.2.15 is the Wronskian `1` of the basic solutions. -/
@[simp]
theorem det_mathieuMonodromy : (mathieuMonodromy a q).det = 1 := by
  simpa using det_mathieuMonodromy_sub_smul a q 0

variable (a q) in
/-- The characteristic polynomial of the matrix 28.2.15 is `X² - 2 w_I(π) X + 1`. -/
theorem charpoly_mathieuMonodromy :
    (mathieuMonodromy a q).charpoly = X ^ 2 - C (2 * mathieuWI a q π) * X + 1 := by
  rw [charpoly_fin_two, trace_mathieuMonodromy, det_mathieuMonodromy, map_one]

variable (a q) in
/-- The eigenvalues of the matrix 28.2.15 are the roots of `ρ² - 2 w_I(π) ρ + 1`. -/
theorem mem_spectrum_mathieuMonodromy_iff {ρ : ℂ} :
    ρ ∈ spectrum ℂ (mathieuMonodromy a q) ↔ ρ ^ 2 - 2 * mathieuWI a q π * ρ + 1 = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_mathieuMonodromy, IsRoot.def]
  simp

/-- The matrix 28.2.15 maps the Cauchy data `(w(0), w'(0))` of a solution of Mathieu's equation
to its Cauchy data `(w(π), w'(π))`. -/
theorem IsMathieuSolution.mathieuMonodromy_mulVec (hw : IsMathieuSolution a q w) :
    mathieuMonodromy a q *ᵥ ![w 0, deriv w 0] = ![w π, deriv w π] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, mathieuMonodromy_def, Fin.sum_univ_two, hw.eq_add π,
      hw.deriv_eq_add π] <;> ring

end Monodromy

/-! ### Floquet's theorem -/

section Floquet

/-- A solution of Mathieu's equation is zero iff its Cauchy data at `0` vanish. -/
theorem IsMathieuSolution.eq_zero_iff (hw : IsMathieuSolution a q w) :
    w = 0 ↔ ![w 0, deriv w 0] = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ funext fun z ↦ ?_⟩
  have h0 : w 0 = 0 := by simpa using congrFun h 0
  have h1 : deriv w 0 = 0 := by simpa using congrFun h 1
  simp [hw.eq_add z, h0, h1]

/-- A solution of Mathieu's equation satisfies `w(z + π) = ρ w(z)` for all `z` iff its Cauchy data
at `0` satisfy the eigenvector equation of the matrix 28.2.15 for `ρ`. -/
theorem IsMathieuSolution.forall_add_pi_eq_mul_iff_mulVec (hw : IsMathieuSolution a q w)
    (ρ : ℂ) :
    (∀ z, w (z + π) = ρ * w z) ↔
      mathieuMonodromy a q *ᵥ ![w 0, deriv w 0] = ρ • ![w 0, deriv w 0] := by
  rw [hw.mathieuMonodromy_mulVec]
  constructor
  · intro h
    have hd : deriv w π = ρ * deriv w 0 := by
      have := congrArg (fun f ↦ deriv f 0) (funext h)
      simpa only [deriv_comp_add_const, zero_add,
        deriv_const_mul_field] using this
    simp [Matrix.smul_cons, hd, ← h 0]
  · intro h
    have h0 : w π = ρ * w 0 := by simpa using congrFun h 0
    have h1 : deriv w π = ρ * deriv w 0 := by simpa using congrFun h 1
    intro z
    have key := hw.comp_add_pi.eq_of_eq_of_deriv_eq (z₀ := 0) (hw.smul ρ)
      (by simpa using h0)
      (by rw [deriv_comp_add_const, zero_add, deriv_const_smul _ (hw.differentiable 0)]
          simpa using h1)
    simpa using congrFun key z

/-- **Multipliers of Mathieu's equation.** There is a nontrivial solution with
`w(z + π) = ρ w(z)` iff `ρ² - 2 w_I(π) ρ + 1 = 0`. -/
theorem exists_mathieuSolution_forall_add_pi_eq_mul_iff (a q ρ : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = ρ * w z) ↔
      ρ ^ 2 - 2 * mathieuWI a q π * ρ + 1 = 0 := by
  rw [← det_mathieuMonodromy_sub_smul, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hw0, hm⟩
    refine ⟨![w 0, deriv w 0], fun h ↦ hw0 (hw.eq_zero_iff.2 h), ?_⟩
    rw [sub_mulVec, (hw.forall_add_pi_eq_mul_iff_mulVec ρ).1 hm, smul_mulVec, one_mulVec,
      sub_self]
  · rintro ⟨d, hd0, hd⟩
    obtain ⟨u, ⟨hu, hu0, hu1⟩, -⟩ := existsUnique_isMathieuSolution a q 0 (d 0) (d 1)
    have hdata : ![u 0, deriv u 0] = d := by
      ext i
      fin_cases i <;> simp [hu0, hu1]
    refine ⟨u, hu, fun h ↦ hd0 ?_, (hu.forall_add_pi_eq_mul_iff_mulVec ρ).2 ?_⟩
    · rw [← hdata, h]
      simp
    · rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hd
      rwa [hdata]

/-- **Floquet's theorem for Mathieu's equation** (DLMF 28.2.14–28.2.16). For `ν ∈ ℂ` there is a
nontrivial solution with `w(z + π) = e^{iπν} w(z)` iff `cos πν = w_I(π; a, q)`. -/
theorem exists_mathieuFloquet_iff (a q ν : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = cexp (π * I * ν) * w z) ↔
      Complex.cos (π * ν) = mathieuWI a q π := by
  rw [exists_mathieuSolution_forall_add_pi_eq_mul_iff]
  simpa only [mul_right_comm _ I] using
    (Complex.cos_eq_iff_quadratic (z := π * ν) (w := mathieuWI a q π)).symm

/-- **Floquet's theorem, matrix form** (DLMF 28.2.14–28.2.15). For `ν ∈ ℂ` there is a nontrivial
solution with `w(z + π) = e^{iπν} w(z)` iff `e^{iπν}` is an eigenvalue of the matrix 28.2.15. -/
theorem exists_mathieuFloquet_iff_mem_spectrum (a q ν : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = cexp (π * I * ν) * w z) ↔
      cexp (π * I * ν) ∈ spectrum ℂ (mathieuMonodromy a q) := by
  rw [mem_spectrum_mathieuMonodromy_iff, exists_mathieuSolution_forall_add_pi_eq_mul_iff]

end Floquet

/-! ### The characteristic exponents -/

section Exponents

variable (a q) in
/-- **The characteristic exponents** (DLMF §28.2(iii)). There is `ν₀` with `0 ≤ Re ν₀ ≤ 1` such
that the solutions of the characteristic equation `cos πν = w_I(π; a, q)` are exactly the numbers
`ν₀ + 2n` and `-ν₀ + 2n` with `n ∈ ℤ`. -/
theorem exists_re_mem_Icc_forall_cos_pi_mul_eq_mathieuWI_pi_iff :
    ∃ ν₀ : ℂ, ν₀.re ∈ Set.Icc 0 1 ∧ ∀ ν : ℂ,
      Complex.cos (π * ν) = mathieuWI a q π ↔ ∃ n : ℤ, ν = ν₀ + 2 * n ∨ ν = -ν₀ + 2 * n :=
  Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff _

/-- **Double characteristic exponents** (DLMF §28.2(iii)). A solution `ν` of the characteristic
equation `cos πν = w_I(π; a, q)` is a double root, a zero of order `2` of
`ν ↦ cos πν - w_I(π; a, q)`, iff `ν` is an integer; otherwise it is a simple root
(`Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`). -/
theorem analyticOrderAt_cos_pi_mul_sub_mathieuWI_pi_eq_two_iff {ν : ℂ}
    (hν : Complex.cos (π * ν) = mathieuWI a q π) :
    analyticOrderAt (fun z : ℂ ↦ Complex.cos (π * z) - mathieuWI a q π) ν = 2 ↔
      ∃ n : ℤ, ν = n :=
  Complex.analyticOrderAt_cos_pi_mul_sub_eq_two_iff hν

end Exponents

/-! ### The connection formula and the Floquet dichotomy -/

section Connection

/-- **The connection formula** (DLMF 28.2.17). Every solution of Mathieu's equation satisfies
`w(z + π) + w(z - π) = 2 w_I(π) w(z)`; for a characteristic exponent `ν` the factor `2 w_I(π)` is
`2 cos πν`. -/
theorem IsMathieuSolution.add_pi_add_sub_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π) + w (z - π) = 2 * mathieuWI a q π * w z := by
  rw [hw.eq_add (z + π), hw.eq_add (z - π), hw.eq_add z, mathieuWI_add_pi, mathieuWI_sub_pi,
    mathieuWII_add_pi, mathieuWII_sub_pi, ← mathieuWI_pi_eq_deriv_mathieuWII_pi]
  ring

/-- The solutions `k (w(z + π) - c w(z))` built from a solution `w` and its translate by `π`. -/
private theorem IsMathieuSolution.mul_add_pi_sub_mul (hw : IsMathieuSolution a q w) (k c : ℂ) :
    IsMathieuSolution a q fun z ↦ k * (w (z + π) - c * w z) := by
  convert (hw.comp_add_pi.add (hw.smul (-c))).smul k using 1
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `ν` is a characteristic exponent, `cos πν = w_I(π; a, q)`, then for every solution `w` of
Mathieu's equation the solution `v(z) = w(z + π) - e^{iπν} w(z)` satisfies
`v(z + π) = e^{-iπν} v(z)`: it is a Floquet solution with respect to `-ν`, possibly zero. -/
theorem IsMathieuSolution.floquet_add_pi_sub_mul {ν : ℂ}
    (hc : Complex.cos (π * ν) = mathieuWI a q π) (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π + π) - cexp (π * I * ν) * w (z + π) =
      cexp (π * I * -ν) * (w (z + π) - cexp (π * I * ν) * w z) := by
  have hchar := Complex.cos_eq_iff_quadratic.1 hc
  rw [mul_right_comm _ ν I] at hchar
  have h2 := hw.add_pi_add_sub_pi (z + π)
  rw [add_sub_cancel_right] at h2
  rw [mul_neg, Complex.exp_neg]
  apply mul_left_cancel₀ (Complex.exp_ne_zero (π * I * ν))
  field_simp
  linear_combination cexp (π * I * ν) * h2 - w (z + π) * hchar

/-- **The Floquet dichotomy** (DLMF §28.2(iv), after 28.2.17). If `ν` is a characteristic
exponent, `cos πν = w_I(π; a, q)`, then every solution `w` of Mathieu's equation either satisfies
`w(z + π) = e^{iπν} w(z)`, or `v(z) = w(z + π) - e^{iπν} w(z)` is a nontrivial solution with
`v(z + π) = e^{-iπν} v(z)`. -/
theorem IsMathieuSolution.floquet_or {ν : ℂ} (hc : Complex.cos (π * ν) = mathieuWI a q π)
    (hw : IsMathieuSolution a q w) :
    (∀ z, w (z + π) = cexp (π * I * ν) * w z) ∨
      (IsMathieuSolution a q (fun z ↦ w (z + π) - cexp (π * I * ν) * w z) ∧
        (fun z ↦ w (z + π) - cexp (π * I * ν) * w z) ≠ 0 ∧
        ∀ z, w (z + π + π) - cexp (π * I * ν) * w (z + π) =
          cexp (π * I * -ν) * (w (z + π) - cexp (π * I * ν) * w z)) := by
  by_cases hv : ∀ z, w (z + π) - cexp (π * I * ν) * w z = 0
  · exact Or.inl fun z ↦ sub_eq_zero.1 (hv z)
  exact Or.inr ⟨by simpa only [one_mul] using hw.mul_add_pi_sub_mul 1 (cexp (π * I * ν)),
    fun h ↦ hv fun z ↦ congrFun h z, hw.floquet_add_pi_sub_mul hc⟩

/-- **Floquet solutions for `ν` and `-ν` span the solutions** (DLMF §28.2(iii)). If `ν` is a
characteristic exponent, `cos πν = w_I(π; a, q)`, and `ν ∉ ℤ`, then every solution `w` of
Mathieu's equation is `u + v` with `u` a Floquet solution with respect to `ν` and `v` one with
respect to `-ν`. Explicitly, `u` and `-v` are `w(z + π) - e^{∓iπν} w(z)` divided by
`e^{iπν} - e^{-iπν}`. -/
theorem IsMathieuSolution.exists_eq_add_floquet {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n)
    (hc : Complex.cos (π * ν) = mathieuWI a q π) (hw : IsMathieuSolution a q w) :
    ∃ u v : ℂ → ℂ, IsMathieuSolution a q u ∧ IsMathieuSolution a q v ∧
      (∀ z, u (z + π) = cexp (π * I * ν) * u z) ∧
      (∀ z, v (z + π) = cexp (π * I * -ν) * v z) ∧ w = u + v := by
  set ρ := cexp (π * I * ν)
  set σ := cexp (π * I * -ν)
  -- the two multipliers are distinct since `ν ∉ ℤ`
  have hd : ρ - σ ≠ 0 := sub_ne_zero.2 <| by
    simpa [ρ, σ, mul_neg] using Complex.exp_ne_exp_neg (z := π * I * ν) fun n hn ↦
      hν n (mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
        (hn.trans (mul_comm _ _)))
  have hc' : Complex.cos (π * -ν) = mathieuWI a q π := by rwa [mul_neg, Complex.cos_neg]
  have hσ := hw.floquet_add_pi_sub_mul hc'
  have hρ := hw.floquet_add_pi_sub_mul hc
  rw [neg_neg] at hσ
  refine ⟨fun z ↦ (ρ - σ)⁻¹ * (w (z + π) - σ * w z), fun z ↦ -(ρ - σ)⁻¹ * (w (z + π) - ρ * w z),
    ?_, ?_, fun z ↦ ?_, fun z ↦ ?_, funext fun z ↦ ?_⟩
  · exact hw.mul_add_pi_sub_mul _ σ
  · exact hw.mul_add_pi_sub_mul _ ρ
  · linear_combination (ρ - σ)⁻¹ * hσ z
  · linear_combination -(ρ - σ)⁻¹ * hρ z
  · simp only [Pi.add_apply]
    field_simp
    ring

end Connection

end TauCeti
