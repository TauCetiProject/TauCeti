/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.ODE.Hill
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Monodromy and Floquet's theorem for Hill's equation

Let `Q : ℝ → ℝ` be continuous and `π`-periodic, and consider Hill's equation
`w'' + (λ + Q(x)) w = 0` (`TauCeti.IsHillSolution`). This file develops its Floquet theory over
one period.

* The *monodromy matrix* `TauCeti.hillMonodromy Q λ`, with columns the Cauchy data at `π` of the
  basic solutions `w_I`, `w_II`, maps the Cauchy data at `0` of every solution to its Cauchy data
  at `π` (`TauCeti.IsHillSolution.hillMonodromy_mulVec`). It has determinant `1`, and its trace is
  *Hill's discriminant* `Δ(λ) = w_I(π, λ) + w_II'(π, λ)` (`TauCeti.hillDiscriminant`), so its
  characteristic polynomial is `X² - Δ X + 1` (`TauCeti.charpoly_hillMonodromy`): its
  eigenvalues are the roots of `ρ² - Δ ρ + 1` (`TauCeti.mem_spectrum_hillMonodromy_iff`).
* A *Floquet solution with multiplier `ρ`* (`TauCeti.IsHillFloquet`) is a solution with
  `w(x + π) = ρ w(x)`; for fixed `ρ` these are closed under linear combinations
  (`TauCeti.IsHillFloquet.add`, `TauCeti.IsHillFloquet.smul` and companions). A nonzero one
  exists iff `ρ` is an eigenvalue of the monodromy matrix
  (`TauCeti.exists_isHillFloquet_iff_mem_spectrum`); with `ρ = e^{iπν}` this is
  `2 cos πν = Δ(λ)` (`TauCeti.exists_hillFloquet_iff`), and such a solution has the form
  `e^{iνx} P(x)` with `P` `π`-periodic (`TauCeti.forall_add_eq_exp_mul_iff_exists_periodic`).
* Nonzero Floquet solutions with distinct multipliers have nonzero Wronskian
  (`TauCeti.IsHillFloquet.wronskian_ne_zero`), so for `ν ∉ ℤ` the Floquet solutions for `ν` and
  `-ν` form a fundamental pair (`TauCeti.IsHillFloquet.wronskian_ne_zero_of_exp`).
* Every solution satisfies `w(x + π) + w(x - π) = Δ(λ) w(x)` (DLMF 28.29.13,
  `TauCeti.IsHillSolution.add_pi_add_sub_pi`). If `ρ` is an eigenvalue of the monodromy matrix,
  `w(x + π) - ρ w(x)` is a Floquet solution with multiplier `ρ⁻¹`
  (`TauCeti.IsHillSolution.isHillFloquet_add_pi_sub_mul`); for `ρ = e^{iπν}`, either `w` is a
  Floquet solution for `ν`, or this difference is a nonzero one for `-ν`
  (`TauCeti.IsHillSolution.isHillFloquet_add_pi_sub_exp_mul`).
* Every solution is a Floquet solution with multiplier `ρ` iff the monodromy matrix is `ρ • 1`
  (`TauCeti.forall_isHillFloquet_iff`), which happens as soon as two independent solutions are
  (`TauCeti.IsHillFloquet.of_wronskian_ne_zero`). For `ε = ±1` (characteristic exponent `0` or
  `1`), if `P` is a nonzero Floquet solution with multiplier `ε`, every solution satisfies
  `w(x + π) = ε w(x) + c P(x)` (`TauCeti.IsHillFloquet.exists_add_pi_eq_mul_add`), and for `w`
  independent of `P`, `c = 0` iff the monodromy matrix is `ε • 1`
  (`TauCeti.IsHillFloquet.isHillFloquet_iff_hillMonodromy_eq_smul_one`); this is
  DLMF 28.29.11–28.29.12.
* For an even potential, the half-period identities express `w_I(π)`, `w_I'(π)`, `w_II(π)`,
  `w_II'(π)` through the values at `π/2` (`TauCeti.hillWI_pi_sub_one_of_even` and its
  companions), `w_II'(π) = w_I(π)`, so `Δ = 2 w_I(π)` and the Floquet condition is
  `cos πν = w_I(π, λ)` (DLMF 28.29.14, `TauCeti.exists_hillFloquet_iff_of_even`), and the even and
  odd parts of a `π`-periodic or `π`-antiperiodic solution are again such
  (`TauCeti.IsHillFloquet.smul_hillWI_and_smul_hillWII_of_even`). For `Q = 0` this gives
  `Δ(λ) = 2 cos π√λ` (`TauCeti.hillDiscriminant_zero_potential`).

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §19.4.
* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, §2.6.
* V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §26.A.
* NIST Digital Library of Mathematical Functions, 28.29.6–28.29.15,
  <https://dlmf.nist.gov/28.29>.
-/

public section

open Complex Polynomial Set
open scoped Matrix Real

namespace TauCeti

section FloquetForm

/-- **Floquet form.** A function `w : ℝ → ℂ` satisfies `w(x + T) = e^{iνT} w(x)` for all `x` iff
it is `e^{iνx} P(x)` for a `T`-periodic `P`. -/
theorem forall_add_eq_exp_mul_iff_exists_periodic (w : ℝ → ℂ) (T : ℝ) (ν : ℂ) :
    (∀ x, w (x + T) = exp (T * ν * I) * w x) ↔
      ∃ P : ℝ → ℂ, Function.Periodic P T ∧ ∀ x, w x = exp (x * ν * I) * P x := by
  constructor
  · intro h
    refine ⟨fun x ↦ exp (-(x * ν * I)) * w x, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      rw [h x, ← mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · rintro ⟨P, hP, hw⟩ x
    rw [hw, hw, hP x, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

end FloquetForm

variable {Q : ℝ → ℝ} {lam : ℂ} {u w : ℝ → ℂ}

section Monodromy

/-- **Hill's discriminant** `Δ(λ) = w_I(π, λ) + w_II'(π, λ)`, the trace of the monodromy matrix
`TauCeti.hillMonodromy Q λ`. -/
noncomputable def hillDiscriminant (Q : ℝ → ℝ) (lam : ℂ) : ℂ :=
  hillWI Q lam π + deriv (hillWII Q lam) π

/-- Unfolding `TauCeti.hillDiscriminant`. -/
theorem hillDiscriminant_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillDiscriminant Q lam = hillWI Q lam π + deriv (hillWII Q lam) π :=
  (rfl)

/-- The **monodromy matrix** of Hill's equation over one period `π`,
`[[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]`. Its columns are the Cauchy data at `π` of the basic
solutions, so it maps the Cauchy data at `0` of every solution to its Cauchy data at `π`
(`TauCeti.IsHillSolution.hillMonodromy_mulVec`). -/
noncomputable def hillMonodromy (Q : ℝ → ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![hillWI Q lam π, hillWII Q lam π; deriv (hillWI Q lam) π, deriv (hillWII Q lam) π]

/-- Unfolding `TauCeti.hillMonodromy`. -/
theorem hillMonodromy_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillMonodromy Q lam =
      !![hillWI Q lam π, hillWII Q lam π; deriv (hillWI Q lam) π, deriv (hillWII Q lam) π] :=
  (rfl)

/-- The trace of the monodromy matrix is Hill's discriminant. -/
@[simp]
theorem trace_hillMonodromy (Q : ℝ → ℝ) (lam : ℂ) :
    (hillMonodromy Q lam).trace = hillDiscriminant Q lam := by
  rw [hillMonodromy_def, Matrix.trace_fin_two_of, hillDiscriminant_def]

/-- The monodromy matrix has determinant `1`: this is the unit Wronskian of `w_I`, `w_II` at `π`. -/
@[simp]
theorem det_hillMonodromy (hQ : Continuous Q) (lam : ℂ) : (hillMonodromy Q lam).det = 1 := by
  rw [hillMonodromy_def, Matrix.det_fin_two_of]
  linear_combination hillWI_mul_deriv_hillWII_sub hQ lam π

/-- The characteristic polynomial of the monodromy matrix is `X² - Δ(λ) X + 1`. -/
theorem charpoly_hillMonodromy (hQ : Continuous Q) (lam : ℂ) :
    (hillMonodromy Q lam).charpoly = X ^ 2 - C (hillDiscriminant Q lam) * X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_hillMonodromy, det_hillMonodromy hQ, map_one]

/-- The eigenvalues of the monodromy matrix are the roots of `ρ² - Δ(λ) ρ + 1`. -/
theorem mem_spectrum_hillMonodromy_iff (hQ : Continuous Q) (lam : ℂ) {ρ : ℂ} :
    ρ ∈ spectrum ℂ (hillMonodromy Q lam) ↔ ρ ^ 2 - hillDiscriminant Q lam * ρ + 1 = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_hillMonodromy hQ, IsRoot.def]
  simp

/-- The monodromy matrix maps the Cauchy data `(w(0), w'(0))` of a Hill solution to its Cauchy
data `(w(π), w'(π))`. No periodicity of `Q` is needed. -/
theorem IsHillSolution.hillMonodromy_mulVec (hQ : Continuous Q) (hw : IsHillSolution Q lam w) :
    hillMonodromy Q lam *ᵥ ![w 0, deriv w 0] = ![w π, deriv w π] := by
  rw [hillMonodromy_def, hw.eq_add hQ π, hw.deriv_eq_add hQ π]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end Monodromy

section Floquet

/-- `w` is a **Floquet solution of Hill's equation with multiplier `ρ`**: a solution of
`w'' + (λ + Q(x)) w = 0` with `w(x + π) = ρ w(x)` for every `x`. For `ρ = e^{iπν}` this is a
Floquet solution with characteristic exponent `ν`. -/
def IsHillFloquet (Q : ℝ → ℝ) (lam ρ : ℂ) (w : ℝ → ℂ) : Prop :=
  IsHillSolution Q lam w ∧ ∀ x, w (x + π) = ρ * w x

/-- Unfolding `TauCeti.IsHillFloquet`. -/
theorem isHillFloquet_iff {ρ : ℂ} :
    IsHillFloquet Q lam ρ w ↔ IsHillSolution Q lam w ∧ ∀ x, w (x + π) = ρ * w x :=
  (Iff.rfl)

/-- A Floquet solution is a solution of Hill's equation. -/
theorem IsHillFloquet.isHillSolution {ρ : ℂ} (hw : IsHillFloquet Q lam ρ w) :
    IsHillSolution Q lam w :=
  hw.1

/-- The defining relation `w(x + π) = ρ w(x)` of a Floquet solution. -/
theorem IsHillFloquet.add_pi {ρ : ℂ} (hw : IsHillFloquet Q lam ρ w) (x : ℝ) :
    w (x + π) = ρ * w x :=
  hw.2 x

/-- The zero function is a Floquet solution with every multiplier. -/
theorem isHillFloquet_zero (Q : ℝ → ℝ) (lam ρ : ℂ) : IsHillFloquet Q lam ρ 0 :=
  ⟨isHillSolution_zero Q lam, fun _ ↦ by simp⟩

/-- The sum of two Floquet solutions with multiplier `ρ` is a Floquet solution with
multiplier `ρ`. -/
theorem IsHillFloquet.add {ρ : ℂ} (hu : IsHillFloquet Q lam ρ u) (hw : IsHillFloquet Q lam ρ w) :
    IsHillFloquet Q lam ρ (u + w) :=
  ⟨hu.1.add hw.1, fun x ↦ by simp [hu.add_pi x, hw.add_pi x, mul_add]⟩

/-- The negation of a Floquet solution with multiplier `ρ` is a Floquet solution with
multiplier `ρ`. -/
theorem IsHillFloquet.neg {ρ : ℂ} (hw : IsHillFloquet Q lam ρ w) : IsHillFloquet Q lam ρ (-w) :=
  ⟨hw.1.neg, fun x ↦ by simp [hw.add_pi x]⟩

/-- The difference of two Floquet solutions with multiplier `ρ` is a Floquet solution with
multiplier `ρ`. -/
theorem IsHillFloquet.sub {ρ : ℂ} (hu : IsHillFloquet Q lam ρ u) (hw : IsHillFloquet Q lam ρ w) :
    IsHillFloquet Q lam ρ (u - w) :=
  sub_eq_add_neg u w ▸ hu.add hw.neg

/-- Scaling a Floquet solution with multiplier `ρ` by a complex constant gives a Floquet solution
with multiplier `ρ`. -/
theorem IsHillFloquet.smul {ρ : ℂ} (c : ℂ) (hw : IsHillFloquet Q lam ρ w) :
    IsHillFloquet Q lam ρ (c • w) :=
  ⟨hw.1.smul c, fun x ↦ by simp [hw.add_pi x, mul_left_comm]⟩

/-- For a `π`-periodic potential, a Hill solution is a Floquet solution with multiplier `ρ` iff its
Cauchy data satisfy `w(π) = ρ w(0)` and `w'(π) = ρ w'(0)`. -/
theorem IsHillSolution.isHillFloquet_iff (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) {ρ : ℂ} :
    IsHillFloquet Q lam ρ w ↔ w π = ρ * w 0 ∧ deriv w π = ρ * deriv w 0 := by
  constructor
  · intro h
    refine ⟨by simpa using h.add_pi 0, ?_⟩
    have hd := congrArg (fun f ↦ deriv f 0) (funext h.add_pi)
    simpa [deriv_comp_add_const, deriv_const_mul_field] using hd
  · rintro ⟨h0, h1⟩
    refine ⟨hw, fun x ↦ congrFun ((hw.comp_add_of_periodic hper).eq_of_eq_of_deriv_eq hQ
      (hw.smul ρ) (x₀ := 0) (by simpa using h0) ?_) x⟩
    rw [deriv_comp_add_const, zero_add, h1, deriv_const_smul _ (hw.differentiable 0),
      smul_eq_mul]

/-- **Floquet's theorem, multiplier form.** For a continuous `π`-periodic potential, Hill's
equation has a nonzero Floquet solution with multiplier `ρ` iff `ρ` is an eigenvalue of the
monodromy matrix, that is (`TauCeti.mem_spectrum_hillMonodromy_iff`) a root of
`ρ² - Δ(λ) ρ + 1`. -/
theorem exists_isHillFloquet_iff_mem_spectrum (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (lam ρ : ℂ) :
    (∃ w, IsHillFloquet Q lam ρ w ∧ w ≠ 0) ↔ ρ ∈ spectrum ℂ (hillMonodromy Q lam) := by
  have hdet : (hillMonodromy Q lam - ρ • 1).det = ρ ^ 2 - hillDiscriminant Q lam * ρ + 1 := by
    have h := Matrix.eval_charpoly (hillMonodromy Q lam) ρ
    rw [charpoly_hillMonodromy hQ, ← neg_sub (hillMonodromy Q lam), Matrix.det_neg,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at h
    simpa using h.symm
  rw [mem_spectrum_hillMonodromy_iff hQ, ← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hw0⟩
    obtain ⟨h0, h1⟩ := (hw.isHillSolution.isHillFloquet_iff hQ hper).1 hw
    refine ⟨![w 0, deriv w 0], fun hv ↦ hw0 ?_, ?_⟩
    · exact hw.isHillSolution.eq_zero_of_eq_zero hQ (x₀ := 0)
        (by simpa using congrFun hv 0) (by simpa using congrFun hv 1)
    · rw [Matrix.sub_mulVec, hw.isHillSolution.hillMonodromy_mulVec hQ, Matrix.smul_mulVec,
        Matrix.one_mulVec, h0, h1]
      ext i
      fin_cases i <;> simp
  · rintro ⟨v, hv0, hv⟩
    obtain ⟨w, hw, hw0, hw1⟩ := exists_isHillSolution hQ lam 0 (v 0) (v 1)
    have hdata : v = ![w 0, deriv w 0] := by
      ext i
      fin_cases i <;> simp [hw0, hw1]
    rw [hdata, Matrix.sub_mulVec, hw.hillMonodromy_mulVec hQ, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    refine ⟨w, (hw.isHillFloquet_iff hQ hper).2 ⟨?_, ?_⟩, fun h ↦ hv0 ?_⟩
    · simpa using congrFun hv 0
    · simpa using congrFun hv 1
    · rw [hdata, h]
      ext i
      fin_cases i <;> simp

/-- **Floquet's theorem** (DLMF §28.29(ii)). For a continuous `π`-periodic potential and
`ν : ℂ`, Hill's equation has a nonzero solution with `w(x + π) = e^{iπν} w(x)` iff
`2 cos πν = Δ(λ)`. -/
theorem exists_hillFloquet_iff (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam ν : ℂ) :
    (∃ w, IsHillFloquet Q lam (exp (π * ν * I)) w ∧ w ≠ 0) ↔
      2 * cos (π * ν) = hillDiscriminant Q lam := by
  rw [exists_isHillFloquet_iff_mem_spectrum hQ hper, mem_spectrum_hillMonodromy_iff hQ,
    two_cos, neg_mul, exp_neg]
  have hρ : exp (π * ν * I) ≠ 0 := exp_ne_zero _
  have key : exp (π * ν * I) ^ 2 - hillDiscriminant Q lam * exp (π * ν * I) + 1 =
      exp (π * ν * I) * (exp (π * ν * I) + (exp (π * ν * I))⁻¹ - hillDiscriminant Q lam) := by
    field_simp
    ring
  rw [key, mul_eq_zero, or_iff_right hρ, sub_eq_zero]

/-- **Floquet solutions with distinct multipliers are independent.** Nonzero Floquet solutions
`u`, `w` with multipliers `ρ ≠ σ` have nonzero Wronskian `u w' - u' w` at every point. -/
theorem IsHillFloquet.wronskian_ne_zero (hQ : Continuous Q) {ρ σ : ℂ}
    (hu : IsHillFloquet Q lam ρ u) (hw : IsHillFloquet Q lam σ w) (hu0 : u ≠ 0) (hw0 : w ≠ 0)
    (hρσ : ρ ≠ σ) (x : ℝ) : u x * deriv w x - deriv u x * w x ≠ 0 := by
  intro hW
  obtain ⟨c, rfl⟩ :=
    hu.isHillSolution.exists_eq_smul_of_wronskian_eq_zero hQ hw.isHillSolution hu0 hW
  refine hw0 (funext fun y ↦ ?_)
  have h := hw.add_pi y
  simp only [Pi.smul_apply, smul_eq_mul, hu.add_pi y] at h ⊢
  have h' : (ρ - σ) * (c * u y) = 0 := by linear_combination h
  simpa [sub_ne_zero.2 hρσ] using h'

/-- **Fundamental pair of Floquet solutions.** If `ν ∉ ℤ`, nonzero Floquet solutions for the
characteristic exponents `ν` and `-ν` have nonzero Wronskian, so they form a fundamental pair. -/
theorem IsHillFloquet.wronskian_ne_zero_of_exp (hQ : Continuous Q) {ν : ℂ}
    (hν : ∀ n : ℤ, ν ≠ n) (hu : IsHillFloquet Q lam (exp (π * ν * I)) u)
    (hw : IsHillFloquet Q lam (exp (π * (-ν) * I)) w) (hu0 : u ≠ 0) (hw0 : w ≠ 0) (x : ℝ) :
    u x * deriv w x - deriv u x * w x ≠ 0 := by
  refine hu.wronskian_ne_zero hQ hw hu0 hw0 (fun h ↦ ?_) x
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h2 : (2 * π * I) * (ν - n) = 0 := by linear_combination hn
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact hν n (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hπ))

/-- **The two-period relation** (DLMF 28.29.13). For a continuous `π`-periodic potential, every
solution of Hill's equation satisfies `w(x + π) + w(x - π) = Δ(λ) w(x)`. -/
theorem IsHillSolution.add_pi_add_sub_pi (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    w (x + π) + w (x - π) = hillDiscriminant Q lam * w x := by
  have hdet := hillWI_mul_deriv_hillWII_sub hQ lam π
  have hv := hw.comp_add_of_periodic hper.neg
  have e0 : w 0 = w (-π) * hillWI Q lam π + deriv w (-π) * hillWII Q lam π := by
    simpa [deriv_comp_add_const] using hv.eq_add hQ π
  have e1 : deriv w 0 =
      w (-π) * deriv (hillWI Q lam) π + deriv w (-π) * deriv (hillWII Q lam) π := by
    simpa [deriv_comp_add_const] using hv.deriv_eq_add hQ π
  rw [hw.eq_add_of_periodic hQ hper x, sub_eq_add_neg, hw.eq_add_of_periodic hQ hper.neg x,
    hw.eq_add hQ x, hw.eq_add hQ π, hw.deriv_eq_add hQ π, hillDiscriminant_def]
  linear_combination (deriv (hillWI Q lam) π * hillWII Q lam x
      - deriv (hillWII Q lam) π * hillWI Q lam x) * e0
    + (hillWII Q lam π * hillWI Q lam x - hillWI Q lam π * hillWII Q lam x) * e1
    - (w (-π) * hillWI Q lam x + deriv w (-π) * hillWII Q lam x) * hdet

/-- **Floquet dichotomy, multiplier form.** If `ρ² - Δ(λ) ρ + 1 = 0`, then for every solution `w`
of Hill's equation, `w(x + π) - ρ w(x)` is a Floquet solution with multiplier `ρ⁻¹`. -/
theorem IsHillSolution.isHillFloquet_add_pi_sub_mul (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hw : IsHillSolution Q lam w) {ρ : ℂ}
    (hρ : ρ ^ 2 - hillDiscriminant Q lam * ρ + 1 = 0) :
    IsHillFloquet Q lam ρ⁻¹ (fun x ↦ w (x + π) - ρ * w x) := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    simp at hρ
  have hinv : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0
  refine ⟨(hw.comp_add_of_periodic hper).sub (hw.smul _), fun x ↦ ?_⟩
  have h := hw.add_pi_add_sub_pi hQ hper (x + π)
  rw [add_sub_cancel_right] at h
  linear_combination h - ρ⁻¹ * w (x + π) * hρ
    + ((ρ - hillDiscriminant Q lam) * w (x + π) + w x) * hinv

/-- **Floquet dichotomy.** If `2 cos πν = Δ(λ)`, then for every solution `w` of Hill's equation,
`w(x + π) - e^{iπν} w(x)` is a Floquet solution for the exponent `-ν`. So either `w` is a Floquet
solution for `ν`, or this difference is a nonzero Floquet solution for `-ν`. -/
theorem IsHillSolution.isHillFloquet_add_pi_sub_exp_mul (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hw : IsHillSolution Q lam w) {ν : ℂ}
    (hν : 2 * cos (π * ν) = hillDiscriminant Q lam) :
    IsHillFloquet Q lam (exp (π * (-ν) * I)) (fun x ↦ w (x + π) - exp (π * ν * I) * w x) := by
  have hρ := (mem_spectrum_hillMonodromy_iff hQ lam).1
    ((exists_isHillFloquet_iff_mem_spectrum hQ hper lam _).1
      ((exists_hillFloquet_iff hQ hper lam ν).2 hν))
  have hσ : exp (π * (-ν) * I) = (exp (π * ν * I))⁻¹ := by
    rw [← exp_neg]
    ring_nf
  rw [hσ]
  exact hw.isHillFloquet_add_pi_sub_mul hQ hper hρ

/-- If two Floquet solutions with the same multiplier `ρ` have nonvanishing Wronskian, then every
solution of Hill's equation is a Floquet solution with multiplier `ρ`. -/
theorem IsHillFloquet.of_wronskian_ne_zero (hQ : Continuous Q) {ρ : ℂ} {u₁ u₂ : ℝ → ℂ}
    (hu₁ : IsHillFloquet Q lam ρ u₁) (hu₂ : IsHillFloquet Q lam ρ u₂) {x₀ : ℝ}
    (hW : u₁ x₀ * deriv u₂ x₀ - deriv u₁ x₀ * u₂ x₀ ≠ 0) (hw : IsHillSolution Q lam w) :
    IsHillFloquet Q lam ρ w := by
  obtain ⟨c₁, c₂, rfl⟩ :=
    hu₁.isHillSolution.exists_eq_add_of_wronskian_ne_zero hQ hu₂.isHillSolution hW hw
  exact (hu₁.smul c₁).add (hu₂.smul c₂)

/-- **Coexistence.** Every solution of Hill's equation is a Floquet solution with multiplier `ρ`
iff the monodromy matrix is `ρ • 1`. -/
theorem forall_isHillFloquet_iff (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam ρ : ℂ) :
    (∀ w, IsHillSolution Q lam w → IsHillFloquet Q lam ρ w) ↔ hillMonodromy Q lam = ρ • 1 := by
  constructor
  · intro h
    have hI := isHillSolution_hillWI Q lam
    have hII := isHillSolution_hillWII Q lam
    obtain ⟨hI0, hI1⟩ := (hI.isHillFloquet_iff hQ hper).1 (h _ hI)
    obtain ⟨hII0, hII1⟩ := (hII.isHillFloquet_iff hQ hper).1 (h _ hII)
    rw [hillMonodromy_def, hI0, hI1, hII0, hII1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hillWI_zero hQ, deriv_hillWII_zero hQ]
  · intro hM w hw
    have hv := hw.hillMonodromy_mulVec hQ
    rw [hM, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    refine (hw.isHillFloquet_iff hQ hper).2 ⟨?_, ?_⟩
    · simpa using (congrFun hv 0).symm
    · simpa using (congrFun hv 1).symm

/-- **A second Floquet solution with the same multiplier** (DLMF 28.29.11–28.29.12). If `P` is a
Floquet solution with multiplier `ρ` and `w` is a solution independent of `P`, then `w` is also a
Floquet solution with multiplier `ρ` iff the monodromy matrix is `ρ • 1`. -/
theorem IsHillFloquet.isHillFloquet_iff_hillMonodromy_eq_smul_one (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {ρ : ℂ} {P : ℝ → ℂ} (hP : IsHillFloquet Q lam ρ P)
    (hw : IsHillSolution Q lam w) {x₀ : ℝ} (hW : P x₀ * deriv w x₀ - deriv P x₀ * w x₀ ≠ 0) :
    IsHillFloquet Q lam ρ w ↔ hillMonodromy Q lam = ρ • 1 := by
  rw [← forall_isHillFloquet_iff hQ hper]
  exact ⟨fun h v hv ↦ hP.of_wronskian_ne_zero hQ h hW hv, fun h ↦ h w hw⟩

/-- **Solutions at a periodic or antiperiodic eigenvalue** (DLMF 28.29.11–28.29.12). Let
`ε = ±1` and let `P` be a nonzero Floquet solution with multiplier `ε`, which exists iff
`Δ(λ) = 2ε` (`TauCeti.exists_isHillFloquet_iff_mem_spectrum`). Then every solution satisfies
`w(x + π) = ε w(x) + c P(x)` for some constant `c`; for `w` independent of `P`, `c = 0` iff the
monodromy matrix is `ε • 1`
(`TauCeti.IsHillFloquet.isHillFloquet_iff_hillMonodromy_eq_smul_one`). -/
theorem IsHillFloquet.exists_add_pi_eq_mul_add (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {ε : ℂ} (hε : ε ^ 2 = 1) {P : ℝ → ℂ}
    (hP : IsHillFloquet Q lam ε P) (hP0 : P ≠ 0) (hw : IsHillSolution Q lam w) :
    ∃ c : ℂ, ∀ x, w (x + π) = ε * w x + c * P x := by
  have hspec := (mem_spectrum_hillMonodromy_iff hQ lam).1
    ((exists_isHillFloquet_iff_mem_spectrum hQ hper lam ε).1 ⟨P, hP, hP0⟩)
  have hinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by linear_combination hε)
  set u : ℝ → ℂ := fun x ↦ w (x + π) - ε * w x with hu_def
  have hu : IsHillFloquet Q lam ε u := hinv ▸ hw.isHillFloquet_add_pi_sub_mul hQ hper hspec
  by_cases hW : P 0 * deriv u 0 - deriv P 0 * u 0 = 0
  · obtain ⟨c, hc⟩ :=
      hP.isHillSolution.exists_eq_smul_of_wronskian_eq_zero hQ hu.isHillSolution hP0 hW
    refine ⟨c, fun x ↦ ?_⟩
    have hx := congrFun hc x
    simp only [hu_def, Pi.smul_apply, smul_eq_mul] at hx
    linear_combination hx
  · have hwF := hP.of_wronskian_ne_zero hQ hu hW hw
    have hu0 : u = 0 := funext fun x ↦ by simp [hu_def, hwF.add_pi x]
    exact absurd (by simp [hu0]) hW

end Floquet

section Even

variable (heven : ∀ x, Q (-x) = Q x)
include heven

private lemma hillWI_half_pi_relations (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (lam : ℂ) :
    hillWI Q lam (π / 2) = hillWI Q lam π * hillWI Q lam (π / 2)
        - deriv (hillWI Q lam) π * hillWII Q lam (π / 2) ∧
      deriv (hillWI Q lam) (π / 2) = -(hillWI Q lam π * deriv (hillWI Q lam) (π / 2))
        + deriv (hillWI Q lam) π * deriv (hillWII Q lam) (π / 2) ∧
      hillWII Q lam (π / 2) = hillWII Q lam π * hillWI Q lam (π / 2)
        - deriv (hillWII Q lam) π * hillWII Q lam (π / 2) ∧
      deriv (hillWII Q lam) (π / 2) = -(hillWII Q lam π * deriv (hillWI Q lam) (π / 2))
        + deriv (hillWII Q lam) π * deriv (hillWII Q lam) (π / 2) := by
  have hx : -(π / 2) + π = π / 2 := by ring
  have hI := (isHillSolution_hillWI Q lam).eq_add_of_periodic hQ hper (-(π / 2))
  have hI' := (isHillSolution_hillWI Q lam).deriv_eq_add_of_periodic hQ hper (-(π / 2))
  have hII := (isHillSolution_hillWII Q lam).eq_add_of_periodic hQ hper (-(π / 2))
  have hII' := (isHillSolution_hillWII Q lam).deriv_eq_add_of_periodic hQ hper (-(π / 2))
  rw [hx, hillWI_neg hQ heven, hillWII_neg hQ heven] at hI hII
  rw [hx, deriv_hillWI_neg hQ heven, deriv_hillWII_neg hQ heven] at hI' hII'
  exact ⟨by linear_combination hI, by linear_combination hI', by linear_combination hII,
    by linear_combination hII'⟩

/-- **Half-period identity** for an even `π`-periodic potential:
`w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)`. -/
theorem hillWI_pi_sub_one_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    hillWI Q lam π - 1 = 2 * deriv (hillWI Q lam) (π / 2) * hillWII Q lam (π / 2) := by
  obtain ⟨h1, h2, -, -⟩ := hillWI_half_pi_relations heven hQ hper lam
  linear_combination -deriv (hillWII Q lam) (π / 2) * h1 - hillWII Q lam (π / 2) * h2
    + (1 - hillWI Q lam π) * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity** for an even `π`-periodic potential:
`w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`. -/
theorem hillWI_pi_add_one_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    hillWI Q lam π + 1 = 2 * hillWI Q lam (π / 2) * deriv (hillWII Q lam) (π / 2) := by
  obtain ⟨h1, h2, -, -⟩ := hillWI_half_pi_relations heven hQ hper lam
  linear_combination -deriv (hillWII Q lam) (π / 2) * h1 - hillWII Q lam (π / 2) * h2
    - (hillWI Q lam π + 1) * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity** for an even `π`-periodic potential:
`w_I'(π) = 2 w_I(π/2) w_I'(π/2)`. -/
theorem deriv_hillWI_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    deriv (hillWI Q lam) π = 2 * hillWI Q lam (π / 2) * deriv (hillWI Q lam) (π / 2) := by
  obtain ⟨h1, h2, -, -⟩ := hillWI_half_pi_relations heven hQ hper lam
  linear_combination -deriv (hillWI Q lam) (π / 2) * h1 - hillWI Q lam (π / 2) * h2
    - deriv (hillWI Q lam) π * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity** for an even `π`-periodic potential:
`w_II(π) = 2 w_II(π/2) w_II'(π/2)`. -/
theorem hillWII_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    hillWII Q lam π = 2 * hillWII Q lam (π / 2) * deriv (hillWII Q lam) (π / 2) := by
  obtain ⟨-, -, h3, h4⟩ := hillWI_half_pi_relations heven hQ hper lam
  linear_combination -deriv (hillWII Q lam) (π / 2) * h3 - hillWII Q lam (π / 2) * h4
    - hillWII Q lam π * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- For an even `π`-periodic potential, `w_II'(π) = w_I(π)`. -/
theorem deriv_hillWII_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    deriv (hillWII Q lam) π = hillWI Q lam π := by
  obtain ⟨h1, h2, h3, h4⟩ := hillWI_half_pi_relations heven hQ hper lam
  linear_combination deriv (hillWII Q lam) (π / 2) * h1 + hillWII Q lam (π / 2) * h2
    - deriv (hillWI Q lam) (π / 2) * h3 - hillWI Q lam (π / 2) * h4
    + (hillWI Q lam π - deriv (hillWII Q lam) π) * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- For an even `π`-periodic potential, Hill's discriminant is `Δ(λ) = 2 w_I(π, λ)`. -/
theorem hillDiscriminant_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam : ℂ) :
    hillDiscriminant Q lam = 2 * hillWI Q lam π := by
  rw [hillDiscriminant_def, deriv_hillWII_pi_of_even heven hQ hper]
  ring

/-- **Floquet's theorem for an even potential** (DLMF 28.29.14). For a continuous, even,
`π`-periodic potential and `ν : ℂ`, Hill's equation has a nonzero solution with
`w(x + π) = e^{iπν} w(x)` iff `cos πν = w_I(π, λ)`. -/
theorem exists_hillFloquet_iff_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (lam ν : ℂ) :
    (∃ w, IsHillFloquet Q lam (exp (π * ν * I)) w ∧ w ≠ 0) ↔ cos (π * ν) = hillWI Q lam π := by
  rw [exists_hillFloquet_iff hQ hper, hillDiscriminant_of_even heven hQ hper]
  exact mul_right_inj' two_ne_zero

/-- For an even potential, the even and odd parts `w(0) w_I`, `w'(0) w_II` of a solution `w` with
`w(x + π) = ε w(x)`, `ε = ±1`, satisfy the same relation; so the `π`-periodic (`π`-antiperiodic)
solutions are spanned by those of `w_I`, `w_II` that are `π`-periodic (`π`-antiperiodic). -/
theorem IsHillFloquet.smul_hillWI_and_smul_hillWII_of_even (hQ : Continuous Q) {ε : ℂ}
    (hε : ε ^ 2 = 1) (hw : IsHillFloquet Q lam ε w) :
    IsHillFloquet Q lam ε (w 0 • hillWI Q lam) ∧
      IsHillFloquet Q lam ε (deriv w 0 • hillWII Q lam) := by
  have hs := hw.isHillSolution
  have hneg : IsHillFloquet Q lam ε (fun x ↦ w (-x)) := by
    refine ⟨hs.comp_neg_of_even heven, fun x ↦ ?_⟩
    have h := hw.add_pi (-(x + π))
    rw [show -(x + π) + π = -x by ring] at h
    linear_combination (-ε) * h - w (-(x + π)) * hε
  have hparts (x : ℝ) : w (-x) = w 0 * hillWI Q lam x - deriv w 0 * hillWII Q lam x := by
    rw [hs.eq_add hQ (-x), hillWI_neg hQ heven, hillWII_neg hQ heven]
    ring
  have he : w 0 • hillWI Q lam = (2⁻¹ : ℂ) • (w + fun x ↦ w (-x)) := by
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hparts x]
    linear_combination (-2⁻¹ : ℂ) * hs.eq_add hQ x
  have ho : deriv w 0 • hillWII Q lam = (2⁻¹ : ℂ) • (w - fun x ↦ w (-x)) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hparts x]
    linear_combination (-2⁻¹ : ℂ) * hs.eq_add hQ x
  exact ⟨he ▸ (hw.add hneg).smul _, ho ▸ (hw.sub hneg).smul _⟩

end Even

/-- For `Q = 0`, Hill's discriminant is `Δ(λ) = 2 cos π√λ`. -/
theorem hillDiscriminant_zero_potential (lam : ℂ) :
    hillDiscriminant 0 lam = 2 * cos (π * Complex.sqrt lam) := by
  rw [hillDiscriminant_of_even (fun _ ↦ rfl) continuous_zero (fun _ ↦ rfl),
    hillWI_zero_potential, mul_comm (Complex.sqrt lam)]

end TauCeti
