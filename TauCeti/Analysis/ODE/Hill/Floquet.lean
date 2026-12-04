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
public import TauCeti.Algebra.Ring.Periodic
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Monodromy and Floquet theory for Hill's equation

Let `Q : ℝ → ℝ` be continuous and `π`-periodic and `λ : ℂ`. This file studies the solutions of
Hill's equation `w'' + (λ + Q(x)) w = 0` (`TauCeti.IsHillSolution`) under the shift `x ↦ x + π`,
in terms of the monodromy matrix

  `M(λ) = [[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]`

(`TauCeti.hillMonodromy`) and its trace, the discriminant `Δ(λ) = w_I(π) + w_II'(π)`
(`TauCeti.hillDiscriminant`).

## Main results

* `TauCeti.det_hillMonodromy`, `TauCeti.charpoly_hillMonodromy`: `det M = 1`, so the
  characteristic polynomial of `M` is `μ² - Δ μ + 1`, whose roots are the eigenvalues of `M`
  (`TauCeti.mem_spectrum_hillMonodromy_iff`); `TauCeti.trace_hillMonodromy_sq`: the trace
  of `M²` is `Δ² - 2`; `TauCeti.differentiable_hillDiscriminant`: `Δ` is entire.
* `TauCeti.IsHillSolution.hillMonodromy_mulVec`: `M` maps the Cauchy data of a solution at `0` to
  its Cauchy data at `π`.
* `TauCeti.exists_hillSolution_forall_add_pi_eq_mul_iff`: a nontrivial solution with
  `w(x + π) = ρ w(x)` exists iff `ρ² - Δ ρ + 1 = 0`; `TauCeti.exists_hillFloquet_iff` (Floquet's
  theorem, DLMF 28.29.7–28.29.9): a nontrivial solution with `w(x + π) = e^{iπν} w(x)` exists iff
  `2 cos πν = Δ(λ)`.
* `Function.exists_periodic_of_forall_add_eq_cexp_mul`: such a Floquet solution is `e^{iνx} P(x)`
  with `P` `π`-periodic (DLMF 28.29.10), and conversely
  (`Function.forall_add_eq_cexp_mul_iff_exists_periodic`).
* `TauCeti.exists_hillFloquet_pair`: for `ν ∉ ℤ` with `2 cos πν = Δ(λ)` the Floquet solutions for
  `ν` and `-ν` have nonzero Wronskian, so they form a fundamental pair
  (`TauCeti.IsHillSolution.exists_eq_smul_add_smul`).
* `TauCeti.exists_hillSolution_add_pi_eq_mul_add_of_discriminant_eq`: for `Δ(λ) = 2s` with
  `s = ±1` there is a nontrivial solution `P` with `P(x + π) = s P(x)`, and every solution has
  `w(x + π) = s w(x) + c P(x)` (DLMF 28.29.11), for any such `P`
  (`TauCeti.IsHillSolution.exists_add_pi_eq_mul_add`); `TauCeti.eq_zero_iff_hillMonodromy_eq_smul`:
  for `w` independent of `P`, `c = 0` iff `M = s I` (DLMF 28.29.12), and
  `TauCeti.forall_hillSolution_add_pi_eq_mul_iff`: all solutions have multiplier `s` iff
  `M = s I`. For any multiplier `ρ`, a solution independent of one with multiplier `ρ` has
  multiplier `ρ` iff `M = ρ I`
  (`TauCeti.IsHillSolution.forall_add_pi_eq_mul_iff_hillMonodromy_eq_smul`).
* `TauCeti.IsHillSolution.periodic_of_periodic`: if some solution has period `nπ` but not
  period `2π` (for instance least period `nπ` with `n ≥ 3`), every solution has period `nπ`.
* `TauCeti.IsHillSolution.add_pi_add_sub_pi` (DLMF 28.29.13):
  `w(x + π) + w(x - π) = Δ(λ) w(x)`; `TauCeti.IsHillSolution.floquet_or`: a nontrivial solution
  is a Floquet solution for `ν`, or `w(x + π) - e^{iπν} w(x)` is one for `-ν`.
* For an even potential: `TauCeti.deriv_hillWII_pi_of_even`, `TauCeti.hillDiscriminant_of_even`
  and `TauCeti.exists_hillFloquet_iff_of_even` (DLMF 28.29.14: `w_I(π) = w_II'(π)`, so the
  characteristic equation is `cos πν = w_I(π)`), and `TauCeti.hillWI_add_eq_mul_of_even`,
  `TauCeti.hillWII_add_eq_mul_of_even`: the solutions with multiplier `±1` are spanned by those
  of `w_I`, `w_II` that have this multiplier; the half-period identities
  `w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)`, `w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`,
  `w_I'(π) = 2 w_I(π/2) w_I'(π/2)` and `w_II(π) = 2 w_II(π/2) w_II'(π/2)`
  (`TauCeti.hillWI_pi_sub_one_of_even`, `TauCeti.hillWI_pi_add_one_of_even`,
  `TauCeti.deriv_hillWI_pi_of_even`, `TauCeti.hillWII_pi_of_even`).
* `TauCeti.hillDiscriminant_zero_potential`: for `Q = 0`, `Δ(λ) = 2 cos π√λ`.

The parity of `w_I`, `w_II` for an even potential is `TauCeti.hillWI_neg`, `TauCeti.hillWII_neg`;
that of their derivatives is `TauCeti.deriv_hillWI_neg`, `TauCeti.deriv_hillWII_neg`.

The Floquet theory is adapted from `DLMF/Mathieu/Hill/Floquet/Solutions.lean` of the lean-DLMF
project, <https://github.com/bjbraams/lean-DLMF>, which treats a complex potential.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §19.4, pp. 412–413.
* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, §2.6, pp. 66–68.
* V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §26.A.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Complex Matrix Polynomial
open scoped Real

namespace TauCeti

/-! ### The monodromy matrix and the discriminant -/

section Monodromy

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- The monodromy matrix `M(λ) = [[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]` of Hill's equation
(DLMF 28.29.8). For continuous `Q` it maps the Cauchy data of a solution at `0` to its Cauchy
data at `π` (`TauCeti.IsHillSolution.hillMonodromy_mulVec`). -/
noncomputable def hillMonodromy (Q : ℝ → ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![hillWI Q lam π, hillWII Q lam π; deriv (hillWI Q lam) π, deriv (hillWII Q lam) π]

/-- Definition of `TauCeti.hillMonodromy`. -/
theorem hillMonodromy_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillMonodromy Q lam =
      !![hillWI Q lam π, hillWII Q lam π; deriv (hillWI Q lam) π, deriv (hillWII Q lam) π] :=
  (rfl)

/-- The discriminant `Δ(λ) = w_I(π, λ) + w_II'(π, λ)` of Hill's equation (DLMF 28.29.15), the
trace of the monodromy matrix. -/
noncomputable def hillDiscriminant (Q : ℝ → ℝ) (lam : ℂ) : ℂ :=
  hillWI Q lam π + deriv (hillWII Q lam) π

/-- Definition of `TauCeti.hillDiscriminant`. -/
theorem hillDiscriminant_def (Q : ℝ → ℝ) (lam : ℂ) :
    hillDiscriminant Q lam = hillWI Q lam π + deriv (hillWII Q lam) π :=
  (rfl)

/-- The trace of the monodromy matrix is the discriminant. -/
@[simp]
theorem trace_hillMonodromy (Q : ℝ → ℝ) (lam : ℂ) :
    (hillMonodromy Q lam).trace = hillDiscriminant Q lam :=
  trace_fin_two_of _ _ _ _

/-- The monodromy matrix maps the Cauchy data `(w(0), w'(0))` of a Hill solution to its Cauchy
data `(w(π), w'(π))`; no periodicity of `Q` is needed. -/
theorem IsHillSolution.hillMonodromy_mulVec (hQ : Continuous Q) (hw : IsHillSolution Q lam w) :
    hillMonodromy Q lam *ᵥ ![w 0, deriv w 0] = ![w π, deriv w π] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, hillMonodromy, Fin.sum_univ_two,
      hw.eq_add hQ π, hw.deriv_eq_add hQ π] <;> ring

/-- `det (M(λ) - μ I) = μ² - Δ(λ) μ + 1`. -/
theorem det_hillMonodromy_sub_smul (hQ : Continuous Q) (lam μ : ℂ) :
    (hillMonodromy Q lam - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      μ ^ 2 - hillDiscriminant Q lam * μ + 1 := by
  rw [det_fin_two]
  simp [hillMonodromy, hillDiscriminant]
  linear_combination hillWI_mul_deriv_hillWII_sub hQ lam π

/-- **Liouville's theorem for the monodromy matrix.** `det M(λ) = 1`, the Wronskian of
`w_I`, `w_II`. -/
@[simp]
theorem det_hillMonodromy (hQ : Continuous Q) (lam : ℂ) : (hillMonodromy Q lam).det = 1 := by
  simpa using det_hillMonodromy_sub_smul hQ lam 0

/-- The characteristic polynomial of the monodromy matrix is `X² - Δ(λ) X + 1`, so its
eigenvalues are the roots of `μ² - Δ(λ) μ + 1`. -/
theorem charpoly_hillMonodromy (hQ : Continuous Q) (lam : ℂ) :
    (hillMonodromy Q lam).charpoly = X ^ 2 - C (hillDiscriminant Q lam) * X + 1 := by
  rw [charpoly_fin_two, trace_hillMonodromy, det_hillMonodromy hQ, map_one]

/-- The eigenvalues of the monodromy matrix are the roots of `μ² - Δ(λ) μ + 1`. -/
theorem mem_spectrum_hillMonodromy_iff (hQ : Continuous Q) (lam : ℂ) {μ : ℂ} :
    μ ∈ spectrum ℂ (hillMonodromy Q lam) ↔ μ ^ 2 - hillDiscriminant Q lam * μ + 1 = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_hillMonodromy hQ, IsRoot.def]
  simp

/-- The trace of `M(λ)²` is `Δ(λ)² - 2`. -/
theorem trace_hillMonodromy_sq (hQ : Continuous Q) (lam : ℂ) :
    (hillMonodromy Q lam ^ 2).trace = hillDiscriminant Q lam ^ 2 - 2 := by
  rw [sq, trace_fin_two]
  simp [hillMonodromy, hillDiscriminant, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-2) * hillWI_mul_deriv_hillWII_sub hQ lam π

/-- For continuous `Q`, the discriminant `λ ↦ Δ(λ)` is entire. -/
theorem differentiable_hillDiscriminant (hQ : Continuous Q) :
    Differentiable ℂ (hillDiscriminant Q) :=
  (differentiable_hillWI hQ π).add (differentiable_deriv_hillWII hQ π)

end Monodromy

/-! ### Floquet's theorem -/

section Floquet

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- For a `π`-periodic potential, a solution satisfies `w(x + π) = ρ w(x)` iff its Cauchy data
at `0` satisfy the eigenvector equation for the monodromy matrix and `ρ`. These data form an
eigenvector when the solution is nonzero. -/
theorem IsHillSolution.forall_add_pi_eq_mul_iff_mulVec (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hw : IsHillSolution Q lam w) (ρ : ℂ) :
    (∀ x, w (x + π) = ρ * w x) ↔
      hillMonodromy Q lam *ᵥ ![w 0, deriv w 0] = ρ • ![w 0, deriv w 0] := by
  rw [hw.forall_add_eq_mul_iff hQ hper, hw.hillMonodromy_mulVec hQ]
  simp [Matrix.smul_cons]

/-- **Multipliers of Hill's equation.** For a continuous `π`-periodic potential, there is a
nontrivial solution with `w(x + π) = ρ w(x)` iff `ρ² - Δ(λ) ρ + 1 = 0`. -/
theorem exists_hillSolution_forall_add_pi_eq_mul_iff (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (lam ρ : ℂ) :
    (∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ ∀ x, w (x + π) = ρ * w x) ↔
      ρ ^ 2 - hillDiscriminant Q lam * ρ + 1 = 0 := by
  rw [← det_hillMonodromy_sub_smul hQ, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hw0, hm⟩
    refine ⟨![w 0, deriv w 0], fun h ↦ hw0 ((hw.eq_zero_iff hQ).2 ?_), ?_⟩
    · simpa using h
    · rw [sub_mulVec, (hw.forall_add_pi_eq_mul_iff_mulVec hQ hper ρ).1 hm, smul_mulVec,
        one_mulVec, sub_self]
  · rintro ⟨d, hd0, hd⟩
    have hs := ((isHillSolution_hillWI Q lam).smul (d 0)).add
      ((isHillSolution_hillWII Q lam).smul (d 1))
    have hdata : ![(d 0 • hillWI Q lam + d 1 • hillWII Q lam) 0,
        deriv (d 0 • hillWI Q lam + d 1 • hillWII Q lam) 0] = d := by
      ext i
      fin_cases i <;> simp [hillWI_zero hQ, deriv_smul_hillWI_add_smul_hillWII_zero hQ]
    refine ⟨_, hs, fun h ↦ hd0 ?_, (hs.forall_add_pi_eq_mul_iff_mulVec hQ hper ρ).2 ?_⟩
    · rw [← hdata, h]
      simp
    · rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hd
      rwa [hdata]

/-- **Floquet's theorem** (DLMF 28.29.7–28.29.9). For a continuous `π`-periodic potential and
`ν : ℂ`, Hill's equation has a nontrivial solution with `w(x + π) = e^{iπν} w(x)` iff
`2 cos πν = Δ(λ)`. -/
theorem exists_hillFloquet_iff (hQ : Continuous Q) (hper : Function.Periodic Q π) (lam ν : ℂ) :
    (∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ ∀ x, w (x + π) = cexp (π * I * ν) * w x) ↔
      2 * Complex.cos (π * ν) = hillDiscriminant Q lam := by
  rw [exists_hillSolution_forall_add_pi_eq_mul_iff hQ hper]
  have h2 : 2 * Complex.cos (π * ν) = cexp (π * I * ν) + (cexp (π * I * ν))⁻¹ := by
    simpa [Complex.exp_neg, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.two_cos (x := π * ν))
  rw [h2]
  have hρ : cexp (π * I * ν) ≠ 0 := Complex.exp_ne_zero _
  constructor <;> intro h
  · field_simp
    linear_combination h
  · field_simp at h
    linear_combination h

/-- **Fundamental pair of Floquet solutions.** For a continuous `π`-periodic potential and
`ν ∉ ℤ` with `2 cos πν = Δ(λ)`, there are solutions `w₁`, `w₂` with `w₁(x + π) = e^{iπν} w₁(x)`
and `w₂(x + π) = e^{-iπν} w₂(x)` whose Wronskian is nonzero; so every solution is a linear
combination of them (`TauCeti.IsHillSolution.exists_eq_smul_add_smul`). -/
theorem exists_hillFloquet_pair (hQ : Continuous Q) (hper : Function.Periodic Q π) {ν : ℂ}
    (hν : ∀ n : ℤ, ν ≠ n) (hc : 2 * Complex.cos (π * ν) = hillDiscriminant Q lam) :
    ∃ w₁ w₂ : ℝ → ℂ, IsHillSolution Q lam w₁ ∧ IsHillSolution Q lam w₂ ∧
      (∀ x, w₁ (x + π) = cexp (π * I * ν) * w₁ x) ∧
      (∀ x, w₂ (x + π) = cexp (π * I * -ν) * w₂ x) ∧
      w₁ 0 * deriv w₂ 0 - deriv w₁ 0 * w₂ 0 ≠ 0 := by
  obtain ⟨w₁, hw₁, hw₁0, hm₁⟩ := (exists_hillFloquet_iff hQ hper lam ν).2 hc
  obtain ⟨w₂, hw₂, hw₂0, hm₂⟩ := (exists_hillFloquet_iff hQ hper lam (-ν)).2
    (by rw [mul_neg, Complex.cos_neg, hc])
  exact ⟨w₁, w₂, hw₁, hw₂, hm₁, hm₂, hw₁.wronskian_ne_zero_of_ne hQ hw₂ hw₁0 hw₂0
    (by
      simpa [mul_neg] using Complex.exp_ne_exp_neg (z := π * I * ν) (fun n hn ↦
        hν n (mul_left_cancel₀
          (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
          (hn.trans (mul_comm _ _))))) hm₁ hm₂⟩

end Floquet

/-! ### The two-step relation -/

section TwoStep

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- **Two-step relation.** For a continuous `π`-periodic potential every solution satisfies
`w(x + 2π) = Δ(λ) w(x + π) - w(x)` (the Cayley–Hamilton theorem for the monodromy matrix). -/
theorem IsHillSolution.add_pi_add_pi (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    w (x + π + π) = hillDiscriminant Q lam * w (x + π) - w x := by
  have hv := hw.comp_add_of_periodic hper
  rw [hv.eq_add_of_periodic hQ hper x, deriv_comp_add_const, hw.eq_add_of_periodic hQ hper x,
    hw.eq_add_of_periodic hQ hper π, hw.deriv_eq_add_of_periodic hQ hper π,
    hw.eq_add hQ π, hw.deriv_eq_add hQ π, hillDiscriminant, hw.eq_add hQ x]
  linear_combination (-(w 0 * hillWI Q lam x) - deriv w 0 * hillWII Q lam x) *
    hillWI_mul_deriv_hillWII_sub hQ lam π

/-- DLMF 28.29.13: for a continuous `π`-periodic potential every solution satisfies
`w(x + π) + w(x - π) = Δ(λ) w(x)`. -/
theorem IsHillSolution.add_pi_add_sub_pi (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    w (x + π) + w (x - π) = hillDiscriminant Q lam * w x := by
  have h := hw.add_pi_add_pi hQ hper (x - π)
  rw [sub_add_cancel] at h
  linear_combination h

/-- DLMF §28.29(ii), after 28.29.13. For a continuous `π`-periodic potential and
`2 cos πν = Δ(λ)`, every solution `w` either satisfies `w(x + π) = e^{iπν} w(x)`, or
`v(x) = w(x + π) - e^{iπν} w(x)` is a nontrivial solution with `v(x + π) = e^{-iπν} v(x)`. -/
theorem IsHillSolution.floquet_or (hQ : Continuous Q) (hper : Function.Periodic Q π) {ν : ℂ}
    (hc : 2 * Complex.cos (π * ν) = hillDiscriminant Q lam) (hw : IsHillSolution Q lam w) :
    (∀ x, w (x + π) = cexp (π * I * ν) * w x) ∨
      (IsHillSolution Q lam (fun x ↦ w (x + π) - cexp (π * I * ν) * w x) ∧
        (fun x ↦ w (x + π) - cexp (π * I * ν) * w x) ≠ 0 ∧
        ∀ x, w (x + π + π) - cexp (π * I * ν) * w (x + π) =
          cexp (π * I * -ν) * (w (x + π) - cexp (π * I * ν) * w x)) := by
  by_cases hv : ∀ x, w (x + π) - cexp (π * I * ν) * w x = 0
  · exact Or.inl fun x ↦ sub_eq_zero.1 (hv x)
  refine Or.inr ⟨(hw.comp_add_of_periodic hper).sub (hw.smul _), fun h ↦ hv fun x ↦ ?_,
    fun x ↦ ?_⟩
  · exact congrFun h x
  · have h2 : 2 * Complex.cos (π * ν) = cexp (π * I * ν) + cexp (π * I * -ν) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (Complex.two_cos (x := π * ν))
    have hρ : cexp (π * I * ν) * cexp (π * I * -ν) = 1 := by
      simp [mul_neg, Complex.exp_neg]
    rw [hw.add_pi_add_pi hQ hper, ← hc, h2]
    linear_combination w x * hρ

end TwoStep

/-! ### The exceptional multipliers `±1` -/

section Coexistence

variable {Q : ℝ → ℝ} {lam : ℂ} {w P : ℝ → ℂ}

/-- If every solution satisfies `w(x + π) = s w(x)`, the monodromy matrix is `s I`; no
periodicity of `Q` is needed. -/
theorem hillMonodromy_eq_smul_of_forall (hQ : Continuous Q) {s : ℂ}
    (h : ∀ w, IsHillSolution Q lam w → ∀ x, w (x + π) = s * w x) :
    hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI := h _ (isHillSolution_hillWI Q lam)
  have hII := h _ (isHillSolution_hillWII Q lam)
  have hI' := Function.deriv_add_eq_mul_of_forall_add_eq_mul hI 0
  have hII' := Function.deriv_add_eq_mul_of_forall_add_eq_mul hII 0
  simp only [zero_add, deriv_hillWI_zero, deriv_hillWII_zero hQ] at hI' hII'
  have hI0 := hI 0
  have hII0 := hII 0
  simp only [zero_add, hillWI_zero hQ, hillWII_zero] at hI0 hII0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hillMonodromy, hI0, hII0, hI', hII']

/-- For a continuous `π`-periodic potential, every solution satisfies `w(x + π) = s w(x)` iff the
monodromy matrix is `s I`. -/
theorem forall_hillSolution_add_pi_eq_mul_iff (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (s : ℂ) :
    (∀ w, IsHillSolution Q lam w → ∀ x, w (x + π) = s * w x) ↔
      hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨hillMonodromy_eq_smul_of_forall hQ, fun hM w hw ↦ ?_⟩
  rw [hw.forall_add_pi_eq_mul_iff_mulVec hQ hper, hM, smul_mulVec, one_mulVec]

/-- **A second solution with the same multiplier.** For a `π`-periodic potential, let `P` be a
solution with `P(x + π) = ρ P(x)` and `w` a solution independent of `P` (nonzero Wronskian, which
forces `Q` to be continuous). Then `w(x + π) = ρ w(x)` iff the monodromy matrix is `ρ I`. -/
theorem IsHillSolution.forall_add_pi_eq_mul_iff_hillMonodromy_eq_smul
    (hper : Function.Periodic Q π) {ρ : ℂ} (hP : IsHillSolution Q lam P)
    (hPm : ∀ x, P (x + π) = ρ * P x) (hw : IsHillSolution Q lam w)
    (hW : P 0 * deriv w 0 - deriv P 0 * w 0 ≠ 0) :
    (∀ x, w (x + π) = ρ * w x) ↔
      hillMonodromy Q lam = ρ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← forall_hillSolution_add_pi_eq_mul_iff (hP.continuous_of_wronskian_ne_zero hw hW) hper]
  exact ⟨fun h v hv ↦ hP.forall_add_eq_mul_of_wronskian_ne_zero hw hW hPm h hv, fun h ↦ h w hw⟩

/-- **Solutions at a periodic or antiperiodic eigenvalue** (DLMF 28.29.11). For a continuous
`π`-periodic potential, `s = ±1` and any nontrivial solution `P` with `P(x + π) = s P(x)`, every
solution satisfies `w(x + π) = s w(x) + c P(x)` for some constant `c`. -/
theorem IsHillSolution.exists_add_pi_eq_mul_add (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hw : IsHillSolution Q lam w) {s : ℂ} (hs : s ^ 2 = 1)
    (hP : IsHillSolution Q lam P) (hP0 : P ≠ 0) (hPm : ∀ x, P (x + π) = s * P x) :
    ∃ c : ℂ, ∀ x, w (x + π) = s * w x + c * P x := by
  have hρ := (exists_hillSolution_forall_add_pi_eq_mul_iff hQ hper lam s).1 ⟨P, hP, hP0, hPm⟩
  have hΔ : hillDiscriminant Q lam = 2 * s := by
    linear_combination (s - hillDiscriminant Q lam) * hs - s * hρ
  by_cases hM : hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · exact ⟨0, fun x ↦ by
      rw [(forall_hillSolution_add_pi_eq_mul_iff hQ hper s).2 hM w hw, zero_mul, add_zero]⟩
  have hv : IsHillSolution Q lam (fun x ↦ w (x + π) - s * w x) :=
    (hw.comp_add_of_periodic hper).sub (hw.smul s)
  have hvm : ∀ x, w (x + π + π) - s * w (x + π) = s * (w (x + π) - s * w x) := fun x ↦ by
    rw [hw.add_pi_add_pi hQ hper, hΔ]
    linear_combination w x * hs
  by_cases hW : P 0 * deriv (fun x ↦ w (x + π) - s * w x) 0 -
      deriv P 0 * (w (0 + π) - s * w 0) = 0
  · obtain ⟨k, hk⟩ := hP.exists_eq_smul_of_wronskian_eq_zero hQ hv hP0 hW
    refine ⟨k, fun x ↦ ?_⟩
    have := congrFun hk x
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  · exact absurd ((forall_hillSolution_add_pi_eq_mul_iff hQ hper s).1
      fun v hv' ↦ hP.forall_add_eq_mul_of_wronskian_ne_zero hv hW hPm hvm hv') hM

/-- **The exceptional exponents `ν = 0, 1`** (DLMF 28.29.11). For a continuous `π`-periodic
potential and `Δ(λ) = 2s` with `s = ±1`, there is a nontrivial solution `P` with
`P(x + π) = s P(x)`, and every solution satisfies `w(x + π) = s w(x) + c P(x)` for some
constant `c` (with `c = 0` when `w` is a multiple of `P`). -/
theorem exists_hillSolution_add_pi_eq_mul_add_of_discriminant_eq (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {s : ℂ} (hs : s ^ 2 = 1)
    (hΔ : hillDiscriminant Q lam = 2 * s) :
    ∃ P, IsHillSolution Q lam P ∧ P ≠ 0 ∧ (∀ x, P (x + π) = s * P x) ∧
      ∀ w, IsHillSolution Q lam w → ∃ c : ℂ, ∀ x, w (x + π) = s * w x + c * P x := by
  obtain ⟨P, hP, hP0, hPm⟩ := (exists_hillSolution_forall_add_pi_eq_mul_iff hQ hper lam s).2
    (by rw [hΔ]; linear_combination -hs)
  exact ⟨P, hP, hP0, hPm, fun w hw ↦ hw.exists_add_pi_eq_mul_add hQ hper hs hP hP0 hPm⟩

/-- **Coexistence** (DLMF 28.29.12). For any potential, let `P` be a solution with
`P(x + π) = s P(x)` and `w` a solution independent of `P` (nonzero Wronskian, which forces `Q` to
be continuous) with `w(x + π) = s w(x) + c P(x)`. Then `c = 0` iff the monodromy matrix is
`s I`. -/
theorem eq_zero_iff_hillMonodromy_eq_smul {s c : ℂ} (hP : IsHillSolution Q lam P)
    (hPm : ∀ x, P (x + π) = s * P x) (hw : IsHillSolution Q lam w)
    (hW : P 0 * deriv w 0 - deriv P 0 * w 0 ≠ 0) (hc : ∀ x, w (x + π) = s * w x + c * P x) :
    c = 0 ↔ hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hQ := hP.continuous_of_wronskian_ne_zero hw hW
  refine ⟨fun h ↦ hillMonodromy_eq_smul_of_forall hQ fun v hv ↦
    hP.forall_add_eq_mul_of_wronskian_ne_zero hw hW hPm (fun x ↦ by rw [hc, h, zero_mul,
      add_zero]) hv, fun h ↦ ?_⟩
  have hd := hw.hillMonodromy_mulVec hQ
  rw [h, smul_mulVec, one_mulVec] at hd
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  have hc' : deriv w (0 + π) = s * deriv w 0 + c * deriv P 0 := by
    have := congrArg (fun f ↦ deriv f 0) (funext hc)
    have hd' : HasDerivAt (fun x ↦ s * w x + c * P x) (s * deriv w 0 + c * deriv P 0) 0 :=
      ((hw.hasDerivAt 0).const_mul s).add ((hP.hasDerivAt 0).const_mul c)
    simp only [deriv_comp_add_const] at this
    rw [this, hd'.deriv]
  simp only [Matrix.smul_cons, smul_eq_mul, cons_val_zero, cons_val_one, Matrix.smul_empty]
    at h0 h1
  rw [zero_add, ← h1, left_eq_add] at hc'
  have hc0 := hc 0
  rw [zero_add, ← h0, left_eq_add] at hc0
  by_contra hc0'
  exact hW (by
    rw [(mul_eq_zero.1 hc0).resolve_left hc0', (mul_eq_zero.1 hc').resolve_left hc0']
    ring)

end Coexistence

/-! ### Periodic solutions of period `nπ` -/

section Periodic

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- The case of distinct multipliers `ρ ≠ σ` in `TauCeti.IsHillSolution.periodic_of_periodic`. -/
private lemma periodic_of_periodic_of_ne (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) (hw0 : w ≠ 0) {n : ℕ} (hwn : Function.Periodic w (n * π))
    {ρ σ : ℂ} (hρσ : ρ ≠ σ) (hρσ1 : ρ * σ = 1)
    (hρ : ρ ^ 2 - hillDiscriminant Q lam * ρ + 1 = 0)
    (hσ : σ ^ 2 - hillDiscriminant Q lam * σ + 1 = 0) {v : ℝ → ℂ}
    (hv : IsHillSolution Q lam v) : Function.Periodic v (n * π) := by
  obtain ⟨w₁, hw₁, hw₁0, m₁⟩ := (exists_hillSolution_forall_add_pi_eq_mul_iff hQ hper lam ρ).2 hρ
  obtain ⟨w₂, hw₂, hw₂0, m₂⟩ := (exists_hillSolution_forall_add_pi_eq_mul_iff hQ hper lam σ).2 hσ
  have hW := hw₁.wronskian_ne_zero_of_ne hQ hw₂ hw₁0 hw₂0 hρσ m₁ m₂
  obtain ⟨a, b, rfl⟩ := hw₁.exists_eq_smul_add_smul hw₂ hW hw
  have E : ∀ x, a * (ρ ^ n - 1) * w₁ x + b * (σ ^ n - 1) * w₂ x = 0 := fun x ↦ by
    have h := hwn x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← nsmul_eq_mul,
      Function.apply_add_nsmul_eq_pow_mul m₁, Function.apply_add_nsmul_eq_pow_mul m₂] at h
    linear_combination h
  have E' : ∀ x, a * (ρ ^ n - 1) * ρ * w₁ x + b * (σ ^ n - 1) * σ * w₂ x = 0 := fun x ↦ by
    have h := E (x + π)
    rw [m₁, m₂] at h
    linear_combination h
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hw₁0
  obtain ⟨x₂, hx₂⟩ := Function.ne_iff.1 hw₂0
  have k₁ : a * (ρ ^ n - 1) * (ρ - σ) * w₁ x₁ = 0 := by
    linear_combination E' x₁ - σ * E x₁
  have k₂ : b * (σ ^ n - 1) * (σ - ρ) * w₂ x₂ = 0 := by
    linear_combination E' x₂ - ρ * E x₂
  simp only [Pi.zero_apply] at hx₁ hx₂
  simp only [mul_eq_zero, sub_eq_zero, hρσ, hρσ.symm, hx₁, hx₂, or_false] at k₁ k₂
  have hn : ρ ^ n * σ ^ n = 1 := by rw [← mul_pow, hρσ1, one_pow]
  have hboth : ρ ^ n = 1 ∧ σ ^ n = 1 := by
    rcases k₁ with ha | hρn
    · rcases k₂ with hb | hσn
      · exact (hw0 (by simp [ha, hb])).elim
      · exact ⟨by simpa [hσn] using hn, hσn⟩
    · exact ⟨hρn, by simpa [hρn] using hn⟩
  intro x
  obtain ⟨c, d, rfl⟩ := hw₁.exists_eq_smul_add_smul hw₂ hW hv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← nsmul_eq_mul,
    Function.apply_add_nsmul_eq_pow_mul m₁, Function.apply_add_nsmul_eq_pow_mul m₂,
    hboth.1, hboth.2, one_mul]

/-- The case of a double multiplier `s = ±1` in `TauCeti.IsHillSolution.periodic_of_periodic`:
it does not occur. -/
private lemma not_periodic_of_discriminant_eq (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hw : IsHillSolution Q lam w) (n : ℕ)
    (hwn : Function.Periodic w ((n + 1 : ℕ) * π)) (hw2 : ¬ Function.Periodic w (2 * π)) {s : ℂ}
    (hs : s ^ 2 = 1) (hΔ : hillDiscriminant Q lam = 2 * s) : False := by
  obtain ⟨P, -, hP0, hPm, hall⟩ :=
    exists_hillSolution_add_pi_eq_mul_add_of_discriminant_eq hQ hper hs hΔ
  obtain ⟨c, hc⟩ := hall w hw
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  by_cases hc0 : c = 0
  · apply hw2
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
      Function.periodic_two_nsmul_of_forall_add_eq_mul (u := w) (T := π) hs
        (fun x ↦ by simp [hc, hc0])
  have hit (x : ℝ) : w (x + (n + 1 : ℕ) * π) =
      s ^ (n + 1) * w x + (n + 1 : ℕ) * s ^ n * c * P x := by
    simpa only [nsmul_eq_mul] using
      Function.apply_add_succ_nsmul_eq_pow_mul_add hPm hc n x
  by_cases hsn : s ^ (n + 1) = 1
  · refine hP0 (funext fun x ↦ ?_)
    have h := hit x
    rw [hwn x, hsn] at h
    have : ((n + 1 : ℕ) * s ^ n * c) * P x = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero (by exact_mod_cast
      n.succ_ne_zero) (pow_ne_zero n hs0)) hc0)
  · have h1 : 1 - s ^ (n + 1) ≠ 0 := sub_ne_zero.2 (Ne.symm hsn)
    have hκ : ∀ x, w x = ((n + 1 : ℕ) * s ^ n * c / (1 - s ^ (n + 1))) * P x := fun x ↦ by
      have h := hit x
      rw [hwn x] at h
      field_simp
      linear_combination h
    apply hw2
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
      Function.periodic_two_nsmul_of_forall_add_eq_mul (u := w) (T := π) hs
        (fun x ↦ by rw [hκ, hκ, hPm]; ring)

/-- **Periodic solutions of period `nπ`** (DLMF §28.29(ii)). For a continuous `π`-periodic
potential, if some solution has period `nπ` but not period `2π` (for instance, least period `nπ`
with `n ≥ 3`), then every solution has period `nπ`. -/
theorem IsHillSolution.periodic_of_periodic (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hw : IsHillSolution Q lam w) {n : ℕ} (hwn : Function.Periodic w (n * π))
    (hw2 : ¬ Function.Periodic w (2 * π)) {v : ℝ → ℂ} (hv : IsHillSolution Q lam v) :
    Function.Periodic v (n * π) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw2 fun _ ↦ rfl
  obtain ⟨z, hz⟩ := Complex.cos_surjective (hillDiscriminant Q lam / 2)
  have hsum : cexp (z * I) + cexp (-z * I) = hillDiscriminant Q lam := by
    rw [← Complex.two_cos, hz]
    ring
  have hprod : cexp (z * I) * cexp (-z * I) = 1 := by
    simp [neg_mul, Complex.exp_neg]
  by_cases hρσ : cexp (z * I) = cexp (-z * I)
  · rcases n with _ | n
    · simp [Function.Periodic]
    · refine (not_periodic_of_discriminant_eq hQ hper hw n hwn hw2 (s := cexp (z * I)) ?_ ?_).elim
      · simpa only [sq, ← hρσ] using hprod
      · rw [← hsum, ← hρσ]
        ring
  · exact periodic_of_periodic_of_ne hQ hper hw hw0 hwn hρσ hprod
      (by rw [← hsum]; linear_combination -hprod) (by rw [← hsum]; linear_combination -hprod) hv

end Periodic

/-! ### Even potentials -/

section Even

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- DLMF 28.29.14: for a continuous, even, `π`-periodic potential, `w_II'(π, λ) = w_I(π, λ)`. -/
theorem deriv_hillWII_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) : deriv (hillWII Q lam) π = hillWI Q lam π := by
  have hW := hillWI_mul_deriv_hillWII_sub hQ lam π
  have h1 := hillWI_add_of_periodic hQ hper lam (-π)
  have h2 := hillWII_add_of_periodic hQ hper lam (-π)
  rw [neg_add_cancel, hillWI_neg hQ heven, hillWII_neg hQ heven, hillWI_zero hQ] at h1
  rw [neg_add_cancel, hillWI_neg hQ heven, hillWII_neg hQ heven, hillWII_zero] at h2
  set a := hillWI Q lam π
  set b := hillWII Q lam π
  set c := deriv (hillWI Q lam) π
  set d := deriv (hillWII Q lam) π
  have ha : a * (a - d) = 0 := by linear_combination -h1 - hW
  have hb : b * (a - d) = 0 := by linear_combination -h2
  by_contra had
  have had' : a - d ≠ 0 := fun h ↦ had (by linear_combination -h)
  rw [(mul_eq_zero.1 ha).resolve_right had', (mul_eq_zero.1 hb).resolve_right had'] at hW
  simp at hW

/-- DLMF 28.29.14: for a continuous, even, `π`-periodic potential, `Δ(λ) = 2 w_I(π, λ)`. -/
theorem hillDiscriminant_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) : hillDiscriminant Q lam = 2 * hillWI Q lam π := by
  rw [hillDiscriminant, deriv_hillWII_pi_of_even hQ hper heven]
  ring

/-- **Floquet's theorem for an even potential** (DLMF 28.29.14). For a continuous, even,
`π`-periodic potential, there is a nontrivial solution with `w(x + π) = e^{iπν} w(x)` iff
`cos πν = w_I(π, λ)`. -/
theorem exists_hillFloquet_iff_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam ν : ℂ) :
    (∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ ∀ x, w (x + π) = cexp (π * I * ν) * w x) ↔
      Complex.cos (π * ν) = hillWI Q lam π := by
  rw [exists_hillFloquet_iff hQ hper, hillDiscriminant_of_even hQ hper heven,
    mul_right_inj' two_ne_zero]

/-- For a continuous even potential and `s = ±1`: if a solution `w` with `w(0) ≠ 0` satisfies
`w(x + T) = s w(x)`, so does `w_I`. With `TauCeti.hillWII_add_eq_mul_of_even` and
`TauCeti.IsHillSolution.eq_add`, the solutions with multiplier `s` are spanned by those of
`w_I`, `w_II` that have multiplier `s`. -/
theorem hillWI_add_eq_mul_of_even (hQ : Continuous Q) (heven : ∀ x, Q (-x) = Q x) {s : ℂ}
    (hs : s ^ 2 = 1) {T : ℝ} (hw : IsHillSolution Q lam w) (hws : ∀ x, w (x + T) = s * w x)
    (hw0 : w 0 ≠ 0) (x : ℝ) : hillWI Q lam (x + T) = s * hillWI Q lam x := by
  have hf : IsHillSolution Q lam (fun y ↦ w y + w (-y)) := hw.add (hw.comp_neg_of_even heven)
  have hd : HasDerivAt (fun y ↦ w y + w (-y)) (deriv w 0 + (-1 : ℝ) • deriv w (-0)) 0 :=
    (hw.hasDerivAt 0).add (HasDerivAt.scomp 0 (hw.hasDerivAt (-0)) (hasDerivAt_neg 0))
  have he := (isHillSolution_hillWI Q lam).eq_smul_of_eq hQ hf (k := 2 * w 0)
    (by rw [hillWI_zero hQ, neg_zero]; ring) (by rw [hd.deriv, deriv_hillWI_zero]; simp)
  apply Function.forall_add_eq_mul_of_eq_mul (mul_ne_zero two_ne_zero hw0)
    (fun y ↦ congrFun he y) (x := x)
  intro y
  rw [hws, Function.apply_neg_add_eq_mul hs hws]
  ring

/-- For a continuous even potential and `s = ±1`: if a solution `w` with `w'(0) ≠ 0` satisfies
`w(x + T) = s w(x)`, so does `w_II`. -/
theorem hillWII_add_eq_mul_of_even (hQ : Continuous Q) (heven : ∀ x, Q (-x) = Q x) {s : ℂ}
    (hs : s ^ 2 = 1) {T : ℝ} (hw : IsHillSolution Q lam w) (hws : ∀ x, w (x + T) = s * w x)
    (hw0 : deriv w 0 ≠ 0) (x : ℝ) : hillWII Q lam (x + T) = s * hillWII Q lam x := by
  have hf : IsHillSolution Q lam (fun y ↦ w y - w (-y)) := hw.sub (hw.comp_neg_of_even heven)
  have hd : HasDerivAt (fun y ↦ w y - w (-y)) (deriv w 0 - (-1 : ℝ) • deriv w (-0)) 0 :=
    (hw.hasDerivAt 0).sub (HasDerivAt.scomp 0 (hw.hasDerivAt (-0)) (hasDerivAt_neg 0))
  have he := (isHillSolution_hillWII Q lam).eq_smul_of_eq hQ hf (k := 2 * deriv w 0)
    (by rw [hillWII_zero, neg_zero]; ring)
    (by rw [hd.deriv, deriv_hillWII_zero hQ, neg_zero, neg_one_smul, sub_neg_eq_add]; ring)
  apply Function.forall_add_eq_mul_of_eq_mul (mul_ne_zero two_ne_zero hw0)
    (fun y ↦ congrFun he y) (x := x)
  intro y
  rw [hws, Function.apply_neg_add_eq_mul hs hws]
  ring

/-- The four relations between the values at `π/2` and at `π` from which the half-period
identities follow: the period-shift formulas and their derivatives, at `x = -π/2`. -/
private lemma half_period_relations (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) :
    hillWI Q lam (π / 2) = hillWI Q lam π * hillWI Q lam (π / 2) -
        deriv (hillWI Q lam) π * hillWII Q lam (π / 2) ∧
      deriv (hillWI Q lam) (π / 2) = -(hillWI Q lam π * deriv (hillWI Q lam) (π / 2)) +
        deriv (hillWI Q lam) π * deriv (hillWII Q lam) (π / 2) ∧
      hillWII Q lam (π / 2) = hillWII Q lam π * hillWI Q lam (π / 2) -
        hillWI Q lam π * hillWII Q lam (π / 2) ∧
      deriv (hillWII Q lam) (π / 2) = -(hillWII Q lam π * deriv (hillWI Q lam) (π / 2)) +
        hillWI Q lam π * deriv (hillWII Q lam) (π / 2) := by
  have hx : -(π / 2) + π = π / 2 := by ring
  have h1 := (isHillSolution_hillWI Q lam).eq_add_of_periodic hQ hper (-(π / 2))
  have h2 := (isHillSolution_hillWI Q lam).deriv_eq_add_of_periodic hQ hper (-(π / 2))
  have h3 := (isHillSolution_hillWII Q lam).eq_add_of_periodic hQ hper (-(π / 2))
  have h4 := (isHillSolution_hillWII Q lam).deriv_eq_add_of_periodic hQ hper (-(π / 2))
  simp only [hx, hillWI_neg hQ heven, hillWII_neg hQ heven, deriv_hillWI_neg hQ heven,
    deriv_hillWII_neg hQ heven, deriv_hillWII_pi_of_even hQ hper heven] at h1 h2 h3 h4
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
    by linear_combination h4⟩

/-- **Half-period identity.** For a continuous, even, `π`-periodic potential,
`w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)`. -/
theorem hillWI_pi_sub_one_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) :
    hillWI Q lam π - 1 = 2 * deriv (hillWI Q lam) (π / 2) * hillWII Q lam (π / 2) := by
  obtain ⟨e1, e2, -, -⟩ := half_period_relations hQ hper heven lam
  linear_combination -deriv (hillWII Q lam) (π / 2) * e1 - hillWII Q lam (π / 2) * e2 -
    (hillWI Q lam π - 1) * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity.** For a continuous, even, `π`-periodic potential,
`w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`. -/
theorem hillWI_pi_add_one_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) :
    hillWI Q lam π + 1 = 2 * hillWI Q lam (π / 2) * deriv (hillWII Q lam) (π / 2) := by
  linear_combination hillWI_pi_sub_one_of_even hQ hper heven lam -
    2 * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity.** For a continuous, even, `π`-periodic potential,
`w_I'(π) = 2 w_I(π/2) w_I'(π/2)`. -/
theorem deriv_hillWI_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) :
    deriv (hillWI Q lam) π = 2 * hillWI Q lam (π / 2) * deriv (hillWI Q lam) (π / 2) := by
  obtain ⟨e1, e2, -, -⟩ := half_period_relations hQ hper heven lam
  linear_combination -hillWI Q lam (π / 2) * e2 - deriv (hillWI Q lam) (π / 2) * e1 -
    deriv (hillWI Q lam) π * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

/-- **Half-period identity.** For a continuous, even, `π`-periodic potential,
`w_II(π) = 2 w_II(π/2) w_II'(π/2)`. -/
theorem hillWII_pi_of_even (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (heven : ∀ x, Q (-x) = Q x) (lam : ℂ) :
    hillWII Q lam π = 2 * hillWII Q lam (π / 2) * deriv (hillWII Q lam) (π / 2) := by
  obtain ⟨-, -, f1, f2⟩ := half_period_relations hQ hper heven lam
  linear_combination -deriv (hillWII Q lam) (π / 2) * f1 - hillWII Q lam (π / 2) * f2 -
    hillWII Q lam π * hillWI_mul_deriv_hillWII_sub hQ lam (π / 2)

end Even

/-! ### The zero potential -/

/-- For `Q = 0`, `Δ(λ) = 2 cos π√λ`. -/
theorem hillDiscriminant_zero_potential (lam : ℂ) :
    hillDiscriminant 0 lam = 2 * Complex.cos (Complex.sqrt lam * π) := by
  rw [hillDiscriminant_of_even continuous_zero (fun _ ↦ rfl) (fun _ ↦ rfl),
    hillWI_zero_potential]

end TauCeti
