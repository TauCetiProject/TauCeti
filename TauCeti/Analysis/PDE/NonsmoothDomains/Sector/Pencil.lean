/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.ODE.SecondOrder.Oscillator
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The operator pencils of the Laplacian in a plane sector

In the plane sector `K_ω = {r e^{iθ} : r > 0, 0 < θ < ω}`, the Laplacian acts on a function
`r^λ φ(θ)` by `Δ(r^λ φ) = r^{λ - 2} (φ'' + λ² φ)`. So `r^λ φ` is harmonic in `K_ω` exactly when
`φ'' + λ² φ = 0` on `(0, ω)`, and a boundary condition on each side of the sector becomes a
condition on `φ` at `0` and at `ω`. The exponents `λ ∈ ℂ` for which this boundary value problem
has a solution `φ` that is not identically zero are the eigenvalues of the operator pencil of the
sector; in Kondratiev's theory they are the exponents of the singular solutions at the vertex, and
a weighted space near the vertex is well posed exactly when its critical line carries none of them.

For `ω > 0` and complex `λ` the eigenvalues are:
* `kπ/ω` with `k ∈ ℤ ∖ {0}`, for the Dirichlet conditions `φ(0) = φ(ω) = 0`
  (`TauCeti.PDE.sector_dirichlet_pencil_iff`), with the solution `sin (λ θ)`;
* `(k + 1/2)π/ω` with `k ∈ ℤ`, for the mixed conditions `φ(0) = 0`, `φ'(ω) = 0`
  (`TauCeti.PDE.sector_mixed_pencil_iff`), with the solution `sin (λ θ)`;
* `kπ/ω` with `k ∈ ℤ`, `0` included, for the Neumann conditions `φ'(0) = φ'(ω) = 0`
  (`TauCeti.PDE.sector_neumann_pencil_iff`), with the solution `cos (λ θ)`, a constant at
  `λ = 0`.

In particular no eigenvalue is nonreal. The statements characterize the eigenvalues only, not their
multiplicities.

The proofs read off the boundary conditions from the general solution of `φ'' + λ² φ = 0`
(`TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`, its affine form
`TauCeti.eqOn_add_smul_of_deriv_deriv_eq_zero` at `λ = 0`, and the derivative
`TauCeti.eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero`), and
find the zeros of `sin` and `cos` on `ℂ` (`Complex.sin_eq_zero_iff`, `Complex.cos_eq_zero_iff`).

## References

* V. A. Kozlov, V. G. Maz'ya, J. Rossmann, *Elliptic Boundary Value Problems in Domains with
  Point Singularities*, Mathematical Surveys and Monographs 52, American Mathematical Society,
  1997, Chapter 2 (the Laplacian in an angle).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Chapter 4.
-/

public section

open Set
open scoped Real

namespace TauCeti.PDE

section Waves

/-- For `|r| ≥ 1/2`, the wave `sin (r π θ / ω)` does not vanish at `θ = ω / (2 |r|) ∈ [0, ω]`,
where its argument is `± π / 2`. -/
private lemma exists_mem_Icc_csin_ne_zero {ω : ℝ} (hω : 0 < ω) {r : ℝ} (hr : 1 / 2 ≤ |r|) :
    ∃ θ ∈ Icc 0 ω, Complex.sin ((r : ℂ) * π / ω * θ) ≠ 0 := by
  have hr0 : 0 < |r| := by linarith
  refine ⟨ω / (2 * |r|), ⟨by positivity, div_le_self hω.le (by linarith)⟩, ?_⟩
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr0 ⊢
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have : (r : ℂ) * π / ω * ((ω / (2 * r) : ℝ) : ℂ) = π / 2 := by
      push_cast
      field_simp
    rw [this, Complex.sin_pi_div_two]
    exact one_ne_zero
  · rw [abs_of_neg h] at hr0 ⊢
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne
    have : (r : ℂ) * π / ω * ((ω / (2 * -r) : ℝ) : ℂ) = -(π / 2) := by
      push_cast
      field_simp
    rw [this, Complex.sin_neg, Complex.sin_pi_div_two]
    exact neg_ne_zero.2 one_ne_zero

end Waves

variable {ω : ℝ}

/-- **The Dirichlet pencil of a sector.** For `ω > 0`, the exponent `λ ∈ ℂ` is an eigenvalue of
the Dirichlet problem, that is `φ'' + λ² φ = 0` on `[0, ω]` with `φ(0) = φ(ω) = 0` has a `C²`
solution that is not identically zero on `[0, ω]`, if and only if `λ = kπ/ω` with `k ∈ ℤ ∖ {0}`. -/
theorem sector_dirichlet_pencil_iff (hω : 0 < ω) (lam : ℂ) :
    (∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ (∃ θ ∈ Icc 0 ω, φ θ ≠ 0) ∧
        (∀ θ ∈ Icc 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0) ∧ φ 0 = 0 ∧ φ ω = 0) ↔
      ∃ k : ℤ, k ≠ 0 ∧ lam = (k : ℂ) * π / ω := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hωmem : ω ∈ Icc 0 ω := ⟨hω.le, le_rfl⟩
  constructor
  · rintro ⟨φ, hφ, ⟨θ₀, hθ₀, hne⟩, hode, h0, hωφ⟩
    have hode' : ∀ θ ∈ Ioo 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0 :=
      fun θ hθ ↦ hode θ (Ioo_subset_Icc_self hθ)
    by_cases hlam : lam = 0
    · -- at `λ = 0` the solution is `φ'(0) θ`, and `φ(ω) = 0` forces `φ'(0) = 0`
      subst hlam
      have hgen := eqOn_add_smul_of_deriv_deriv_eq_zero hφ (fun θ hθ ↦ by simpa using hode' θ hθ)
      have hω0 := hgen hωmem
      simp only [h0, hωφ, sub_zero, zero_add] at hω0
      have hd : deriv φ 0 = 0 := (smul_eq_zero.1 hω0.symm).resolve_left hω.ne'
      exact absurd (by simpa [h0, hd] using hgen hθ₀) hne
    · have hgen := eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero hlam hφ hode'
      have hω0 := hgen hωmem
      simp only [h0, hωφ, Complex.ofReal_zero, sub_zero, zero_mul, zero_add] at hω0
      rcases mul_eq_zero.1 hω0.symm with h | h
      · exact absurd (by simpa [h0, h] using hgen hθ₀) hne
      · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
        refine ⟨k, fun hk0 ↦ hlam ?_, ?_⟩
        · simpa [hk0, hω'] using hk
        · rw [← hk]
          field_simp
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun θ ↦ Complex.sin ((k : ℂ) * π / ω * (θ - (0 : ℝ))), contDiff_csin_mul_sub _ 0, ?_,
      fun θ _ ↦ by rw [deriv_deriv_csin_mul_sub]; ring, by simp, ?_⟩
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      simpa using exists_mem_Icc_csin_ne_zero hω (r := k) (by linarith)
    · simp only [Complex.ofReal_zero, sub_zero]
      rw [div_mul_cancel₀ _ hω']
      exact Complex.sin_int_mul_pi k

/-- **The mixed pencil of a sector.** For `ω > 0`, the exponent `λ ∈ ℂ` is an eigenvalue of the
problem with the Dirichlet condition on one side and the Neumann condition on the other, that is
`φ'' + λ² φ = 0` on `[0, ω]` with `φ(0) = 0` and `φ'(ω) = 0` has a `C²` solution that is not
identically zero on `[0, ω]`, if and only if `λ = (k + 1/2)π/ω` with `k ∈ ℤ`. -/
theorem sector_mixed_pencil_iff (hω : 0 < ω) (lam : ℂ) :
    (∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ (∃ θ ∈ Icc 0 ω, φ θ ≠ 0) ∧
        (∀ θ ∈ Icc 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0) ∧ φ 0 = 0 ∧ deriv φ ω = 0) ↔
      ∃ k : ℤ, lam = ((k : ℂ) + 1 / 2) * π / ω := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hωmem : ω ∈ Icc 0 ω := ⟨hω.le, le_rfl⟩
  constructor
  · rintro ⟨φ, hφ, ⟨θ₀, hθ₀, hne⟩, hode, h0, hωφ⟩
    have hode' : ∀ θ ∈ Ioo 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0 :=
      fun θ hθ ↦ hode θ (Ioo_subset_Icc_self hθ)
    have hω0 := eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero hφ hode' hωmem
    simp only [h0, hωφ, Complex.ofReal_zero, sub_zero, mul_zero, zero_mul] at hω0
    rcases mul_eq_zero.1 hω0.symm with h | h
    · -- `φ(0) = φ'(0) = 0`, so `φ` vanishes on `[0, ω]`
      by_cases hlam : lam = 0
      · subst hlam
        have hgen := eqOn_add_smul_of_deriv_deriv_eq_zero hφ (fun θ hθ ↦ by simpa using hode' θ hθ)
        exact absurd (by simpa [h0, h] using hgen hθ₀) hne
      · have hgen := eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero hlam hφ hode'
        exact absurd (by simpa [h0, h] using hgen hθ₀) hne
    · obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
      refine ⟨k, ?_⟩
      rw [eq_div_iff hω']
      linear_combination hk
  · rintro ⟨k, rfl⟩
    refine ⟨fun θ ↦ Complex.sin (((k : ℂ) + 1 / 2) * π / ω * (θ - (0 : ℝ))),
      contDiff_csin_mul_sub _ 0, ?_, fun θ _ ↦ by rw [deriv_deriv_csin_mul_sub]; ring, by simp, ?_⟩
    · have hk : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
        rcases le_or_gt 0 k with h | h
        · have : (0 : ℝ) ≤ k := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          rw [abs_of_neg (by linarith)]
          linarith
      simpa using exists_mem_Icc_csin_ne_zero hω hk
    · rw [deriv_csin_mul_sub]
      simp only [Complex.ofReal_zero, sub_zero]
      rw [div_mul_cancel₀ _ hω', Complex.cos_eq_zero_iff.2 ⟨k, by ring⟩, mul_zero]

/-- **The Neumann pencil of a sector.** For `ω > 0`, the exponent `λ ∈ ℂ` is an eigenvalue of the
Neumann problem, that is `φ'' + λ² φ = 0` on `[0, ω]` with `φ'(0) = φ'(ω) = 0` has a `C²`
solution that is not identically zero on `[0, ω]`, if and only if `λ = kπ/ω` with `k ∈ ℤ`. The
exponent `0` is included, with the constants as solutions. -/
theorem sector_neumann_pencil_iff (hω : 0 < ω) (lam : ℂ) :
    (∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ (∃ θ ∈ Icc 0 ω, φ θ ≠ 0) ∧
        (∀ θ ∈ Icc 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0) ∧ deriv φ 0 = 0 ∧
          deriv φ ω = 0) ↔
      ∃ k : ℤ, lam = (k : ℂ) * π / ω := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hωmem : ω ∈ Icc 0 ω := ⟨hω.le, le_rfl⟩
  constructor
  · rintro ⟨φ, hφ, ⟨θ₀, hθ₀, hne⟩, hode, h0, hωφ⟩
    by_cases hlam : lam = 0
    · exact ⟨0, by simp [hlam]⟩
    have hode' : ∀ θ ∈ Ioo 0 ω, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0 :=
      fun θ hθ ↦ hode θ (Ioo_subset_Icc_self hθ)
    have hgen := eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero hlam hφ hode'
    have hω0 := eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero hφ hode' hωmem
    simp only [h0, hωφ, Complex.ofReal_zero, sub_zero, zero_mul, zero_sub, zero_eq_neg] at hω0
    rcases mul_eq_zero.1 hω0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hlam
      · exact absurd (by simpa [h0, h] using hgen hθ₀) hne
    · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
      refine ⟨k, ?_⟩
      rw [eq_div_iff hω']
      exact hk
  · rintro ⟨k, rfl⟩
    refine ⟨fun θ ↦ Complex.cos ((k : ℂ) * π / ω * (θ - (0 : ℝ))), contDiff_ccos_mul_sub _ 0,
      ⟨0, ⟨le_rfl, hω.le⟩, by simp⟩, fun θ _ ↦ by rw [deriv_deriv_ccos_mul_sub]; ring,
      by rw [deriv_ccos_mul_sub]; simp, ?_⟩
    rw [deriv_ccos_mul_sub]
    simp only [Complex.ofReal_zero, sub_zero]
    rw [div_mul_cancel₀ _ hω', Complex.sin_int_mul_pi, mul_zero]

end TauCeti.PDE
