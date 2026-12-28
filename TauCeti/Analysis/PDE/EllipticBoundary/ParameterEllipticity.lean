/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticBoundary.ObliqueDerivative

/-!
# Parameter ellipticity

For a family of scalar operators with normal symbols `P ξ′` and boundary operators with normal
symbols `Q h ξ′`, freezing the coefficients at a boundary point and Fourier transforming in the
tangential variables turns parameter ellipticity in a spectral set `S` into two algebraic
conditions (`TauCeti.IsParameterEllipticOn`): the operator symbol `P ξ′ - z` has no zero on the
normal line for real `ξ′`, real `τ`, and `z ∈ S` with `(ξ′, τ, z) ≠ 0`, and the boundary symbols
`Q h ξ′` satisfy the Lopatinskii–Shapiro condition for the shifted operator symbol `P ξ′ - z` at
every `ξ′` and `z ∈ S` with `(ξ′, z) ≠ 0`.

The tangential boundary operator `β · ∇` with `β = β′` (`β₀ = 0`) has symbol
`i⟨β′, ξ′⟩` (`TauCeti.obliqueSymbol 0 β′ ξ′`), which vanishes at `ξ′ = 0`. At `ξ′ = 0` and any
nonzero spectral parameter `z ∈ S`, the Lopatinskii–Shapiro condition for `Δ + z` with this
boundary operator fails because the boundary operator is the zero operator. Hence the tangential
problem is parameter-elliptic in no set `S` containing a nonzero point
(`TauCeti.not_isParameterEllipticOn_tangential`).

## Main definitions

* `TauCeti.IsParameterEllipticOn`: parameter ellipticity of a scalar constant-coefficient problem
  on a spectral set `S`.

## Main results

* `TauCeti.not_isParameterEllipticOn_tangential`: the tangential boundary problem is not
  parameter-elliptic in any set containing a nonzero point.

## References

* S. Agmon, *On the eigenfunctions and on the eigenvalues of general elliptic boundary value
  problems*, Comm. Pure Appl. Math. 15 (1962), 119–147, Section 2.
* M. S. Agranovich and M. I. Vishik, *Elliptic problems with a parameter and parabolic problems
  of general type*, Russian Math. Surveys 19 (1964), Section 4.
-/

public section

noncomputable section

open Polynomial Complex Module
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*}

section ParameterElliptic

variable [Zero E]

/-- **Parameter ellipticity in `S`** of a scalar problem with constant coefficients given by
`P ξ′ = L°(ξ′ + nτ)` and `Q h ξ′ = B°_h(ξ′ + nτ)`: `L°(ξ) - z` has no zero for real `ξ` and
`z ∈ S` with `(ξ, z) ≠ 0`, and the Lopatinskii–Shapiro condition holds for `L° - z` with the
boundary symbols `Q h ξ′` at every `(ξ′, z) ≠ 0` with `z ∈ S`. -/
def IsParameterEllipticOn {ι : Type*} (P : E → ℂ[X]) (Q : ι → E → ℂ[X]) (S : Set ℂ) : Prop :=
  (∀ ξ' : E, ∀ τ : ℝ, ∀ z ∈ S, (ξ' ≠ 0 ∨ τ ≠ 0 ∨ z ≠ 0) → (P ξ' - C z).eval (τ : ℂ) ≠ 0) ∧
    ∀ ξ' : E, ∀ z ∈ S, (ξ' ≠ 0 ∨ z ≠ 0) → IsLopatinskiiShapiroAt (P ξ' - C z) fun h ↦ Q h ξ'

/-- Unfolding `TauCeti.IsParameterEllipticOn`. -/
theorem IsParameterEllipticOn_def {ι : Type*} (P : E → ℂ[X]) (Q : ι → E → ℂ[X]) (S : Set ℂ) :
    IsParameterEllipticOn P Q S ↔
      (∀ ξ' : E, ∀ τ : ℝ, ∀ z ∈ S, (ξ' ≠ 0 ∨ τ ≠ 0 ∨ z ≠ 0) → (P ξ' - C z).eval (τ : ℂ) ≠ 0) ∧
        ∀ ξ' : E, ∀ z ∈ S, (ξ' ≠ 0 ∨ z ≠ 0) →
          IsLopatinskiiShapiroAt (P ξ' - C z) fun h ↦ Q h ξ' :=
  Iff.rfl

/-- If one boundary symbol vanishes at `ξ′ = 0`, the problem cannot be parameter-elliptic in any
spectral set containing a nonzero point. -/
theorem not_isParameterEllipticOn_of_apply_zero_eq_zero {ι : Type*} {P : E → ℂ[X]}
    {Q : ι → E → ℂ[X]} {S : Set ℂ} {i : ι} (hQ : Q i 0 = 0) (hS : ∃ z ∈ S, z ≠ 0) :
    ¬ IsParameterEllipticOn P Q S := by
  rintro ⟨-, h⟩
  obtain ⟨z, hzS, hz⟩ := hS
  have hLS := h 0 z hzS (Or.inr hz)
  rw [isLopatinskiiShapiroAt_def] at hLS
  obtain ⟨v, ⟨-, hv⟩, -⟩ := hLS (fun _ => 1)
  have h10 : (0 : ℂ) = 1 := by
    have hi := hv i
    rw [hQ] at hi
    simp at hi
  exact zero_ne_one h10

end ParameterElliptic

section Tangential

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The tangential problem is not parameter-elliptic in any spectral set containing a nonzero
point.** The tangential derivative `β′ · ∇` has normal symbol `i⟨β′, ξ′⟩`, which vanishes at
`ξ′ = 0`; at every nonzero `z ∈ S` the boundary operator for `laplaceNormalSymbol 0 - C z` is
therefore zero, so the boundary datum `1` has no bounded solution. -/
theorem not_isParameterEllipticOn_tangential (β' : E) {S : Set ℂ} (hS : ∃ z ∈ S, z ≠ 0) :
    ¬ IsParameterEllipticOn (laplaceNormalSymbol (E := E))
      (fun _ : Unit ↦ obliqueSymbol 0 β') S := by
  refine not_isParameterEllipticOn_of_apply_zero_eq_zero (i := ()) ?_ hS
  simp

end Tangential

end TauCeti
