/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Hilbert.Holomorphy
public import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Cauchy estimates on Hilbert upper half-space

A holomorphic function `f` on Hilbert upper half-space `ℍ^Σ`, one upper half-plane for each
infinite place `w`, is controlled at a point `z` by its size on a polydisc around `z`: if the radii
satisfy `0 < r w ≤ Im (z w)` and `‖f ζ‖ ≤ M` whenever `‖ζ w - z w‖ < r w` for every `w`, then the
partial derivatives of `f` at `z` satisfy Cauchy's inequalities

`‖∂_w f (z)‖ ≤ M / r w`,  `‖∂^α f (z)‖ ≤ M * ∏ w, (α w)! / r w ^ α w`,

and its multi-index Taylor coefficients at `z` satisfy `‖a_α‖ ≤ M * ∏ w, (r w)⁻¹ ^ α w`. The
derivatives are those of the coordinatewise extension of `f` to `InfinitePlace F → ℂ` from the
definition of `IsHolomorphic`. The condition `r w ≤ Im (z w)` places the polydisc inside the
polyhalf-plane, and the bound on `f` is only asked on points of `ℍ^Σ`.

These estimates feed the mean-value and normal-family arguments behind finite dimensionality
of spaces of Hilbert modular forms. They are the polydisc estimates of
`DifferentiableOn.norm_mvTaylorCoeff_le_mul_prod`,
`DifferentiableOn.norm_iteratedFDeriv_apply_single_le` and
`DifferentiableOn.norm_fderiv_apply_single_le`, indexed by the infinite places.

## Main results

* `TauCeti.HilbertModularForm.IsHolomorphic.norm_mvTaylorCoeff_le`: the Taylor coefficient bound.
* `TauCeti.HilbertModularForm.IsHolomorphic.norm_iteratedFDeriv_apply_single_le`: the bound for
  the partial derivative `∂^α f (z)`.
* `TauCeti.HilbertModularForm.IsHolomorphic.norm_fderiv_apply_single_le`: the bound for the
  first partial derivative at the place `w`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open NumberField Metric Set
open scoped UpperHalfPlane

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F] {f : UpperHalfSpace F → ℂ}
  {z : UpperHalfSpace F} {r : InfinitePlace F → ℝ} {M : ℝ}

/-- On a polydisc around a point of Hilbert upper half-space with radii at most the imaginary
parts, the coordinatewise extension of a holomorphic function is complex differentiable, and it is
bounded by any bound for the function on the points of Hilbert upper half-space in the polydisc. -/
private theorem IsHolomorphic.differentiableOn_and_norm_le_of_pi_ball (hf : IsHolomorphic f)
    (hrz : ∀ w, r w ≤ (z w).im)
    (hM : ∀ ζ : UpperHalfSpace F, (∀ w, ‖(ζ w : ℂ) - z w‖ < r w) → ‖f ζ‖ ≤ M) :
    DifferentiableOn ℂ (fun u : InfinitePlace F → ℂ ↦ f fun w ↦ UpperHalfPlane.ofComplex (u w))
        (univ.pi fun w ↦ ball (z w : ℂ) (r w)) ∧
      ∀ u ∈ univ.pi (fun w ↦ ball (z w : ℂ) (r w)),
        ‖f fun w ↦ UpperHalfPlane.ofComplex (u w)‖ ≤ M := by
  have him (u) (hu : u ∈ univ.pi fun w ↦ ball (z w : ℂ) (r w)) (w) : 0 < (u w).im := by
    have hdist := hu w (mem_univ w)
    rw [mem_ball, dist_eq_norm] at hdist
    have := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hdist)).1
    rw [Complex.sub_im, UpperHalfPlane.coe_im] at this
    linarith [hrz w]
  refine ⟨((isHolomorphic_def f).1 hf).mono fun u hu w ↦ him u hu w, fun u hu ↦ hM _ fun w ↦ ?_⟩
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (him u hu w), UpperHalfPlane.coe_mk, ← dist_eq_norm]
  exact hu w (mem_univ w)

/-- **Cauchy's inequality for Taylor coefficients on Hilbert upper half-space.** If `f` is
holomorphic, `0 < r w ≤ Im (z w)` for every infinite place `w`, and `‖f ζ‖ ≤ M` for every `ζ`
with `‖ζ w - z w‖ < r w` for all `w`, then the multi-index Taylor coefficients of `f` at `z`
satisfy `‖a_α‖ ≤ M * ∏ w, (r w)⁻¹ ^ α w`. -/
theorem IsHolomorphic.norm_mvTaylorCoeff_le [Fintype (InfinitePlace F)] (hf : IsHolomorphic f)
    (hr : ∀ w, 0 < r w) (hrz : ∀ w, r w ≤ (z w).im)
    (hM : ∀ ζ : UpperHalfSpace F, (∀ w, ‖(ζ w : ℂ) - z w‖ < r w) → ‖f ζ‖ ≤ M)
    (α : InfinitePlace F → ℕ) :
    ‖mvTaylorCoeff (fun u : InfinitePlace F → ℂ ↦ f fun w ↦ UpperHalfPlane.ofComplex (u w))
        (fun w ↦ (z w : ℂ)) α‖ ≤ M * ∏ w, (r w)⁻¹ ^ α w :=
  have h := hf.differentiableOn_and_norm_le_of_pi_ball hrz hM
  h.1.norm_mvTaylorCoeff_le_mul_prod hr h.2 α

/-- **Cauchy's inequality for partial derivatives on Hilbert upper half-space.** If `f` is
holomorphic, `0 < r w ≤ Im (z w)` for every infinite place `w`, and `‖f ζ‖ ≤ M` for every `ζ`
with `‖ζ w - z w‖ < r w` for all `w`, then the partial derivative `∂^α f (z)`, the iterated
derivative of order `∑ w, α w` applied to basis vectors `v` in which each place `w` appears
`α w` times, satisfies `‖∂^α f (z)‖ ≤ M * ∏ w, (α w)! / r w ^ α w`. -/
theorem IsHolomorphic.norm_iteratedFDeriv_apply_single_le [Fintype (InfinitePlace F)]
    [DecidableEq (InfinitePlace F)]
    (hf : IsHolomorphic f) (hr : ∀ w, 0 < r w) (hrz : ∀ w, r w ≤ (z w).im)
    (hM : ∀ ζ : UpperHalfSpace F, (∀ w, ‖(ζ w : ℂ) - z w‖ < r w) → ‖f ζ‖ ≤ M)
    (α : InfinitePlace F → ℕ) (v : Fin (∑ w, α w) → InfinitePlace F)
    (hv : ∀ w, (Finset.univ.filter fun j ↦ v j = w).card = α w) :
    ‖iteratedFDeriv ℂ (∑ w, α w)
        (fun u : InfinitePlace F → ℂ ↦ f fun w ↦ UpperHalfPlane.ofComplex (u w))
        (fun w ↦ (z w : ℂ)) (fun j ↦ Pi.single (v j) 1)‖ ≤
      M * ∏ w, ((α w).factorial : ℝ) / r w ^ α w :=
  have h := hf.differentiableOn_and_norm_le_of_pi_ball hrz hM
  h.1.norm_iteratedFDeriv_apply_single_le hr h.2 α v hv

/-- **Cauchy's inequality for first partial derivatives on Hilbert upper half-space.** If `f` is
holomorphic, `0 < r w ≤ Im (z w)` for every infinite place `w`, and `‖f ζ‖ ≤ M` for every `ζ`
with `‖ζ w - z w‖ < r w` for all `w`, then the partial derivative of `f` at `z` in the
coordinate of the place `w` has norm at most `M / r w`. -/
theorem IsHolomorphic.norm_fderiv_apply_single_le [Finite (InfinitePlace F)]
    [DecidableEq (InfinitePlace F)]
    (hf : IsHolomorphic f) (hr : ∀ w, 0 < r w) (hrz : ∀ w, r w ≤ (z w).im)
    (hM : ∀ ζ : UpperHalfSpace F, (∀ w, ‖(ζ w : ℂ) - z w‖ < r w) → ‖f ζ‖ ≤ M)
    (w : InfinitePlace F) :
    ‖fderiv ℂ (fun u : InfinitePlace F → ℂ ↦ f fun w ↦ UpperHalfPlane.ofComplex (u w))
        (fun w ↦ (z w : ℂ)) (Pi.single w 1)‖ ≤ M / r w :=
  have h := hf.differentiableOn_and_norm_le_of_pi_ball hrz hM
  h.1.norm_fderiv_apply_single_le hr h.2 w

end TauCeti.HilbertModularForm
