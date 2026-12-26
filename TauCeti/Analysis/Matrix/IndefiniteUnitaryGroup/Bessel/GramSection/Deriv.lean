/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Isometry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Bounds

/-!
# The logarithmic derivative of the Gram section

Let `J = TauCeti.splitGram ϱ (TauCeti.middleGram 1)` and let `γ_Z = TauCeti.besselGramSection k Z`
be the Gram section, an element of `U(J)` with frame Gram matrix `Z` for `Z` in the open cell. Along
a differentiable curve `p` of matrices in the open cell, and for a fixed `g ∈ U(J)`, the curve
`s ↦ γ_{p(s)} g` in `U(J)` has derivative `γ_{p(t)} g X` for a matrix `X`, its logarithmic
derivative. This file bounds `‖X‖`, in the `ℓ²` operator norm, by the bounds of `γ` and of its
derivative on the open cell and by `‖γ_Z g‖ = ‖(γ_Z g)⁻¹‖`.

The bound turns a bound for the derivatives of a function on `U(J)` along right translations into a
bound for the derivatives of its composite with the Gram section.

## Main results

* `TauCeti.exists_hasDerivAt_besselGramSection_mul_and_norm_le`: the logarithmic derivative
  exists and has norm at most `2 P ^ 24 / ρ * ‖g‖ ^ 2 * ‖p'(t)‖`, if the matrices within `ρ` of
  `p(t)` are bounded in the cell by `P ≥ 8`.

## References

* Ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  file `src/New/Spanning/Bessel/SobolevBound.lean`, declaration
  `New.RealPlace.exists_hasDerivAt_gramSection_mul_norm_le`; that project
  descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
  There `‖g‖ ≤ P ^ 20`, `‖p'(t)‖ ≤ P ^ 2 / 4` and the bound is `P ^ 85`; here it is explicit in
  `‖g‖`, `‖p'(t)‖` and the radius `ρ`.
-/

public section

open Matrix Matrix.unitaryGroupOf TauCeti.Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) _)

local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-- **Bound for the logarithmic derivative of the Gram section along a curve.** Let `p` be a curve
of matrices with derivative `p'` at `t`, and suppose that every matrix within `ρ > 0` of `p t` is
bounded in the open cell by `P ≥ 8`. For `g ∈ U(J)`, the curve `s ↦ γ_{p s} g`, for `γ` the Gram
section, has derivative `γ_{p t} g X` at `t`, for a matrix `X` with
`‖X‖ ≤ 2 P ^ 24 / ρ * ‖g‖ ^ 2 * ‖p'‖`. -/
theorem exists_hasDerivAt_besselGramSection_mul_and_norm_le (k : κ) {P ρ t : ℝ} (hρ : 0 < ρ)
    (hP : 8 ≤ P)
    {p : ℝ → Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {p' : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ}
    (hp : HasDerivAt p p' t) (hball : ∀ Y ∈ Metric.ball (p t) ρ, Y.IsBoundedInCell P)
    (g : unitaryGroupOf J) :
    ∃ X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ,
      HasDerivAt (fun s ↦ mat(besselGramSection k (p s) * g))
        (mat(besselGramSection k (p t) * g) * X) t ∧
      ‖X‖ ≤ 2 * P ^ 24 / ρ * ‖mat(g)‖ ^ 2 * ‖p'‖ := by
  have hcell := hball _ (Metric.mem_ball_self hρ)
  have hΩ := (isBoundedInCell_iff.1 hcell).1
  let D := fderiv ℝ (besselGramSectionMatrix (r := ϱ) k) (p t)
  let γ := besselGramSection k (p t) * g
  have hsec : HasDerivAt (fun s ↦ besselGramSectionMatrix k (p s)) (D p') t :=
    (differentiableAt_besselGramSectionMatrix k hΩ).hasFDerivAt.comp_hasDerivAt t hp
  have heq : (fun s ↦ mat(besselGramSection k (p s) * g)) =ᶠ[𝓝 t]
      fun s ↦ besselGramSectionMatrix k (p s) * mat(g) := by
    filter_upwards [hp.continuousAt.eventually_mem (isOpen_besselOpenCell.mem_nhds hΩ)] with s hs
    rw [Subgroup.coe_mul, Units.val_mul, coe_besselGramSection k hs]
  have hderiv := (hsec.mul_const mat(g)).congr_of_eventuallyEq heq
  have hinv : ‖mat(γ⁻¹)‖ ≤ P ^ 12 * ‖mat(g)‖ := by
    rw [Subgroup.coe_inv,
      norm_val_inv_of_mem_unitaryGroupOf splitGram_middleGram_one_mem_unitary γ.property,
      Subgroup.coe_mul, Units.val_mul, coe_besselGramSection k hΩ]
    grw [l2_opNorm_mul, norm_besselGramSectionMatrix_le k hcell hP]
  refine ⟨mat(γ⁻¹) * (D p' * mat(g)), hderiv.congr_deriv ?_, ?_⟩
  · exact (Units.mul_inv_cancel_left γ.val _).symm
  · grw [l2_opNorm_mul, l2_opNorm_mul, hinv, D.le_opNorm,
      norm_fderiv_besselGramSectionMatrix_le k hρ hP hball]
    exact le_of_eq (by ring)

end TauCeti
