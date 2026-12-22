/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ExactPullback
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Exact maps of the strip preserve area

Let `F` be a map of the open strip `ℝ × J` which is exact for the primitive `λ = g dx`
(`TauCeti.IsExactForPrimitive`): `F*λ − λ = dS` for a function `S` on the strip. Then `F`
preserves the area form `ω = −dλ = ρ dx ∧ dy`, `ρ = ∂_y g`, since
`F*ω − ω = −d(F*λ − λ) = −d dS = 0`. In coordinates, at every point `p` of the strip,

`ρ(F p) · det DF(p) = ρ(p)`

(`TauCeti.IsExactForPrimitive.fderiv_apply_zero_one_mul_det`), provided `F` is of class `C¹` at
`p` and `g` is differentiable at `p` and at `F p`. The proof is the exterior derivative of the
pullback by a `C¹` map (`TauCeti.sub_eq_sub_of_hasFDerivAt_comp_sub`): since `F*λ − λ = dS`, the
antisymmetric parts of the derivatives of `y ↦ g(F y) dx` along `DF(p)` and of `y ↦ g(y) dx` agree
on `((1, 0), (0, 1))`, and the transformation rule of the two-form `dx ∧ dg` under `DF(p)`
(`LinearMap.det_mul_wedge_finTwoProd`) turns this into `∂_y g(F p) · det DF(p) = ∂_y g(p)`.

For `g = y` (`ρ = 1`) this says that an exact map has Jacobian determinant `1`.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1*,
  Astérisque 103–104, 1983, Chapitre I, §4.3.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- **Exact maps preserve area.** Let `F` be exact for the primitive `λ = g dx` on the open strip
`ℝ × J`, and let `p` be a point of the strip at which `F` is of class `C¹`, with `g`
differentiable at `p` and at `F p`. Then `∂_y g(F p) · det DF(p) = ∂_y g(p)`: `F` preserves the
area form `∂_y g dx ∧ dy` at `p`. -/
theorem IsExactForPrimitive.fderiv_apply_zero_one_mul_det {ℓ : ℝ} {J : Set ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ} (hF : IsExactForPrimitive ℓ J F g) (hJ : IsOpen J)
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ J) (hF₁ : ContDiffAt ℝ 1 F p)
    (hgp : DifferentiableAt ℝ g p) (hgF : DifferentiableAt ℝ g (F p)) :
    fderiv ℝ g (F p) (0, 1) * (fderiv ℝ F p).det = fderiv ℝ g p (0, 1) := by
  obtain ⟨S, -, -, hS⟩ := isExactForPrimitive_iff.1 hF
  set fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  -- Near `p`, `dS` is the pullback by `F` of `A y = g(F y) dx`, minus `V y = g(y) dx`.
  have hQ : ∀ᶠ y in 𝓝 p, HasFDerivAt S ((g (F y) • fst) ∘L fderiv ℝ F y - g y • fst) y := by
    filter_upwards [(isOpen_univ.prod hJ).mem_nhds hp] with y hy
    simpa only [ContinuousLinearMap.smul_comp] using hS y hy
  have hY : ∀ᶠ y in 𝓝 p, HasFDerivAt F (fderiv ℝ F y) y := by
    filter_upwards [hF₁.eventually (by simp)] with y hy
    exact (hy.differentiableAt one_ne_zero).hasFDerivAt
  have hA := (hgF.hasFDerivAt.comp p (hF₁.differentiableAt one_ne_zero).hasFDerivAt).smul_const fst
  have hV := hgp.hasFDerivAt.smul_const fst
  -- `d(F*λ) = dλ` at `p` on `((1, 0), (0, 1))`:
  -- `Dg(DF e₁) (DF e₂)₁ - Dg(DF e₂) (DF e₁)₁ = -∂_y g(p)`, with `Dg = Dg(F p)`, `DF = DF(p)`.
  have hd : fderiv ℝ g (F p) (fderiv ℝ F p (1, 0)) * (fderiv ℝ F p (0, 1)).1 -
      fderiv ℝ g (F p) (fderiv ℝ F p (0, 1)) * (fderiv ℝ F p (1, 0)).1 = -fderiv ℝ g p (0, 1) := by
    simpa [fst] using sub_eq_sub_of_hasFDerivAt_comp_sub (A := fun y => g (F y) • fst)
      (V := fun y => g y • fst) hQ hY (hF₁.continuousAt_fderiv one_ne_zero) hA hV (1, 0) (0, 1)
  -- The transformation rule of `dx ∧ dg` under `DF(p)`:
  -- `det DF · ∂_y g(F p) = (DF e₁)₁ Dg(DF e₂) - (DF e₂)₁ Dg(DF e₁)`.
  have hw : (fderiv ℝ F p).det * fderiv ℝ g (F p) (0, 1) =
      (fderiv ℝ F p (1, 0)).1 * fderiv ℝ g (F p) (fderiv ℝ F p (0, 1)) -
        (fderiv ℝ F p (0, 1)).1 * fderiv ℝ g (F p) (fderiv ℝ F p (1, 0)) := by
    simpa [fst] using LinearMap.det_mul_wedge_finTwoProd (fderiv ℝ F p : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
      (fst : (ℝ × ℝ) →ₗ[ℝ] ℝ) (fderiv ℝ g (F p) : (ℝ × ℝ) →ₗ[ℝ] ℝ)
  linear_combination hw - hd

end TauCeti
