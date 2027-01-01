/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp

/-!
# The planar Laplacian under holomorphic maps

The Laplacian `Δ = ∂ₓ² + ∂ᵧ²` of the plane is conformally covariant: if `m` is holomorphic at `z`
and `f` is a real `C²` function near `m z`, then

`Δ (f ∘ m) z = ‖m' z‖² • Δ f (m z)`.

The real derivative of `m` is multiplication by `m' z`, a rotation followed by a dilation by
`‖m' z‖`, so this is a case of the conformal change of variables
`ContDiffAt.laplacian_fun_comp_of_fderiv_eq_smul`. The second derivative of `m` contributes the
term `Df (m z) (Δ m z)`, which vanishes because holomorphic functions are harmonic.

This is the rule by which Möbius transformations of the upper half-plane pass through the
hyperbolic Laplacian; the automorphy factors of a slash action pass through it by the product rule
with a holomorphic factor
(`TauCeti.laplacian_fun_mul_eq_mul_laplacian_add_deriv_mul_conjWirtingerDeriv`).

In particular harmonic functions pull back to harmonic functions under holomorphic maps, which is
what makes harmonicity a notion on Riemann surfaces, independent of the chart.

## Main results

* `TauCeti.laplacian_comp_eq_norm_deriv_sq_smul`: `Δ (f ∘ m) z = ‖m' z‖² • Δ f (m z)` for `m`
  holomorphic at `z`.
* `InnerProductSpace.HarmonicAt.comp_analyticAt`,
  `InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd`: a harmonic function composed with a
  holomorphic map is harmonic.
* `TauCeti.laplacian_comp_add_mul`: the case `Δ (ζ ↦ f (z + a ζ)) = ‖a‖² • (Δ f) (z + a ζ)` of an
  affine map.

## References

* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 4, Section 6.1 (the Laplacian of a
  composition with an analytic function).
-/

public section

open Complex InnerProductSpace Laplacian

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Conformal covariance of the planar Laplacian.** If `m` is holomorphic (complex `C²`) at `z`
and `f` is real `C²` at `m z`, then `Δ (f ∘ m) z = ‖m' z‖² • Δ f (m z)`. -/
theorem laplacian_comp_eq_norm_deriv_sq_smul {f : ℂ → F} {m : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (m z)) (hm : ContDiffAt ℂ 2 m z) :
    Δ (f ∘ m) z = ‖deriv m z‖ ^ 2 • Δ f (m z) := by
  -- The derivative of `m` is a rotation followed by the dilation by `‖m' z‖`.
  have hd : fderiv ℝ m z = ‖deriv m z‖ •
      (rotation (Circle.exp (arg (deriv m z))) : ℂ →L[ℝ] ℂ) := by
    ext1 v
    rw [(hm.differentiableAt (by norm_num)).fderiv_restrictScalars_eq_smul_deriv ℝ v]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (deriv m z)]
    simp [mul_comm, mul_assoc]
  -- The second derivative of `m` enters only through `Δ m z`, which is zero.
  have hΔm : Δ m z = 0 := hm.harmonicAt.2.self_of_nhds
  simpa [hΔm] using! hf.laplacian_fun_comp_of_fderiv_eq_smul (hm.restrict_scalars ℝ) hd

/-- **Harmonic functions pull back under holomorphic maps.** If `f` is harmonic at `m z` and `m` is
holomorphic at `z`, then `f ∘ m` is harmonic at `z`. -/
theorem _root_.InnerProductSpace.HarmonicAt.comp_analyticAt {f : ℂ → F} {m : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (m z)) (hm : AnalyticAt ℂ m z) : HarmonicAt (f ∘ m) z := by
  refine ⟨hf.1.comp z (hm.contDiffAt.restrict_scalars ℝ), ?_⟩
  filter_upwards [hm.continuousAt.eventually hf.eventually, hm.eventually_analyticAt]
    with w hw hmw
  rw [laplacian_comp_eq_norm_deriv_sq_smul hw.1 hmw.contDiffAt, hw.2.self_of_nhds, Pi.zero_apply,
    smul_zero, Pi.zero_apply]

/-- A function harmonic on `s`, composed with a map holomorphic on `t` that sends `t` into `s`, is
harmonic on `t`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd {f : ℂ → F} {m : ℂ → ℂ}
    {s t : Set ℂ} (hf : HarmonicOnNhd f s) (hm : AnalyticOnNhd ℂ m t) (hmt : Set.MapsTo m t s) :
    HarmonicOnNhd (f ∘ m) t :=
  fun z hz ↦ (hf (m z) (hmt hz)).comp_analyticAt (hm z hz)

/-- The Laplacian of an affine reparametrization `ζ ↦ f (z + a ζ)` of a map of the plane is `‖a‖²`
times that of `f`. -/
theorem laplacian_comp_add_mul {f : ℂ → F} {z a ζ : ℂ} (hf : ContDiffAt ℝ 2 f (z + a * ζ)) :
    Δ (fun ζ ↦ f (z + a * ζ)) ζ = ‖a‖ ^ 2 • Δ f (z + a * ζ) := by
  have hd : deriv (fun ζ ↦ z + a * ζ) ζ = a := by simp
  simpa only [hd, Function.comp_def] using
    laplacian_comp_eq_norm_deriv_sq_smul (m := fun ζ ↦ z + a * ζ) hf (by fun_prop)

end TauCeti
