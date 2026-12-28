/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Derivatives along samples of a function at scaled offsets

Given a function `v : 𝕜 → E`, a point `x` and offsets `o : ι → 𝕜`, the curve
`s ↦ (v (x + oᵢ s))ᵢ` collects the samples of `v` at the points `x + oᵢ s`, for instance the
values of `v` on the stencil of a finite-difference scheme with mesh width `s`. This file computes
the first two derivatives of `s ↦ Φ (v (x + oᵢ s))ᵢ` for a function `Φ` of the samples: the first
derivative is `DΦ (oᵢ v'(x + oᵢ s))ᵢ`, and at `s = 0`, where all samples equal `v x`, its derivative
is `D²Φ ((oᵢ v'(x))ᵢ, (oᵢ v'(x))ᵢ) + DΦ (oᵢ² v''(x))ᵢ`. These are the derivatives that enter Taylor
expansions of truncation errors.

## Main results

* `TauCeti.hasDerivAt_comp_pi_const_add_mul`: the first derivative of `s ↦ Φ (v (x + oᵢ s))ᵢ`.
* `TauCeti.hasDerivAt_fderiv_comp_pi_const_add_mul`: the derivative at `0` of that first
  derivative.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E G ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {v : 𝕜 → E} {x : 𝕜} {o : ι → 𝕜}

/-- The curve of samples `s ↦ (v (x + oᵢ s))ᵢ` has derivative `(oᵢ v'(x + oᵢ s))ᵢ`. -/
theorem hasDerivAt_pi_comp_const_add_mul [Finite ι] {s : 𝕜}
    (hv : ∀ i, DifferentiableAt 𝕜 v (x + o i * s)) :
    HasDerivAt (fun s i ↦ v (x + o i * s)) (fun i ↦ o i • deriv v (x + o i * s)) s :=
  have := Fintype.ofFinite ι
  hasDerivAt_pi.2 fun i ↦ (hv i).hasDerivAt.comp_const_add_mul

/-- The derivative of `s ↦ Φ (v (x + oᵢ s))ᵢ` is `DΦ (oᵢ v'(x + oᵢ s))ᵢ`. -/
theorem hasDerivAt_comp_pi_const_add_mul [Finite ι] {Φ : (ι → E) → G} {s : 𝕜}
    (hΦ : DifferentiableAt 𝕜 Φ fun i ↦ v (x + o i * s))
    (hv : ∀ i, DifferentiableAt 𝕜 v (x + o i * s)) :
    HasDerivAt (fun s ↦ Φ fun i ↦ v (x + o i * s))
      (fderiv 𝕜 Φ (fun i ↦ v (x + o i * s)) fun i ↦ o i • deriv v (x + o i * s)) s := by
  have := Fintype.ofFinite ι
  exact hΦ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi_comp_const_add_mul hv)

/-- At `s = 0`, the derivative of the first derivative `s ↦ DΦ (oᵢ v'(x + oᵢ s))ᵢ` of
`s ↦ Φ (v (x + oᵢ s))ᵢ` is `D²Φ (w, w) + DΦ (oᵢ² v''(x))ᵢ` at the constant state `v x`, with
`w = (oᵢ v'(x))ᵢ`. -/
theorem hasDerivAt_fderiv_comp_pi_const_add_mul [Fintype ι] {Φ : (ι → E) → G}
    (hΦ : ContDiffAt 𝕜 2 Φ fun _ ↦ v x) (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 v y)
    (hv' : DifferentiableAt 𝕜 (deriv v) x) :
    HasDerivAt (fun s ↦ fderiv 𝕜 Φ (fun i ↦ v (x + o i * s)) fun i ↦ o i • deriv v (x + o i * s))
      (fderiv 𝕜 (fderiv 𝕜 Φ) (fun _ ↦ v x) (fun i ↦ o i • deriv v x) (fun i ↦ o i • deriv v x) +
        fderiv 𝕜 Φ (fun _ ↦ v x) fun i ↦ o i ^ 2 • deriv (deriv v) x) 0 := by
  have hx (i : ι) : x + o i * 0 = x := by simp
  have hev : ∀ᶠ s in 𝓝 (0 : 𝕜), ∀ i, DifferentiableAt 𝕜 v (x + o i * s) :=
    eventually_all.2 fun i ↦ ((continuous_const.add (continuous_const.mul continuous_id)).tendsto'
      (0 : 𝕜) x (hx i)).eventually hv
  have hc' : HasDerivAt (fun s i ↦ o i • deriv v (x + o i * s))
      (fun i ↦ o i ^ 2 • deriv (deriv v) x) 0 :=
    hasDerivAt_pi.2 fun i ↦ by
      have h := ((hx i ▸ hv').hasDerivAt.comp_const_add_mul (a := x) (b := o i)).const_smul (o i)
      rwa [smul_smul, ← sq, hx i] at h
  have hΦ0 : ContDiffAt 𝕜 2 Φ fun i ↦ v (x + o i * 0) := by simpa only [hx] using hΦ
  have h := (hΦ0.hasDerivAt_comp_and_fderiv_apply (hev.mono fun s hs ↦
    hasDerivAt_pi_comp_const_add_mul hs) hc').2
  rw [fderiv_clm_apply_const_apply ((hΦ0.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num))] at h
  simpa only [hx] using h

end TauCeti
