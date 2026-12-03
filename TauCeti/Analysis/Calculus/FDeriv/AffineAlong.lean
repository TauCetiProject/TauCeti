/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Functions that are affine along a subspace

A `C²` map `f : E → F` between real normed spaces is affine along a direction `v`, that is,
`f (x + t • v) = f x + t • f'(x) v` for every point `x` and every real `t`, exactly when its second
derivative vanishes on the diagonal `(v, v)` everywhere
(`TauCeti.forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul`). Along a subspace `L`, by
polarization of the symmetric second derivative, `f` is affine along `L`, that is,
`f (x + v) = f x + f'(x) v` for every `x` and every `v ∈ L`, exactly when its second derivative
vanishes on `L × L` everywhere (`TauCeti.forall_fderiv_fderiv_apply_eq_zero_iff_add`).

For `E = Q × Q'` and `L = {0} × Q'` this says that `f (q, p)` is affine in `p` for each fixed `q`;
it is the analytic input to the classification of the observables of the vertical polarization
of a cotangent space as the functions affine in the momenta.

Both statements are global and need `f` to be `C²`: the totalized second derivative of a
function whose derivative is nowhere differentiable vanishes identically.
-/

public section

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- Along the line `s ↦ x + s • v`, the directional derivative `s ↦ f'(x + s • v) v` of a map
with differentiable derivative has derivative `f''(x + s • v) v v`. -/
private theorem hasDerivAt_fderiv_apply_add_smul (hf : Differentiable ℝ (fderiv ℝ f))
    (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + s • v) v v) s := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt s
    ((hf (x + s • v)).hasFDerivAt.comp_hasDerivAt s hline)

/-- Along the line `s ↦ x + s • v`, a differentiable map has derivative `f'(x + s • v) v`. -/
private theorem hasDerivAt_apply_add_smul (hf : Differentiable ℝ f) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + s • v) v) s := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  exact (hf (x + s • v)).hasFDerivAt.comp_hasDerivAt s hline

/-- **A `C²` map is affine along a direction exactly when its second derivative vanishes on that
direction.** For `f : E → F` of class `C²` and `v : E`, `f''(x) v v = 0` for every `x` if and only
if `f (x + t • v) = f x + t • f'(x) v` for every `x` and every real `t`. -/
theorem forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul (hf : ContDiff ℝ 2 f) (v : E) :
    (∀ x, fderiv ℝ (fderiv ℝ f) x v v = 0) ↔
      ∀ x (t : ℝ), f (x + t • v) = f x + t • fderiv ℝ f x v := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable (by simp)
  constructor
  · intro h x t
    -- The directional derivative is constant along the line, so `f` has constant slope there.
    have hconst (s : ℝ) : fderiv ℝ f (x + s • v) v = fderiv ℝ f x v := by
      simpa using is_const_of_deriv_eq_zero
        (fun s ↦ (hasDerivAt_fderiv_apply_add_smul hf2 x v s).differentiableAt)
        (fun s ↦ by rw [(hasDerivAt_fderiv_apply_add_smul hf2 x v s).deriv, h]) s 0
    have hk (s : ℝ) : HasDerivAt (fun s : ℝ ↦ f (x + s • v) - s • fderiv ℝ f x v) 0 s := by
      simpa [hconst s] using (hasDerivAt_apply_add_smul hf1 x v s).fun_sub
        ((hasDerivAt_id s).smul_const (fderiv ℝ f x v))
    have := is_const_of_deriv_eq_zero (fun s ↦ (hk s).differentiableAt) (fun s ↦ (hk s).deriv) t 0
    simp only [zero_smul, add_zero, sub_zero] at this
    rw [← this, sub_add_cancel]
  · exact fun h x ↦ fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul hf.contDiffAt
      (Filter.Eventually.of_forall (h x))

/-- **A `C²` map is affine along a subspace exactly when its second derivative vanishes on that
subspace.** For `f : E → F` of class `C²` and a subspace `L` of `E`, `f''(x) v w = 0` for every `x`
and all `v, w ∈ L` if and only if `f (x + v) = f x + f'(x) v` for every `x` and every `v ∈ L`. -/
theorem forall_fderiv_fderiv_apply_eq_zero_iff_add (hf : ContDiff ℝ 2 f) (L : Submodule ℝ E) :
    (∀ x, ∀ v ∈ L, ∀ w ∈ L, fderiv ℝ (fderiv ℝ f) x v w = 0) ↔
      ∀ x, ∀ v ∈ L, f (x + v) = f x + fderiv ℝ f x v := by
  constructor
  · intro h x v hv
    simpa using (forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul hf v).1
      (fun y ↦ h y v hv v hv) x 1
  · intro h x v hv w hw
    have hdiag : ∀ u ∈ L, fderiv ℝ (fderiv ℝ f) x u u = 0 := fun u hu ↦
      (forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul hf u).2
        (fun y t ↦ by rw [h y _ (L.smul_mem t hu), map_smul]) x
    -- Polarize the symmetric second derivative: `f''(v + w)(v + w) = 2 f''(v, w)` here.
    have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w
    have hsum := hdiag (v + w) (L.add_mem hv hw)
    simp only [map_add, add_apply, hdiag v hv, hdiag w hw, zero_add,
      add_zero, hsymm, ← two_smul ℝ] at hsum
    rw [hsymm]
    exact (smul_eq_zero.1 hsum).resolve_left two_ne_zero

end TauCeti
