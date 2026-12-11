/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.Calculus.FDeriv.ConstantDirection
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Functions that are affine along a subspace

A `C²` map `f : E → F` between normed spaces over `ℝ` or `ℂ` is affine along a direction `v`,
that is, `f (x + t • v) = f x + t • f'(x) v` for every point `x` and every scalar `t`, exactly when
its second derivative vanishes on the diagonal `(v, v)` everywhere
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

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- **A `C²` map is affine along a direction exactly when its second derivative vanishes on that
direction.** For `f : E → F` of class `C²` and `v : E`, `f''(x) v v = 0` for every `x` if and only
if `f (x + t • v) = f x + t • f'(x) v` for every `x` and every scalar `t`. -/
theorem forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul (hf : ContDiff 𝕜 2 f) (v : E) :
    (∀ x, fderiv 𝕜 (fderiv 𝕜 f) x v v = 0) ↔
      ∀ x (t : 𝕜), f (x + t • v) = f x + t • fderiv 𝕜 f x v := by
  have hf1 : Differentiable 𝕜 f := hf.differentiable (by simp)
  have hf2 : Differentiable 𝕜 (fderiv 𝕜 f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable (by simp)
  constructor
  · intro h x t
    -- The directional derivative `y ↦ f'(y) v` has zero derivative in the direction `v`, so it is
    -- constant along the line, and then `f` has constant slope there.
    have hconst (s : 𝕜) : fderiv 𝕜 f (x + s • v) v = fderiv 𝕜 f x v := by
      simpa using apply_add_smul_eq_of_fderiv_apply_eq (f := fun y ↦ fderiv 𝕜 f y v)
        (v := v) (w := 0) (fun y ↦ (hf2 y).clm_apply (differentiableAt_const v))
        (fun y ↦ by rw [fderiv_clm_apply (hf2 y) (differentiableAt_const v)]; simp [h]) x s
    simpa using apply_add_smul_eq_of_fderiv_apply_eq (f := fun s : 𝕜 ↦ f (x + s • v)) (v := 1)
      (fun s ↦ (hf1 _).comp s ((differentiableAt_id.smul_const v).const_add x))
      (fun s ↦ by
        rw [fderiv_apply_one_eq_deriv, (hf1 _).deriv_comp_add_smul, hconst]) 0 t
  · exact fun h x ↦ fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul hf.contDiffAt
      (Filter.Eventually.of_forall (h x))

/-- **A `C²` map is affine along a subspace exactly when its second derivative vanishes on that
subspace.** For `f : E → F` of class `C²` and a subspace `L` of `E`, `f''(x) v w = 0` for every `x`
and all `v, w ∈ L` if and only if `f (x + v) = f x + f'(x) v` for every `x` and every `v ∈ L`. -/
theorem forall_fderiv_fderiv_apply_eq_zero_iff_add (hf : ContDiff 𝕜 2 f) (L : Submodule 𝕜 E) :
    (∀ x, ∀ v ∈ L, ∀ w ∈ L, fderiv 𝕜 (fderiv 𝕜 f) x v w = 0) ↔
      ∀ x, ∀ v ∈ L, f (x + v) = f x + fderiv 𝕜 f x v := by
  constructor
  · intro h x v hv
    simpa using (forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul hf v).1
      (fun y ↦ h y v hv v hv) x 1
  · intro h x v hv w hw
    have hdiag : ∀ u ∈ L, fderiv 𝕜 (fderiv 𝕜 f) x u u = 0 := fun u hu ↦
      (forall_fderiv_fderiv_apply_self_eq_zero_iff_add_smul hf u).2
        (fun y t ↦ by rw [h y _ (L.smul_mem t hu), map_smul]) x
    -- Polarize the symmetric second derivative: `f''(v + w)(v + w) = 2 f''(v, w)` here.
    have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w
    have hsum := hdiag (v + w) (L.add_mem hv hw)
    simp only [map_add, add_apply, hdiag v hv, hdiag w hw, zero_add,
      add_zero, hsymm, ← two_smul 𝕜] at hsum
    rw [hsymm]
    exact (smul_eq_zero.1 hsum).resolve_left two_ne_zero

end TauCeti
