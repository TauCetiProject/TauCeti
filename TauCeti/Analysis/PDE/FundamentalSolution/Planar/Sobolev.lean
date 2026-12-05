/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Sobolev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# The planar Newtonian potential of `Lᵖ` data lies in `W^{2,p}_loc`

Let `G = TauCeti.planarNewtonianKernel`, `G(z) = -(2π)⁻¹ log ‖z‖`, be the Newtonian kernel of the
plane `ℂ`, let `1 < p < ∞` and let `f ∈ Lᵖ(ℂ)` have compact support. This file proves that the
Newtonian potential `G ⋆ f` has second weak derivatives in `Lᵖ` on every bounded open set `U`: it
is the value of an element `w` of `W^{2,p}(U)`, and `w` solves Poisson's equation `-Δw = f`
strongly, the trace of its weak Hessian being `-f` almost everywhere in `U`
(`TauCeti.exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution`). No continuity of `f` is
assumed.

This is dimension two of the regularity half of the constant-coefficient Calderón–Zygmund theory
of the Laplacian. The power-law kernel `TauCeti.newtonianKernel n` covers `n = 1` and `n ≥ 3`
(`TauCeti.exists_wkp_two_value_ae_eq_newtonianKernel_convolution`); in the plane the fundamental
solution is logarithmic. Both are cases of `TauCeti.exists_wkp_two_value_ae_eq_convolution`: the
logarithmic kernel and its derivative are locally integrable
(`TauCeti.locallyIntegrable_planarNewtonianKernel`,
`TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel`), integration by parts against it holds
across the pole (`TauCeti.integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul`), and
`-ΔG = δ` (`TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub`).

On a two-dimensional inner product space `E` identified with `ℂ` by a linear isometry `e`, such as
`ℝ²`, the kernel `G ∘ e` has the same properties: its derivative is locally integrable
(`TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel_comp`) and integration by parts against it
holds across the pole (`TauCeti.integral_fderiv_mul_planarNewtonianKernel_comp_sub`), by the change
of variables `e`. So for `1 ≤ p` and `f ∈ Lᵖ(E)` with compact support the potential `(G ∘ e) ⋆ f`
lies in `W^{1,p}(U)` on every bounded open set `U`, with weak gradient `D(G ∘ e) ⋆ f`
(`TauCeti.exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution`); this is the
regularity in which its trace on the boundary of a Lipschitz domain is defined.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.9.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped Convolution

/-- **The planar Newtonian potential of `Lᵖ` data lies in `W^{2,p}_loc`.** Let `1 < p < ∞` and let
`f ∈ Lᵖ(ℂ)` have compact support. On every bounded open set `U ⊆ ℂ`, the Newtonian potential
`G ⋆ f` of the logarithmic kernel `G(z) = -(2π)⁻¹ log ‖z‖` is the value of an element `w` of
`W^{2,p}(U)`, and `w` solves Poisson's equation `-Δw = f` strongly: the trace of its weak Hessian
is `-f` almost everywhere in `U`. -/
theorem exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution {p : ENNReal}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {f : ℂ → ℝ} (hf : MemLp f p)
    (hfc : HasCompactSupport f) {U : Opens ℂ} (hU : Bornology.IsBounded (U : Set ℂ)) :
    ∃ w : Wkp volume U p 2,
      (Wkp.value 2 w : ℂ → ℝ) =ᵐ[volume.restrict U] planarNewtonianKernel ⋆ f ∧
      (fun x ↦ LinearMap.trace ℝ ℂ (Wkp.iteratedGradient 1 w x)) =ᵐ[volume.restrict U] -f :=
  exists_wkp_two_value_ae_eq_convolution locallyIntegrable_planarNewtonianKernel
    locallyIntegrable_fderiv_planarNewtonianKernel
    (fun _ hg hgc v t ↦ by
      simpa only [mul_comm] using
        integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul (hg.of_le (by simp)) hgc
          v t)
    (fun _ hφ hφc t ↦ integral_laplacian_mul_planarNewtonianKernel_sub (hφ.of_le (by simp)) hφc t)
    hp hp_top hf hfc hU

/-! ### In the coordinates of a linear isometry -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the kernel `G ∘ e` is the derivative of `G` read in the coordinates `e`. -/
private theorem fderiv_planarNewtonianKernel_comp_apply (x v : E) :
    fderiv ℝ (planarNewtonianKernel ∘ e) x v = fderiv ℝ planarNewtonianKernel (e x) (e v) := by
  rw [show fderiv ℝ (planarNewtonianKernel ∘ e) x =
      (fderiv ℝ planarNewtonianKernel (e x)).comp (e.toContinuousLinearEquiv : E →L[ℝ] ℂ) from
    e.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- The derivative of the planar Newtonian kernel in the coordinates of a linear isometry
`e : E ≃ ℂ` is locally integrable. -/
theorem locallyIntegrable_fderiv_planarNewtonianKernel_comp :
    LocallyIntegrable (fderiv ℝ (planarNewtonianKernel ∘ e)) := by
  have h := locallyIntegrable_fderiv_planarNewtonianKernel
  rw [← e.measurePreserving.map_eq] at h
  refine ((locallyIntegrable_map_homeomorph e.toHomeomorph).1 h).mono
    (measurable_fderiv ℝ _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [fderiv_planarNewtonianKernel_comp_apply, ← e.norm_map v]
  exact (fderiv ℝ planarNewtonianKernel (e x)).le_opNorm (e v)

/-- **Integration by parts against the planar Newtonian kernel in isometric coordinates.** For a
linear isometry `e : E ≃ ℂ` and a `C¹` function `g` with compact support on `E`,
`∫ ∂ᵥg (x) (G ∘ e)(x - t) dx = -∫ g(x) ∂ᵥ(G ∘ e)(x - t) dx`, although `G ∘ e` is singular at the
origin. -/
theorem integral_fderiv_mul_planarNewtonianKernel_comp_sub {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v t : E) :
    ∫ x, fderiv ℝ g x v * (planarNewtonianKernel ∘ e) (x - t) =
      -∫ x, g x * fderiv ℝ (planarNewtonianKernel ∘ e) (x - t) v := by
  have h := integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul
    (hg.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph) (e v) (e t)
  rw [← integral_comp e, ← integral_comp e] at h
  have hd (x : E) : fderiv ℝ (g ∘ e.symm) (e x) (e v) = fderiv ℝ g x v := by
    rw [show fderiv ℝ (g ∘ e.symm) (e x) =
        (fderiv ℝ g (e.symm (e x))).comp (e.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E) from
      e.symm.toContinuousLinearEquiv.comp_right_fderiv]
    simp
  simp only [hd, Function.comp_apply, e.symm_apply_apply, ← map_sub] at h
  simp only [Function.comp_apply, fderiv_planarNewtonianKernel_comp_apply]
  simpa only [mul_comm] using h

/-- **The planar Newtonian potential of `Lᵖ` data in isometric coordinates lies in `W^{1,p}_loc`.**
Let `e : E ≃ ℂ` be a linear isometry, let `1 ≤ p` and let `f ∈ Lᵖ(E)` have compact support. On
every bounded open set `U ⊆ E`, the Newtonian potential `(G ∘ e) ⋆ f` is the value of an element `u`
of `W^{1,p}(U)` whose weak gradient is the potential `D(G ∘ e) ⋆ f` of the derivative of the
kernel. -/
theorem exists_w1p_value_gradient_ae_eq_planarNewtonianKernel_comp_convolution {p : ENNReal}
    [Fact (1 ≤ p)] {f : E → ℝ} (hf : MemLp f p) (hfc : HasCompactSupport f) {U : Opens E}
    (hU : Bornology.IsBounded (U : Set E)) :
    ∃ u : W1p volume U p, W1p.value u =ᵐ[volume.restrict U] (planarNewtonianKernel ∘ e) ⋆ f ∧
      W1p.gradient u =ᵐ[volume.restrict U] fun x ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (planarNewtonianKernel ∘ e) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] f)
          x) :=
  exists_w1p_value_gradient_ae_eq_convolution (locallyIntegrable_planarNewtonianKernel_comp e)
    (locallyIntegrable_fderiv_planarNewtonianKernel_comp e)
    (fun _ hg hgc v t ↦
      integral_fderiv_mul_planarNewtonianKernel_comp_sub e (hg.of_le (by simp)) hgc v t)
    hf hfc hU

end LinearIsometryEquiv

end TauCeti
