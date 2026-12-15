/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.FourierMultiplier

/-!
# A potential whose Hessian is given by Riesz transforms, in every dimension

Let `f` be smooth with compact support on `ℝ^{n+1}`. This file shows that `f` has a smooth
potential `P`, `-ΔP = f`, whose second derivatives are the Riesz transforms of `f`:

`D²P(v, w) = R_v R_w f` almost everywhere, for all `v, w`

(`TauCeti.exists_contDiff_laplacian_eq_neg_and_rieszTransform_ae_eq`). The potential is the
Newtonian potential `Gₙ ⋆ f` in dimension one and in dimension at least three, and the logarithmic
potential with kernel `-(2π)⁻¹ log ‖x‖` in dimension two; the identity is
`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_newtonianKernel` and
`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp` respectively. The
Riesz transforms act on complex-valued functions. The potentials are convolutions with real
kernels, which commute with the inclusion `ℝ → ℂ`
(`ContinuousLinearMap.convolution_lsmul_comp_comm`), so the Hessian of the real potential, read
as a complex function, is the Hessian of the complex one.

A smooth function `u` with `-Δu = f` on an open set `Ω` differs from `P` there by a harmonic
function, so this gives `D²u = R R f + D²(u - P)` on `Ω`: the second derivatives of every solution
are Riesz transforms of the data, up to the Hessian of a harmonic function.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 9.4.
-/

public section

open MeasureTheory
open scoped ContDiff Convolution Laplacian

namespace TauCeti

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- If `f` is continuous with compact support, `K` is locally integrable, `K ⋆ f` is smooth and
the Hessian of the complex potential `K ⋆ (f : ℂ)` is given by Riesz transforms, then so is the
Hessian of `K ⋆ f`, read as a complex function. -/
private theorem rieszTransform_ae_eq_of_convolution_ofReal
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : LocallyIntegrable K) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hKf : ContDiff ℝ ∞ (K ⋆ f))
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    {v w : EuclideanSpace ℝ (Fin (n + 1))}
    (hKF : rieszTransform ℂ v (rieszTransform ℂ w F) =ᵐ[volume]
      fun x => iteratedFDeriv ℝ 2 (K ⋆ fun y => (f y : ℂ)) x ![v, w]) :
    rieszTransform ℂ v (rieszTransform ℂ w F) =ᵐ[volume]
      fun x => (iteratedFDeriv ℝ 2 (K ⋆ f) x ![v, w] : ℂ) := by
  have hcomp : (K ⋆ fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ (K ⋆ f) := funext fun x =>
    Complex.ofRealCLM.convolution_lsmul_comp_comm
      (hfc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hK hf x)
  filter_upwards [hKF] with x hx
  rw [hx, hcomp, Complex.ofRealCLM.iteratedFDeriv_comp_left hKf.contDiffAt (by simp)]
  simp

/-- **A potential whose Hessian is given by Riesz transforms, in every dimension.** Let `f` be
smooth with compact support on `ℝ^{n+1}`, and let `F ∈ L²(ℝ^{n+1}; ℂ)` be `f` read as a complex
function. There is a smooth `P` with `-ΔP = f` whose second derivatives are Riesz transforms of
`f`:

`D²P(v, w) = R_v R_w F` almost everywhere, for all `v, w`.

`P` is the Newtonian potential of `f`, with the kernel `-(2π)⁻¹ log ‖x‖` in dimension two. Some
normalisation of `P` at infinity is needed: adding the harmonic polynomial `x₁ x₂` to `P` keeps
`-ΔP = f` and changes `D²P(e₁, e₂)` by `1`. -/
theorem exists_contDiff_laplacian_eq_neg_and_rieszTransform_ae_eq (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))}
    (hF : F =ᵐ[volume] fun x => (f x : ℂ)) :
    ∃ P : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ P ∧ Δ P = -f ∧
      ∀ v w : EuclideanSpace ℝ (Fin (n + 1)),
        rieszTransform ℂ v (rieszTransform ℂ w F) =ᵐ[volume]
          fun x => (iteratedFDeriv ℝ 2 P x ![v, w] : ℂ) := by
  have hfC : ContDiff ℝ ∞ fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have hfcC : HasCompactSupport fun x => (f x : ℂ) := hfc.comp_left Complex.ofReal_zero
  -- `F` is the `L²` class of the complex datum.
  have hFeq : F = (hfC.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hfcC).toLp
      (fun x => (f x : ℂ)) :=
    Lp.ext (hF.trans (MemLp.coeFn_toLp _).symm)
  rcases eq_or_ne n 1 with rfl | hn
  · -- In dimension two, the logarithmic potential in the coordinates of `ℂ`.
    let e : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hP := contDiff_planarNewtonianKernel_comp_convolution e hf hfc
    refine ⟨_, hP, laplacian_planarNewtonianKernel_comp_convolution e (hf.of_le (by simp)) hfc,
      fun v w => rieszTransform_ae_eq_of_convolution_ofReal
        (locallyIntegrable_planarNewtonianKernel_comp e) hf.continuous hfc hP ?_⟩
    rw [hFeq]
    exact coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp e hfC hfcC v w
  · -- In every other dimension, the Newtonian potential.
    have hn' : n + 1 = 1 ∨ 3 ≤ n + 1 := by omega
    have hP := contDiff_newtonianKernel_convolution (n := n + 1) hf hfc
    refine ⟨_, hP, laplacian_newtonianKernel_convolution (by omega) (by omega)
      (hf.of_le (by simp)) hfc, fun v w => rieszTransform_ae_eq_of_convolution_ofReal
        (locallyIntegrable_newtonianKernel (n + 1)) hf.continuous hfc hP ?_⟩
    rw [hFeq]
    exact coeFn_rieszTransform_rieszTransform_toLp_newtonianKernel hn' hfC hfcC v w

end TauCeti
