/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# The distributional Laplacian of the fundamental solution on an inner product space

Let `F` be a real inner product space of dimension two or three and `Φ` the fundamental solution
of the Laplace equation on `F` (`TauCeti.laplaceFundamentalSolution`). This file proves
`-Δ Φ(· - a) = δ_a` in the sense of distributions: for every compactly supported `C²` function
`f`,

`∫ Δf(z) Φ(z - a) dz = -f a`.

A linear isometry onto `ℂ` or `ℝ³` carries `Φ` to the planar or the three-dimensional Newtonian
kernel, preserves the volume and commutes with the Laplacian, so the identity follows from the
ones for these two kernels.

## Main results

* `TauCeti.integral_laplacian_mul_laplaceFundamentalSolution_sub`: `-Δ Φ(· - a) = δ_a`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §6.1 (the fundamental solution).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Module
open scoped Laplacian

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

/-- If `Φ = k ∘ e` for a linear isometry `e` and `-Δ k(· - e a) = δ` against compactly supported
`C²` functions, then the same holds for `Φ` with pole `a`. -/
private theorem integral_laplacian_mul_comp_sub (e : F ≃ₗᵢ[ℝ] G) {k : G → ℝ} {Φ : F → ℝ}
    (hΦ : ∀ z, Φ z = k (e z)) {a : F}
    (hk : ∀ g : G → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      ∫ w, Δ g w * k (w - e a) = -g (e a))
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ z, Δ f z * Φ (z - a) = -f a := by
  have h := hk (f ∘ e.symm) (hf.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph)
  rw [laplacian_comp_linearIsometryEquiv_right,
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding] at h
  simpa [hΦ] using h

/-- **The distributional Laplacian of the fundamental solution** in the plane and in space:
`-Δ Φ(· - a) = δ_a`, that is, `∫ Δf(z) Φ(z - a) dz = -f a` for every compactly supported `C²`
function `f`. -/
theorem integral_laplacian_mul_laplaceFundamentalSolution_sub
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {f : F → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (a : F) :
    ∫ z, Δ f z * laplaceFundamentalSolution F (z - a) = -f a := by
  rcases hF with hF | hF
  · let e : F ≃ₗᵢ[ℝ] ℂ :=
      LinearIsometryEquiv.ofFinrankEq (hF.trans Complex.finrank_real_complex.symm)
    exact integral_laplacian_mul_comp_sub e (laplaceFundamentalSolution_eq_planarNewtonianKernel e)
      (fun g hg hgc ↦ integral_laplacian_mul_planarNewtonianKernel_sub hg hgc (e a)) hf hc
  · let e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearIsometryEquiv.ofFinrankEq (hF.trans finrank_euclideanSpace_fin.symm)
    exact integral_laplacian_mul_comp_sub e
      (laplaceFundamentalSolution_eq_newtonianKernel_three e)
      (fun g hg hgc ↦ integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num)
        hg hgc (e a)) hf hc

end TauCeti
