/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

/-!
# The Hermite basis of `L²` of the standard Gaussian law on a Euclidean space

`TauCeti.gaussianHermitePiBasis` is a Hilbert basis of `L²` of the product of standard real
Gaussians on `ι → ℝ`. Mathlib's `stdGaussian (EuclideanSpace ℝ ι)` is the image of that product
under `WithLp.toLp 2` (`map_pi_eq_stdGaussian`), so precomposition with the coordinate map
`WithLp.ofLp` is a linear isometric equivalence between the two `L²` spaces. This file transports
the basis along it. The `a`-th vector of the result is, almost everywhere, the product
`x ↦ ∏ i, Heₐᵢ(x i) / √((a i)!)` of normalized probabilists' Hermite polynomials of the
coordinates.

This is the form of the Hermite basis that operators defined on `EuclideanSpace ℝ ι`, such as the
Ornstein–Uhlenbeck semigroup, act on diagonally.

## Main definitions

* `TauCeti.stdGaussianHermiteBasis 𝕜 ι`: the Hermite basis of
  `L²(stdGaussian (EuclideanSpace ℝ ι))`, indexed by multi-indices `ι → ℕ`.

## Main statements

* `TauCeti.coeFn_stdGaussianHermiteBasis`: its vectors are the normalized Hermite products.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial ProbabilityTheory

variable (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι]

/-- The coordinate identification `WithLp.toLp 2` carries the product of standard real Gaussians
to the standard Gaussian law on `EuclideanSpace ℝ ι`. -/
theorem measurePreserving_toLp_pi_gaussianReal :
    MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

/-- The coordinate map `WithLp.ofLp` carries the standard Gaussian law on `EuclideanSpace ℝ ι` to
the product of standard real Gaussians. -/
theorem measurePreserving_ofLp_stdGaussian :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (measurePreserving_toLp_pi_gaussianReal ι).symm (MeasurableEquiv.toLp 2 (ι → ℝ))

/-- **The Hermite basis of `L²` of the standard Gaussian law on `EuclideanSpace ℝ ι`.** It is
`TauCeti.gaussianHermitePiBasis` composed with the coordinate map `WithLp.ofLp`; its `a`-th vector
is the normalized Hermite product of `TauCeti.coeFn_stdGaussianHermiteBasis`. -/
noncomputable def stdGaussianHermiteBasis :
    HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (stdGaussian (EuclideanSpace ℝ ι))) :=
  (gaussianHermitePiBasis 𝕜 ι).mapₗᵢ
    (Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_ofLp_stdGaussian ι)
      (measurePreserving_toLp_pi_gaussianReal ι) (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- **The basis vectors are the normalized Hermite products of the coordinates**: the `a`-th
vector of `TauCeti.stdGaussianHermiteBasis` is almost everywhere
`x ↦ ∏ i, Heₐᵢ(x i) / √((a i)!)`. -/
theorem coeFn_stdGaussianHermiteBasis (a : ι → ℕ) :
    ⇑(stdGaussianHermiteBasis 𝕜 ι a) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun x ↦ ∏ i, (algebraMap ℝ 𝕜)
        (aeval (x i) (hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) := by
  rw [stdGaussianHermiteBasis, HilbertBasis.mapₗᵢ_apply]
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 _ _ _ _).trans
    ((measurePreserving_ofLp_stdGaussian ι).quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaussianHermitePiBasis 𝕜 ι a))

end TauCeti
