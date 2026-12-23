/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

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

* `TauCeti.stdGaussianHermiteBasis_apply`: its vectors are those of
  `TauCeti.gaussianHermitePiBasis` precomposed with `WithLp.ofLp`.
* `TauCeti.coeFn_stdGaussianHermiteBasis`: its vectors are the normalized Hermite products.
* `TauCeti.stdGaussianHermiteBasis_repr_apply`: the coefficient of `f` on the `a`-th vector is the
  integral of `f` against that normalized Hermite product.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability

variable (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι]

/-- **The Hermite basis of `L²` of the standard Gaussian law on `EuclideanSpace ℝ ι`.** It is
`TauCeti.gaussianHermitePiBasis` composed with the coordinate map `WithLp.ofLp`; its `a`-th vector
is the normalized Hermite product of `TauCeti.coeFn_stdGaussianHermiteBasis`. -/
noncomputable def stdGaussianHermiteBasis :
    HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (stdGaussian (EuclideanSpace ℝ ι))) :=
  (gaussianHermitePiBasis 𝕜 ι).mapₗᵢ
    (Lp.compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_ofLp_stdGaussian
      measurePreserving_toLp_pi_gaussianReal (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- The `a`-th vector of `TauCeti.stdGaussianHermiteBasis` is the `a`-th vector of
`TauCeti.gaussianHermitePiBasis` precomposed with the coordinate map `WithLp.ofLp`. -/
@[simp]
theorem stdGaussianHermiteBasis_apply (a : ι → ℕ) :
    stdGaussianHermiteBasis 𝕜 ι a =
      Lp.compMeasurePreserving WithLp.ofLp measurePreserving_ofLp_stdGaussian
        (gaussianHermitePiBasis 𝕜 ι a) := by
  rw [stdGaussianHermiteBasis, HilbertBasis.mapₗᵢ_apply]
  exact Lp.compMeasurePreservingₗᵢEquiv_apply _ _ _ _ _

/-- **The basis vectors are the normalized Hermite products of the coordinates**: the `a`-th
vector of `TauCeti.stdGaussianHermiteBasis` is almost everywhere
`x ↦ ∏ i, Heₐᵢ(x i) / √((a i)!)`. -/
theorem coeFn_stdGaussianHermiteBasis (a : ι → ℕ) :
    ⇑(stdGaussianHermiteBasis 𝕜 ι a) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun x ↦ ∏ i, (algebraMap ℝ 𝕜)
        (aeval (x i) (hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) := by
  rw [stdGaussianHermiteBasis_apply]
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    (measurePreserving_ofLp_stdGaussian.quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaussianHermitePiBasis 𝕜 ι a))

/-- **The coefficients in the Hermite basis**: the `a`-th coefficient of `f ∈ L²` of the standard
Gaussian law on `EuclideanSpace ℝ ι` is the integral of `f` against the normalized Hermite
product `x ↦ ∏ i, Heₐᵢ(x i) / √((a i)!)`. -/
theorem stdGaussianHermiteBasis_repr_apply (f : Lp 𝕜 2 (stdGaussian (EuclideanSpace ℝ ι)))
    (a : ι → ℕ) :
    (stdGaussianHermiteBasis 𝕜 ι).repr f a =
      ∫ x, (∏ i, (algebraMap ℝ 𝕜)
        (aeval (x i) (hermite (a i)) / Real.sqrt ((a i).factorial : ℝ))) * f x
          ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stdGaussianHermiteBasis 𝕜 ι a] with x hx
  rw [hx, RCLike.inner_apply, map_prod]
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  exact mul_comm _ _

end TauCeti
