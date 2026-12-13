/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.OrthogonalSplitting
public import TauCeti.Analysis.PDE.Vortex.Divisor.RealCoordinates
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.SliceChart

/-!
# Smooth orthogonal splittings of the vortex operator on the Sobolev scale

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has symmetric
coordinates `c`, collisions of zeros included, as a field of the affine Sobolev space
`A_m^(k+1) = x_m + H^(k+1)(ℂ)⁴` (`TauCeti.Vortex.SobolevFieldSpace.normalizedVortex`). For
`k ≥ 2` the gauge-fixed operator at `y_c`,

`L_c = realSobolevGaugeFixedOperator f m hk (y_c - x_m) : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³`,

is Fredholm and onto, with kernel of dimension `2m`
(`TauCeti.Vortex.isFredholm_realSobolevGaugeFixedOperator`,
`TauCeti.Vortex.realSobolevGaugeFixedOperator_surjective`). Gluing vortices into approximate
solutions splits a variation `v ∈ (H^(k+1)_ℝ)⁴` along the kernel of `L_c` and its
`L²`-orthogonal complement,

`v = π_c v + Q_c (L_c v)`,

where `π_c` is the projection onto `ker L_c` along the `L²`-orthogonal complement and `Q_c` the
right inverse of `L_c` with values in that complement
(`ContinuousLinearMap.orthogonalKerProjection`, `ContinuousLinearMap.orthogonalRightInverse`). The
`L²` pairing of real coordinates is read through the `L²` class of their field of continuous
representatives in `L²(ℂ; ℝ⁴)`, an injective bounded map
(`TauCeti.Vortex.continuousRepFieldLp`, `TauCeti.Vortex.continuousRepFieldLp_injective`).

This file proves that along any family of continuous vortices of `A_m^(k+1)`, `k ≥ 2`, lying in
every `A_m^j`, whose real coordinates are `C^n` in a parameter, the kernel projections and right
inverses are `C^n` in that parameter
(`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator`,
`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator`). For the normalized
vortices, `π_c` and `Q_c` are therefore smooth functions of `c` in operator norm, for every Sobolev
order `k ≥ 2`
(`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex`,
`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex`).
In particular they and all their derivatives in `c` are bounded over every compact window of
divisors, its collision locus included. On the first rung `H¹ → L²` of the scale the same
statements are
`TauCeti.Vortex.contDiff_orthogonalKerProjection_sobolevGaugeFixedOperator_polynomialVortexLp` and
`TauCeti.Vortex.contDiff_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp`.

The proof composes three facts. The gauge-fixed operator depends analytically on the coordinates
of the field (`TauCeti.Vortex.contDiff_realSobolevGaugeFixedOperator`), so along a `C^n` family of
fields it is `C^n` in the parameter; the real coordinates `y_c - x_m` depend smoothly on `c`
(`TauCeti.Vortex.SobolevFieldSpace.contDiff_realSubRef_normalizedVortex`). Near a
Fredholm operator that is onto, the orthogonal kernel projection and right inverse are smooth
functions of the operator (`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalKerProjection`,
`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalRightInverse`).

## Main results

* `TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator`,
  `TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator`: along a `C^n`
  family of vortices, the kernel projections and right inverses are `C^n`.
* `TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex`:
  `c ↦ π_c` is smooth.
* `TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex`:
  `c ↦ Q_c` is smooth.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open ContinuousLinearMap
open scoped ContDiff

variable {m k : ℕ}

section Family

variable {f : ContDiffBump (0 : ℝ)} (hk : 2 ≤ k) {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {n : WithTop ℕ∞} {x : X → SobolevFieldSpace f m ((k : ℝ) + 1)}
  (hx : ContDiff ℝ n fun p ↦ (x p).realSubRef (k.cast_add_one_pos (α := ℝ)).le)
  (hmem : ∀ p (j : ℕ), ⇑(x p) ∈ framedFieldSpace f m j) (hsol : ∀ p z, equation (x p) z = 0)
include hx hmem hsol

/-- **Smoothness of the kernel projections along a family of vortices on the Sobolev scale.** For
`k ≥ 2`, along a family of continuous vortices `x p` of `A_m^(k+1)`, lying in `A_m^j` for every
`j`, whose real coordinates are `C^n` in the parameter `p`, the projection of `(H^(k+1)_ℝ)⁴` onto
the kernel of the gauge-fixed operator `L_{x p} : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³` along the
`L²`-orthogonal complement of the kernel is a `C^n` function of `p`, in operator norm. -/
theorem contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator :
    ContDiff ℝ n fun p ↦
      orthogonalKerProjection (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk ((x p).realSubRef _)) :=
  contDiff_iff_contDiffAt.2 fun p ↦
    ((isFredholm_realSobolevGaugeFixedOperator hk _ (hmem p)
        (hsol p)).contDiffAt_orthogonalKerProjection continuousRepFieldLp_injective
        (realSobolevGaugeFixedOperator_surjective hk _ (hmem p) (hsol p))).comp p
      (((contDiff_realSobolevGaugeFixedOperator hk).of_le le_top).comp hx).contDiffAt

/-- **Smoothness of the right inverses along a family of vortices on the Sobolev scale.** For
`k ≥ 2`, along a family of continuous vortices `x p` of `A_m^(k+1)`, lying in `A_m^j` for every
`j`, whose real coordinates are `C^n` in the parameter `p`, the right inverse of the gauge-fixed
operator `L_{x p} : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³` with values `L²`-orthogonal to its kernel is
a `C^n` function of `p`, in operator norm. -/
theorem contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator :
    ContDiff ℝ n fun p ↦
      orthogonalRightInverse (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk ((x p).realSubRef _)) :=
  contDiff_iff_contDiffAt.2 fun p ↦
    ((isFredholm_realSobolevGaugeFixedOperator hk _ (hmem p)
        (hsol p)).contDiffAt_orthogonalRightInverse continuousRepFieldLp_injective
        (realSobolevGaugeFixedOperator_surjective hk _ (hmem p) (hsol p))).comp p
      (((contDiff_realSobolevGaugeFixedOperator hk).of_le le_top).comp hx).contDiffAt

end Family

variable (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) (hk : 2 ≤ k)

/-- **Smoothness of the kernel projections on the Sobolev scale.** For `m ≥ 1` and `k ≥ 2`, the
projection of `(H^(k+1)_ℝ)⁴` onto the kernel of the gauge-fixed operator
`L_c : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³` at the normalized vortex `y_c`, along the
`L²`-orthogonal complement of the kernel, is a smooth function of the divisor coefficients
`c ∈ ℂᵐ` in operator norm, collisions of zeros included. -/
theorem contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      orthogonalKerProjection (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk
          ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) :=
  contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator hk
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)
    (fun c j ↦ SobolevFieldSpace.coe_normalizedVortex hm f _ c ▸
      normalizedVortex_mem_framedFieldSpace hm f c j)
    (SobolevFieldSpace.equation_normalizedVortex hm f _)

/-- **Smoothness of the right inverses on the Sobolev scale.** For `m ≥ 1` and `k ≥ 2`, the right
inverse of the gauge-fixed operator `L_c : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³` at the normalized
vortex `y_c` with values `L²`-orthogonal to its kernel is a smooth function of the divisor
coefficients `c ∈ ℂᵐ` in operator norm, collisions of zeros included. -/
theorem contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      orthogonalRightInverse (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk
          ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) :=
  contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator hk
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)
    (fun c j ↦ SobolevFieldSpace.coe_normalizedVortex hm f _ c ▸
      normalizedVortex_mem_framedFieldSpace hm f c j)
    (SobolevFieldSpace.equation_normalizedVortex hm f _)

end TauCeti.Vortex
