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

This file proves that `π_c` and `Q_c` are smooth functions of `c` in operator norm, for every
Sobolev order `k ≥ 2`
(`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex`,
`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex`).
In particular they and all their derivatives in `c` are bounded over every compact window of
divisors, its collision locus included. On the first rung `H¹ → L²` of the scale the same
statements are
`TauCeti.Vortex.contDiff_orthogonalKerProjection_sobolevGaugeFixedOperator_polynomialVortexLp` and
`TauCeti.Vortex.contDiff_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp`.

The proof composes three facts. The real coordinates `y_c - x_m` depend smoothly on `c`
(`TauCeti.Vortex.SobolevFieldSpace.contDiff_realSubRef_normalizedVortex`), and the gauge-fixed
operator depends analytically on the coordinates of the field
(`TauCeti.Vortex.contDiff_realSobolevGaugeFixedOperator`), so `c ↦ L_c` is smooth. Near a
Fredholm operator that is onto, the orthogonal kernel projection and right inverse are smooth
functions of the operator (`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalKerProjection`,
`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalRightInverse`).

## Main results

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

variable {m k : ℕ} (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) (hk : 2 ≤ k)

include hm in
/-- The gauge-fixed operator at the normalized vortex `y_c` of `A_m^(k+1)` is a smooth function of
the divisor coefficients `c`. -/
private theorem contDiff_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦ realSobolevGaugeFixedOperator f m hk
      ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _) :=
  ((contDiff_realSobolevGaugeFixedOperator hk).of_le le_top).comp
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)

include hm in
/-- The gauge-fixed operator at the normalized vortex `y_c` of `A_m^(k+1)` is Fredholm and onto. -/
private theorem isFredholm_and_surjective_realSobolevGaugeFixedOperator_normalizedVortex
    (c : Fin m → ℂ) :
    (realSobolevGaugeFixedOperator f m hk
        ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)).IsFredholm ∧
      Function.Surjective (realSobolevGaugeFixedOperator f m hk
        ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) := by
  have hmem (j : ℕ) :
      ⇑(SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c) ∈ framedFieldSpace f m j := by
    rw [SobolevFieldSpace.coe_normalizedVortex]
    exact normalizedVortex_mem_framedFieldSpace hm f c j
  have hsol := SobolevFieldSpace.equation_normalizedVortex hm f ((k : ℝ) + 1) c
  exact ⟨isFredholm_realSobolevGaugeFixedOperator hk _ hmem hsol,
    realSobolevGaugeFixedOperator_surjective hk _ hmem hsol⟩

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
  contDiff_iff_contDiffAt.2 fun c ↦ by
    obtain ⟨hF, hs⟩ :=
      isFredholm_and_surjective_realSobolevGaugeFixedOperator_normalizedVortex hm f hk c
    exact (hF.contDiffAt_orthogonalKerProjection continuousRepFieldLp_injective hs).comp c
      (contDiff_realSobolevGaugeFixedOperator_normalizedVortex hm f hk).contDiffAt

/-- **Smoothness of the right inverses on the Sobolev scale.** For `m ≥ 1` and `k ≥ 2`, the right
inverse of the gauge-fixed operator `L_c : (H^(k+1)_ℝ)⁴ → H^k_ℝ × (H^k_ℝ)³` at the normalized
vortex `y_c` with values `L²`-orthogonal to its kernel is a smooth function of the divisor
coefficients `c ∈ ℂᵐ` in operator norm, collisions of zeros included. -/
theorem contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      orthogonalRightInverse (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk
          ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) :=
  contDiff_iff_contDiffAt.2 fun c ↦ by
    obtain ⟨hF, hs⟩ :=
      isFredholm_and_surjective_realSobolevGaugeFixedOperator_normalizedVortex hm f hk c
    exact (hF.contDiffAt_orthogonalRightInverse continuousRepFieldLp_injective hs).comp c
      (contDiff_realSobolevGaugeFixedOperator_normalizedVortex hm f hk).contDiffAt

end TauCeti.Vortex
