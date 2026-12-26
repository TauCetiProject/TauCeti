/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.WeaklySubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RieszMeasure
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability

/-!
# The Riesz measure of an upper semicontinuous subharmonic function

Let `E` be a finite-dimensional real inner product space with its volume measure, `Ω ⊆ E` open,
and `u : E → [-∞, ∞)` subharmonic on `Ω` in the sense of `TauCeti.ESubharmonicOn`. This file
shows that the real part of `u` is weakly subharmonic on `Ω`
(`TauCeti.ESubharmonicOn.weaklySubharmonicOn_toReal`): it is locally integrable on `Ω` and its
distributional Laplacian is nonnegative there,

`0 ≤ ∫ Δφ * (u x).toReal dx` for every nonnegative test function `φ` on `Ω`.

So the distributional Laplacian of `u` is a positive Radon measure on `Ω`, the **Riesz measure**
`μ_u = TauCeti.rieszMeasure volume Ω (fun x ↦ (u x).toReal)` of `u`, and the API of
`TauCeti.WeaklySubharmonicOn` applies to it:

* `∫ Δφ * (u x).toReal dx = ∫ φ dμ_u` for every test function `φ` on `Ω`
  (`TauCeti.WeaklySubharmonicOn.integral_laplacian_mul_eq_integral_rieszMeasure`), and `μ_u` is
  the only regular measure on `Ω` with this property
  (`TauCeti.WeaklySubharmonicOn.rieszMeasure_eq`);
* for a test function `ψ` on `Ω` with `0 ≤ ψ`, `ψ ≥ 1` on a set `K` and `|Δψ| ≤ C`, the mass
  bound `μ_u(K) ≤ C ∫_{tsupport ψ} |u|` holds
  (`TauCeti.WeaklySubharmonicOn.measureReal_rieszMeasure_le`).

No hypothesis on the connected components of `Ω` is needed. On a component where `u` is finite
somewhere, the real part of `u` is locally integrable and satisfies the sub-mean-value inequality
on balls almost everywhere (`TauCeti.ESubharmonicOn.locallyIntegrableOn`,
`TauCeti.ESubharmonicOn.ae_toReal_le_setAverage_toReal`), which makes its distributional
Laplacian nonnegative (`TauCeti.integral_laplacian_smul_nonneg_of_le_setAverage_ball`). On a
component where `u ≡ -∞`, the real part vanishes and contributes nothing.

This is the measure that enters the Riesz representation of `u` on a ball `B(a, R)` with closure
in `Ω`, `u(x) = P_{a,R}[u](x) - ∫_{B(a,R)} G_{a,R}(x, y) dμ_u(y)`, with `P_{a,R}` the Poisson
integral and `G_{a,R}` the Green function of the ball. For superharmonic functions with values in
`(-∞, ∞]` the same measure, with the opposite sign, is
`TauCeti.IsSuperharmonicOn.integral_laplacian_mul_toReal_eq`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §4.1.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {u : E → EReal}

/-- **An upper semicontinuous subharmonic function has a nonnegative distributional
Laplacian.** If `u : E → [-∞, ∞)` is subharmonic on the open set `Ω`, then its real part is weakly
subharmonic on `Ω`, so its distributional Laplacian is the positive Radon measure
`TauCeti.rieszMeasure volume Ω (fun x ↦ (u x).toReal)`. -/
theorem ESubharmonicOn.weaklySubharmonicOn_toReal (hu : ESubharmonicOn u Ω) :
    WeaklySubharmonicOn volume Ω fun x ↦ (u x).toReal := by
  have hloc := hu.locallyIntegrableOn Ω.isOpen
  refine weaklySubharmonicOn_iff.2 ⟨hloc, fun φ hφ ↦ ?_⟩
  simpa only [smul_eq_mul] using integral_laplacian_smul_nonneg_of_le_setAverage_ball hloc
    (hu.ae_toReal_le_setAverage_toReal Ω.isOpen) hφ

end TauCeti
