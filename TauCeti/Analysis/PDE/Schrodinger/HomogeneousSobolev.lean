/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.PhaseGroup

/-!
# The Schrödinger group on `\dot H^1(E)`

The free Schrödinger group `exp(itΔ)` preserves the gradient norm `‖∇f‖₂`, so it acts on the
homogeneous energy space `\dot H^1(E)`. It is the unitary group `exp(itω(D))` of
`TauCeti.HomogeneousH1.phasePropagator` with the phase `TauCeti.laplacianSymbol`: the Fourier
multiplier with symbol `exp(-4π² i t ‖ξ‖²)`. Its group law, unitarity, strong continuity and
Fourier-side description are the general laws of `TauCeti.HomogeneousH1.phasePropagator`, and
`TauCeti.HomogeneousH1.phaseGroup E TauCeti.laplacianSymbol` is the strongly continuous unitary
group. For `d = dim E ≥ 3` it extends the Schrödinger propagator `TauCeti.schrodingerPropagator`
on `L²` from `\dot H^1 ∩ L² = H¹`, through the Sobolev realization
`TauCeti.HomogeneousH1.sobolevEmbeddingL` with `q = 2d/(d-2)`
(`TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`).

## Main declarations

* `TauCeti.HomogeneousH1.schrodingerPropagator`: the Schrödinger group `exp(itΔ)` on
  `\dot H^1(E)`.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, for the free Schrödinger group on `\dot H^1(ℝ^d)`.
-/

public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

namespace TauCeti.HomogeneousH1

/-- The **Schrödinger group** `exp(itΔ)` on `\dot H^1(E)`: the Fourier multiplier with symbol
`exp(-4π² i t ‖ξ‖²)`. For `dim E ≥ 3` it extends `TauCeti.schrodingerPropagator` from
`\dot H^1 ∩ L²` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`). -/
abbrev schrodingerPropagator (t : ℝ) : HomogeneousH1 E →L[ℂ] HomogeneousH1 E :=
  phasePropagator laplacianSymbol t

theorem schrodingerPropagator_def (t : ℝ) :
    schrodingerPropagator (E := E) t = phasePropagator laplacianSymbol t :=
  (rfl)

end TauCeti.HomogeneousH1
