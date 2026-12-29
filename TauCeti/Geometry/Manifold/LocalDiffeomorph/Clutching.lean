/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.VectorBundle.Complex.Clutching
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Clutching numbers of tangent bundles under local biholomorphisms

The tangent bundle of a complex manifold modelled on a finite-dimensional complex vector space is a
complex vector bundle, so it has a clutching number homomorphism `π₂(M, x) → ℤ`
(`TauCeti.clutchingNumberHom`), the first Chern number `c₁(TM)` read on spheres. This file shows
that a local biholomorphism `f : M → N` preserves it: the clutching number of `TN` on the image
`f_* a` of a class `a ∈ π₂(M, x)` is the clutching number of `TM` on `a`
(`IsLocalDiffeomorph.clutchingNumberHom_tangentSpace_map`). Indeed the differentials of `f` are
complex-linear isomorphisms `T_x M ≃ T_{f x} N`, and they form the tangent map, which is
continuous on total spaces; the naturality of clutching numbers
(`TauCeti.clutchingNumberHom_map_of_continuousLinearEquiv`) then applies.

This transports first Chern numbers between biholomorphic models of one complex manifold, for
instance from complex projective space to the symmetric powers of the Riemann sphere.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number by clutching and its naturality).
-/

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace IsLocalDiffeomorph

variable {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]
  {n : WithTop ℕ∞} {f : M → N}

/-- **Local biholomorphisms preserve first Chern numbers.** Let `f : M → N` be a `C^n` local
biholomorphism of complex manifolds, `n ≠ 0`. The clutching number of the tangent bundle of `N`
on the image `f_* a ∈ π₂(N, y)` of a class `a ∈ π₂(M, x)`, with `f x = y`, is the clutching
number of the tangent bundle of `M` on `a`. -/
theorem clutchingNumberHom_tangentSpace_map (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') n f)
    (hn : n ≠ 0) {x : M} {y : N} (hfx : f x = y) (a : π_ 2 M x) :
    TauCeti.clutchingNumberHom E' (TangentSpace 𝓘(ℂ, E')) y
        (.ofMul (HomotopyGroup.map ⟨f, hf.contMDiff.continuous⟩ hfx a)) =
      TauCeti.clutchingNumberHom E (TangentSpace 𝓘(ℂ, E)) x (.ofMul a) :=
  TauCeti.clutchingNumberHom_map_of_continuousLinearEquiv ⟨f, hf.contMDiff.continuous⟩
    (fun x ↦ (hf x).mfderivToContinuousLinearEquiv hn)
    (hf.contMDiff.continuous_tangentMap (ENat.one_le_iff_ne_zero_withTop.2 hn)) hfx a

end IsLocalDiffeomorph
