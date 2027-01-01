/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Vanishing of cohomology on the fibres of a morphism of relative dimension at most one

Let `f : X ⟶ S` be a morphism of finite type and of relative dimension at most one, and let `N` be a
sheaf of modules on the fibre `X_s` of `f` at a point `s` of `S`, for instance the pullback of a
sheaf of modules on `X`. Then `Hⁿ(X_s, N) = 0` for `n ≥ 2`
(`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one`).

Each fibre is a Noetherian scheme of dimension at most one, so the vanishing is
`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.2.7
  (Grothendieck vanishing).
-/

public section

open AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **Vanishing above dimension one on the fibres.** For a quasi-compact morphism `f : X ⟶ S`
locally of finite type and of relative dimension at most one, a sheaf of
modules `N` on the fibre of `f` at a point `s` of `S` has no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one [LocallyOfFiniteType f]
    [QuasiCompact f] [RelativeDimensionLE 1 f] (s : S)
    (N : (f.fiber s).Modules) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology N n) := by
  have : IsNoetherian (f.fiber s) := isNoetherian_of_finiteType (f.fiberToSpecResidueField s)
  exact subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one N
    (RelativeDimensionLE.topologicalKrullDim_fiber_le s) n hn

end AlgebraicGeometry.Scheme.Hom
