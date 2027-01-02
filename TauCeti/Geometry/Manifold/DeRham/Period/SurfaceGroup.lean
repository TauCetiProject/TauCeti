/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.GroupTheory.SurfaceGroup.Abelianization

/-!
# The first de Rham cohomology of a manifold with a surface group as fundamental group

If the fundamental group of a path-connected manifold `M` is isomorphic to the group of the closed
orientable surface of genus `g`, then `dim H¹_dR(M) = 2 g`
(`TauCeti.finrank_deRhamCohomology_one_of_mulEquiv_orientable`). The first de Rham cohomology
consists of the real characters of the fundamental group (`TauCeti.deRhamCohomology.periodEquiv`),
and a character of the surface group is determined by its values at the `2 g` generators, which are
arbitrary.

This is the form of `b₁ = 2 g` needed where the genus of a surface enters through such an
isomorphism, as in `TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel`.
`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus` is the form in which
`g` is the genus defined by singular homology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 1.2 (the fundamental group of the closed surfaces).
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]

/-- **`dim H¹_dR(M) = 2 g`** for a path-connected manifold `M` whose fundamental group is that of
the closed orientable surface of genus `g`. -/
theorem finrank_deRhamCohomology_one_of_mulEquiv_orientable {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (deRhamCohomology I M 1) = 2 * g :=
  (deRhamCohomology.periodEquiv I M b₀).finrank_eq.trans
    (SurfaceGroup.Orientable.finrank_addMonoidHom_of_mulEquiv (R := ℝ) e)

end TauCeti
