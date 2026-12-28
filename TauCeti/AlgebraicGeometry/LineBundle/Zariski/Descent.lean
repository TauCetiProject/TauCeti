/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Torsor
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# Zariski descent of line bundles

Every torsor under the units on the small Zariski site is the restricted frame torsor of a
line bundle. This follows from the corresponding realization on the big Zariski site and
the comparison of a torsor with the restriction of its pullback.

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

/-- A small Zariski torsor under the restricted multiplicative group is realized by
the restricted frame torsor of an invertible sheaf. -/
theorem exists_invertibleSheaf_nonempty_iso_smallFrameTorsor {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits) :
    ∃ L : InvertibleSheaf S, Nonempty (T ≅ L.obj.smallFrameTorsor) := by
  let G := Scheme.GmGrp S Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology
  let f : S.restrictedZariskiUnits ⟶ S.restrictedZariskiUnits := 𝟙 _
  let P : Sheaf.Torsor G := T.pullback f
  obtain ⟨L, ⟨e⟩⟩ := Scheme.Modules.exists_invertibleSheaf_nonempty_iso_frameTorsor P le_rfl
  exact ⟨L, ⟨Sheaf.Torsor.restrictPullbackIso _ _ T ≪≫
    (Sheaf.Torsor.restrictFunctor _ _ G).mapIso e⟩⟩

end TauCeti.AlgebraicGeometry
