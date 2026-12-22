/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor
public import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.Comparison
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict

/-!
# Frame torsors on the small Zariski site

The frame torsor of an invertible module, restricted to the small Zariski site of opens.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} (M : S.Modules) [SheafOfModules.isInvertible S M]

/-- The frame torsor of an invertible module restricted to the opens. -/
abbrev smallFrameTorsor : Sheaf.Torsor S.restrictedZariskiUnits :=
  (frameTorsor M Scheme.zariskiTopology_le_fpqcTopology le_rfl).restrict
    (Opens.grothendieckTopology S) S.restrictFunctor

end AlgebraicGeometry.Scheme.Modules
