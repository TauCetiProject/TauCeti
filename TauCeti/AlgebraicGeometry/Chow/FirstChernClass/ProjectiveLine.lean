/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# The first Chern class of a twist on the projective line

The degree of the intersection of the first Chern class of `𝒪(m)` with the fundamental class
of the projective line is `m`, including for negative twists. The curve degree formula reduces
this to the difference of Euler characteristics of `𝒪(m)` and `𝒪(0)`.

The intersection operation and projective line degree setting come from the GromovWitten
contributors' [FirstChernClassGeneral](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/FirstChernClassGeneral.lean)
and [ProjectiveLineDegree](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/ProjectiveLineDegree.lean)
(Apache 2.0). The computation uses the Euler degree of the twisting sheaf class.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

/-- On the projective line over a field, `deg (c₁(𝒪(m)) ∩ [ℙ¹]) = m` for every integer `m`. -/
theorem degree_c1_twistingSheaf_projectiveLine (m : ℤ) :
    ChowGroup.degree k (projectiveLine k)
      (c1 k 0 (projectiveLine.twistingSheafClass k m)
        (fundamentalClass (genericPoint_mem_pointsOfDimension_of_isCurveOver k
          (projectiveLine k)))) = m := by
  rw [degree_c1_fundamentalClass, projectiveLine.eulerDegree_twistingSheafClass]

end TauCeti.AlgebraicGeometry.Chow
