/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Discreteness of the integral projective special linear group

`discreteTopology_range_projectiveMap_intCast` shows that integral matrices give a discrete
subgroup of `PSL(2, ℂ)`.
-/

public section

open scoped MatrixGroups

namespace TauCeti.GeneralLinear.Dynamic

/-- The image of `SL(2, ℤ)` under entrywise integer cast followed by the quotient
`SL(2, ℂ) → PSL(2, ℂ)` is a discrete subgroup. -/
theorem discreteTopology_range_projectiveMap_intCast :
    DiscreteTopology (SpecialLinear.projectiveMap 2 (Int.castRingHom ℂ)).range := by
  let f : SL(2, ℤ) →* SL(2, ℂ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
  have hf : Topology.IsEmbedding (f : SL(2, ℤ) → SL(2, ℂ)) :=
    Complex.isClosedEmbedding_intCast.specialLinearGroup_map.toIsEmbedding
  have hpre : (f.range.map q).comap q = f.range :=
    Subgroup.comap_map_eq_self (by
      rw [QuotientGroup.ker_mk']
      exact Matrix.SpecialLinearGroup.center_le_range_map_intCast)
  rw [← MonoidHom.range_comp_of_surjective _ _ (QuotientGroup.mk'_surjective
    (Subgroup.center SL(2, ℤ))), SpecialLinear.projectiveMap_comp_mk', MonoidHom.range_comp]
  have : DiscreteTopology ((f.range.map q).comap q) := by
    rw [hpre]
    exact hf.toHomeomorph.discreteTopology
  exact IsOpenMap.discreteTopology_of_subgroup_comap
    (f := q) QuotientGroup.isOpenMap_coe

end TauCeti.GeneralLinear.Dynamic
