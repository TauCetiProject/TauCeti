/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commensurable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Topology
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Discreteness of the commensurator, from `PSL(n, ℝ)` to `PGL(n, ℝ)`

For a subgroup `Γ` of `PSL(n, ℝ)`, the commensurator in `PGL(n, ℝ)` of the image of `Γ` meets the
image of `PSL(n, ℝ)` in the image of the commensurator of `Γ`
(`Subgroup.Commensurable.map_commensurator`). The map `PSL(n, ℝ) → PGL(n, ℝ)` is an open
injective homomorphism (`Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL`), so if the
commensurator of `Γ` is discrete, then so is the commensurator of its image
(`Matrix.ProjectiveSpecialLinearGroup.discreteTopology_commensurator_map_toPGL`). This is the
topological half of comparing commensurators of Fuchsian groups in `PSL(2, ℝ)` and in `PGL(2, ℝ)`.
The algebraic half, finite index, is `Subgroup.IsFiniteRelIndex.map_commensurator` applied to
`Matrix.ProjectiveSpecialLinearGroup.toPGL_injective`: its hypothesis on the range of `toPGL` is
the instance `Matrix.ProjectiveSpecialLinearGroup.isFiniteRelIndex_range_toPGL` from
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet`.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, §33.
-/

public section

open Subgroup.Commensurable

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If the commensurator of a subgroup `Γ` of `PSL(n, ℝ)` is discrete, then so is the
commensurator in `PGL(n, ℝ)` of the image of `Γ`. -/
theorem discreteTopology_commensurator_map_toPGL {Γ : Subgroup (ProjectiveSpecialLinearGroup n ℝ)}
    [DiscreteTopology (commensurator Γ)] :
    DiscreteTopology (commensurator (Γ.map toPGL)) := by
  have : DiscreteTopology ((commensurator (Γ.map toPGL)).comap toPGL) := by
    rwa [comap_commensurator_map toPGL_injective]
  exact isOpenMap_toPGL.discreteTopology_of_subgroup_comap

end Matrix.ProjectiveSpecialLinearGroup
