/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commensurable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet

/-!
# Finite index in the commensurator, from `PSL(n, ℝ)` to `PGL(n, ℝ)`

The map `PSL(n, ℝ) → PGL(n, ℝ)` is injective and its image has finite index
(`Matrix.ProjGenLinGroup.finiteIndex_range_toPGL`; the index is two in even positive dimension and
one in odd dimension). So if a subgroup `Γ` of `PSL(n, ℝ)` has finite index in its commensurator,
then its image has finite index in its commensurator in `PGL(n, ℝ)`
(`Subgroup.IsFiniteRelIndex.map_commensurator_toPGL`). This is the algebraic half of comparing
commensurators of Fuchsian groups in `PSL(2, ℝ)` and in `PGL(2, ℝ)`; the topological half,
discreteness, is in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DiscreteCommensurator`.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
-/

public section

open Subgroup.Commensurable

namespace Subgroup.IsFiniteRelIndex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a subgroup `Γ` of `PSL(n, ℝ)` has finite index in its commensurator, then its image in
`PGL(n, ℝ)` has finite index in its commensurator there. -/
theorem map_commensurator_toPGL
    {Γ : Subgroup (Matrix.ProjectiveSpecialLinearGroup n ℝ)}
    (hΓ : Γ.IsFiniteRelIndex (commensurator Γ)) :
    (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL).IsFiniteRelIndex
      (commensurator (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL)) :=
  hΓ.map_commensurator Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

end Subgroup.IsFiniteRelIndex
