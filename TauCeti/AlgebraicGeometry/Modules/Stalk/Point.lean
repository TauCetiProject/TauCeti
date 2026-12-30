/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.Topology.Sheaves.SupportedCohomology

/-!
# Sheaves of modules supported at a point

Let `M` be a sheaf of modules on a scheme `X` and `U` an open of `X` containing every point other
than `x`. If `M` vanishes on `U`, then every section of `M` over an open `W` containing `x` glues
with the zero section over `U` to a global section, since `W` and `U` cover `X` and `M` has no
nonzero sections over `W ∩ U` (`CategoryTheory.Sheaf.existsUnique_mem_supportedSections_map_eq`).
So `M` is zero as soon as it has no nonzero global section
(`AlgebraicGeometry.Scheme.Modules.isZero_of_isZero_restrict_of_compl_subset_singleton`). For a
higher direct image along a morphism which is affine over `U`, this reduces the vanishing
of the sheaf to that of its global sections.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **A sheaf of modules supported at a point vanishes when its global sections do.** Let `U` be an
open of `X` containing every point other than `x`. A sheaf of modules `M` on `X` whose restriction
to `U` is zero and which has no nonzero global section is zero. -/
theorem isZero_of_isZero_restrict_of_compl_subset_singleton (M : X.Modules) {U : X.Opens} {x : X}
    (hU : (U : Set X)ᶜ ⊆ {x}) (hM : IsZero (M.restrict U.ι)) [Subsingleton Γ(M, ⊤)] :
    IsZero M := by
  -- `M` has no nonzero section over an open inside `U`.
  have hsec := (isZero_restrict_iff M U).1 hM
  refine (isZero_iff_subsingleton_sections M).2 fun W ↦ ?_
  by_cases hxW : x ∈ W
  swap
  · exact hsec W fun z hz ↦ by_contra fun hzU ↦ hxW ((hU hzU : z = x) ▸ hz)
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  -- `s` vanishes off `x`, so it extends by zero to a global section, which vanishes.
  let F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩
  let S : TopologicalSpace.Closeds X := U.compl
  have hSU : S.compl = U := TopologicalSpace.Opens.compl_compl U
  have hs : s ∈ F.supportedSections S W :=
    F.mem_supportedSections_iff.2 ((hsec _ (inf_le_right.trans hSU.le)).elim _ _)
  have hW : ⊤ ≤ W ⊔ S.compl := fun z _ ↦ by
    by_cases hz : z ∈ U
    · exact Or.inr (hSU.ge hz)
    · exact Or.inl ((hU hz : z = x) ▸ hxW)
  obtain ⟨g, -, hg⟩ := (F.existsUnique_mem_supportedSections_map_eq le_top hW hs).exists
  rw [← hg, Subsingleton.elim g 0, map_zero]

end AlgebraicGeometry.Scheme.Modules
