/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Topology.Sheaves.SupportedCohomology

/-!
# Sheaves of modules supported at a point

Let `M` be a sheaf of modules on a scheme `X` and `U` an open of `X` containing every point other
than `x`. If `M` vanishes on `U`, then every section of `M` over an open `W` containing `x` glues
with the zero section over `U` to a global section, since `W` and `U` cover `X` and `M` has no
nonzero sections over `W ∩ U` (`CategoryTheory.Sheaf.existsUnique_mem_supportedSections_map_eq`).
So `M` is zero as soon as it has no nonzero global section
(`AlgebraicGeometry.Scheme.Modules.isZero_of_isZero_restrict_of_compl_subset_singleton`). For a
higher direct image along a morphism which is an isomorphism over `U`, this reduces the vanishing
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
  have hstalk (y : X) (hy : y ∈ U) : Subsingleton (M.presheaf.stalk y) :=
    have := (isZero_iff_forall_subsingleton_stalk _).1 hM ⟨y, hy⟩
    (restrictStalkAddEquiv U.ι M ⟨y, hy⟩).symm.injective.subsingleton
  -- `M` has no nonzero section over an open inside `U`, as all its stalks there vanish.
  have hsec (V : X.Opens) (hV : V ≤ U) (s : Γ(M, V)) : s = 0 :=
    TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ V s 0 fun y hy ↦
      (hstalk y (hV hy)).elim _ _
  refine (isZero_iff_forall_subsingleton_stalk M).2 fun y ↦ ?_
  by_cases hy : y ∈ U
  · exact hstalk y hy
  obtain rfl : y = x := hU hy
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  obtain ⟨W, hyW, s, rfl⟩ := M.presheaf.exists_germ_eq t
  -- `s` vanishes off `y`, so it extends by zero to a global section, which vanishes.
  let F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩
  let S : TopologicalSpace.Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have hs : s ∈ F.supportedSections S W :=
    F.mem_supportedSections_iff.2 (hsec (W ⊓ S.compl) (fun _ hz ↦ not_not.mp hz.2) _)
  have hW : ⊤ ≤ W ⊔ S.compl := fun z _ ↦ by
    by_cases hz : z ∈ U
    · exact Or.inr (not_not.mpr hz)
    · exact Or.inl ((hU hz : z = y) ▸ hyW)
  obtain ⟨g, -, hg⟩ := (F.existsUnique_mem_supportedSections_map_eq le_top hW hs).exists
  rw [← hg, Subsingleton.elim g 0, map_zero, map_zero]

end AlgebraicGeometry.Scheme.Modules
