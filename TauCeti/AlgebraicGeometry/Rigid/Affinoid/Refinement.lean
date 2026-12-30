/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Separated
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.CategoryTheory.Sites.IsSheafFor

/-!
# Gluing along refinements of affinoid covers

The sheaf condition for a finite affinoid refinement implies the sheaf condition for the
original family. The intersections with the refinement give finite covers of the members.
-/

public section

open CategoryTheory

namespace TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- If a finite affinoid refinement covers an affinoid subdomain `W` and the coordinate presheaf
satisfies the sheaf condition on it, then the presheaf satisfies the sheaf condition on the
original family.
The intersections with each original member form a finite cover, so separatedness on these
intersections gives uniqueness on that member. -/
theorem isSheafFor_ofArrows_of_refinement
    {ι κ : Type*} [Finite κ] {W : AffinoidSubdomain K A}
    (U : ι → AffinoidSubdomain K A)
    (V : κ → AffinoidSubdomain K A)
    (hU : ∀ i, U i ≤ W)
    (hcov : ∀ x ∈ W, ∃ j, x ∈ V j) (href : ∀ j, ∃ i, V j ≤ U i)
    (hSheaf : (Presieve.ofArrows V fun j ↦
      homOfLE ((href j).elim fun i hij ↦ hij.trans (hU i))).IsSheafFor
      (presheaf ⋙ forget (CommAlgCat K))) :
    (Presieve.ofArrows U fun i ↦ homOfLE (hU i)).IsSheafFor (presheaf ⋙ forget (CommAlgCat K)) := by
  refine Presieve.isSheafFor_ofArrows_of_factorsThru _
    (fun i ↦ Presieve.ofArrows (fun j ↦ U i ⊓ V j) fun _ ↦ homOfLE inf_le_left)
    (fun i ↦ isSeparatedFor_of_finite_cover _ (fun _ ↦ inf_le_left)
      (fun x hx ↦ (hcov x (hU i hx)).imp fun _ hj ↦ (mem_inf _ _ x).mpr ⟨hx, hj⟩) _
      fun j ↦ Presieve.ofArrows.mk j)
    hSheaf ?_ fun i ↦ ?_
  · rintro _ _ ⟨j⟩
    obtain ⟨i, hij⟩ := href j
    exact ⟨U i, homOfLE hij, _, Presieve.ofArrows.mk i, Subsingleton.elim _ _⟩
  · rintro _ _ ⟨j⟩
    exact ⟨V j, homOfLE inf_le_right, _, Presieve.ofArrows.mk j, Subsingleton.elim _ _⟩

end TauCeti.AffinoidSubdomain
