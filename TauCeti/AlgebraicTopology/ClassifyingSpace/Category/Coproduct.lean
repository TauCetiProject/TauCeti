/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coproduct
public import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Classifying spaces of disjoint unions

The classifying space of a disjoint union of small categories is canonically homeomorphic to the
topological disjoint union of their classifying spaces. This carries each realized summand
inclusion to its topological inclusion. The comparison uses preservation of coproducts by the
nerve and by geometric realization, the left adjoint of the singular simplicial set functor.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CategoryTheory.classifyingSpace

variable {I : Type u} (C : I → Type u) [∀ i, SmallCategory (C i)]

/-- The classifying space of the sigma category is the disjoint union of the classifying spaces. -/
noncomputable def sigmaHomeomorph :
    classifyingSpace (Σ i, C i) ≃ₜ (Σ i, classifyingSpace (C i)) := by
  let h := isColimitCofanMkObjOfIsColimit classifyingSpaceFunctor _ _ (Sigma.isColimitCofan C)
  exact TopCat.homeoOfIso (h.coconePointUniqueUpToIso
    (TopCat.sigmaCofanIsColimit fun i ↦ classifyingSpace (C i)))

/-- Under `sigmaHomeomorph`, a realized summand inclusion is the inclusion into the corresponding
summand of the topological disjoint union. -/
@[simp]
theorem sigmaHomeomorph_incl (i : I) (x : classifyingSpace (C i)) :
    sigmaHomeomorph C ((Sigma.incl (C := C) i).classifyingSpaceMap x) = ⟨i, x⟩ := by
  let h := isColimitCofanMkObjOfIsColimit classifyingSpaceFunctor _ _ (Sigma.isColimitCofan C)
  exact ConcreteCategory.congr_hom
    (h.comp_coconePointUniqueUpToIso_hom
      (TopCat.sigmaCofanIsColimit fun j ↦ classifyingSpace (C j)) ⟨i⟩) x

/-- The inverse comparison is the realized inclusion on each summand. -/
@[simp]
theorem sigmaHomeomorph_symm_apply (i : I) (x : classifyingSpace (C i)) :
    (sigmaHomeomorph C).symm ⟨i, x⟩ = (Sigma.incl (C := C) i).classifyingSpaceMap x :=
  (sigmaHomeomorph C).injective (by simp)

end TauCeti.CategoryTheory.classifyingSpace
