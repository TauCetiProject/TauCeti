/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The union of two relabelled complexes

Two abstract simplicial complexes `A` on `α` and `B` on `β`, relabelled along vertex maps
`fA : α → V` and `fB : β → V` whose ranges together cover `V`, have as faces together an abstract
simplicial complex on `V`: `AbstractSimplicialComplex.mapSupMap`. Its underlying precomplex is the
supremum `A.map fA ⊔ B.map fB` of the two relabellings, and the covering hypothesis supplies the
singletons. This is how two complexes are glued along the vertices they share once relabelled.
-/

public section

open Set

namespace AbstractSimplicialComplex

variable {α β V : Type*} [DecidableEq V] (A : AbstractSimplicialComplex α)
  (B : AbstractSimplicialComplex β) (fA : α → V) (fB : β → V)

/-- The complex on `V` of the faces of `A` and of `B`, relabelled along vertex maps `fA` and `fB`
whose ranges cover `V`. -/
def mapSupMap (hcover : ∀ v, v ∈ range fA ∨ v ∈ range fB) : AbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    (A.toPreAbstractSimplicialComplex.map fA ⊔ B.toPreAbstractSimplicialComplex.map fB) (by
      intro v
      rcases hcover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨{a}, A.singleton_mem a, Finset.image_singleton fA a⟩
      · exact Or.inr ⟨{b}, B.singleton_mem b, Finset.image_singleton fB b⟩)

variable {A B fA fB}

/-- A face of the union of two relabelled complexes is a relabelled face of one of them. This
holds by definition: `toAbstractSimplicialComplex` preserves faces, and the supremum takes their
set union. -/
@[simp]
theorem mem_mapSupMap_iff {hcover : ∀ v, v ∈ range fA ∨ v ∈ range fB} {σ : Finset V} :
    σ ∈ A.mapSupMap B fA fB hcover ↔
      σ ∈ A.toPreAbstractSimplicialComplex.map fA ∨ σ ∈ B.toPreAbstractSimplicialComplex.map fB :=
  Iff.rfl

variable (A B fA fB)

/-- The faces of `A`, relabelled along `fA`, are faces of the union. This is `le_sup_left` by
definition: `toAbstractSimplicialComplex` preserves the underlying precomplex. -/
theorem map_le_mapSupMap_left (hcover : ∀ v, v ∈ range fA ∨ v ∈ range fB) :
    A.toPreAbstractSimplicialComplex.map fA ≤
      (A.mapSupMap B fA fB hcover).toPreAbstractSimplicialComplex :=
  le_sup_left

/-- The faces of `B`, relabelled along `fB`, are faces of the union. This is `le_sup_right` by
definition: `toAbstractSimplicialComplex` preserves the underlying precomplex. -/
theorem map_le_mapSupMap_right (hcover : ∀ v, v ∈ range fA ∨ v ∈ range fB) :
    B.toPreAbstractSimplicialComplex.map fB ≤
      (A.mapSupMap B fA fB hcover).toPreAbstractSimplicialComplex :=
  le_sup_right

end AbstractSimplicialComplex
