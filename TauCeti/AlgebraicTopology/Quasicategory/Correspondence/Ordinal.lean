/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Resolution
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Cellwise
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Subdivision by reindexing the simplex category

An ordinal endofunctor equipped with a natural inclusion of the original ordinal
induces a comparison from subdivision to the identity. Weak contractibility of
the subdivided standard simplices suffices to compare the induced mapping
functor with its representing Kan complex.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- Reindex a simplicial set along an endofunctor of the simplex category. -/
abbrev ordinalSubdivision (J : SimplexCategory ⥤ SimplexCategory) : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj J.op

namespace ordinalSubdivision

variable {J : SimplexCategory ⥤ SimplexCategory} (j : 𝟭 _ ⟶ J)

/-- The projection induced by a natural map into the subdividing ordinal. -/
def projection (j : 𝟭 _ ⟶ J) : ordinalSubdivision.{u} J ⟶ 𝟭 _ where
  app X :=
    { app n := X.map (j.app n.unop).op
      naturality m n f := by
        change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (congrArg Quiver.Hom.op (j.naturality f.unop).symm) }
  naturality _ _ f := by
    exact NatTrans.ext (funext fun n ↦ (f.naturality (j.app n.unop).op).symm)

variable (h : ∀ n : ℕ, IsWeaklyContractible ((ordinalSubdivision.{u} J).obj Δ[n]))

include h in
/-- Contractibility on the cells ensures the projection is always a weak equivalence. -/
theorem isWeakHomotopyEquivalence (X : SSet.{u}) :
    IsWeakHomotopyEquivalence ((projection j).app X) := by
  have : (ordinalSubdivision.{u} J).PreservesMonomorphisms := by
    constructor
    intro A B f _
    rw [NatTrans.mono_iff_mono_app]
    intro n
    exact (NatTrans.mono_iff_mono_app f).1 inferInstance _
  apply isWeakHomotopyEquivalence_app_of_stdSimplex
  intro n
  have := h n
  let f : (ordinalSubdivision.{u} J).obj Δ[n] ⟶ Δ[n] := (projection j).app _
  exact IsWeakHomotopyEquivalence.of_postcomp f (stdSimplex.isTerminalObj₀.from Δ[n])

include h in
/-- A Kan complex is weakly equivalent to a representative of its maps on subdivided
test objects. The map is obtained from the projection, with no choices of inverses. -/
theorem isWeakHomotopyEquivalence_comparison {Z Y : SSet.{u}} [KanComplex Z]
    (e : ∀ X : SSet.{u}, (X ⟶ Y) ≃ ((ordinalSubdivision J).obj X ⟶ Z))
    (he : ∀ {X X' : SSet.{u}} (i : X' ⟶ X) (f : X ⟶ Y),
      e X' (i ≫ f) = (ordinalSubdivision J).map i ≫ e X f) :
    IsWeakHomotopyEquivalence ((e Z).symm ((projection j).app Z)) := by
  have := isWeakHomotopyEquivalence j h
  exact isWeakHomotopyEquivalence_of_represents_subdivision _ _ he

end ordinalSubdivision

end SSet
