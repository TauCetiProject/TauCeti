/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.AlgebraicTopology.SimplicialNerve.Terminal

/-!
# The terminal object of Cat∞ and its subcategories

A subcategory of Cat∞ containing a point and every functor to it has this point
as terminal object. The mapping spaces in the simplicial presentation are already
terminal simplicial sets.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve Simplicial Limits MonoidalClosed

universe u

namespace SSet.CatInftyΔ

/-- A terminal simplicial set represents a terminal object of Cat∞. -/
theorem isTerminalVertex (T : CatInftyΔ.{u}) (ht : IsTerminal T.obj.toSSet) :
    catInfty.IsTerminalVertex ((vertexEquiv _).symm T) := by
  apply isTerminalVertex_of_isTerminal_sHom
  intro X
  have := kanComplex_of_isTerminal ht
  change IsTerminal ((sHom X.obj.toSSet T.obj.toSSet).core : SSet)
  rw [core_sHom_eq_top]
  exact (IsTerminal.isTerminalObj (ihom X.obj.toSSet) _ ht).ofIso (Subcomplex.topIso _).symm

variable {P : ObjectProperty QCat.{u}} {W : QCat.FunctorProperty.{u}} [W.IsMultiplicative]
  {T : QCat.{u}}

/-- The core of a full functor category into a point is terminal when the unique
functor is admitted. -/
noncomputable def isTerminalCoreFunctors (X : QCat.{u}) (ht : IsTerminal T.obj)
    (h : ∀ F : X ⟶ T, W F) :
    IsTerminal ((QCat.functorsOfProperty W X T : SSet).core : SSet) := by
  have he : QCat.functorsOfProperty W X T = ⊤ := by
    rw [QCat.functorsOfProperty_eq, eq_top_iff, le_fullEnhancedSubcategory_iff]
    exact fun _ _ ↦ h _
  rw [he]
  have hi := IsTerminal.isTerminalObj (ihom X.obj) _ ht
  have ht' := hi.ofIso (Subcomplex.topIso _).symm
  have := kanComplex_of_isTerminal ht'
  rw [core_eq_top]
  exact ht'.ofIso (Subcomplex.topIso _).symm

/-- The inclusion of a subcategory containing a point and all arrows into it
preserves this terminal object. -/
theorem isTerminalVertex_subcategory (hT : P T) (ht : IsTerminal T.obj)
    (h : ∀ X : QCat.{u}, P X → ∀ F : X ⟶ T, W F) :
    (nerve P W).IsTerminalVertex (vertex P W T hT) := by
  apply isTerminalVertex_of_isTerminal_sHom
  intro X
  exact (isTerminalCoreFunctors _ ht (h (toQCat.obj X.obj.obj) X.property)).ofIso
    (sHomIso P W X.property hT).symm

end SSet.CatInftyΔ
