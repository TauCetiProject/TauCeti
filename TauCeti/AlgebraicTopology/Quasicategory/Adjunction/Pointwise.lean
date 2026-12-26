/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero

/-!
# Adjunctions between pointwise initial and pointwise terminal functors

A pointwise initial functor is left adjoint to any pointwise terminal functor
in the other direction. The unit and counit exist in the hom-categories of the
bicategory of quasicategories, and the same extremal properties imply both
triangle identities. In particular this constructs the adjunctions to and from
the point without appealing to an adjoint functor theorem.
-/

public section

open CategoryTheory Limits Simplicial MonoidalClosed

universe w u

namespace SSet.QCat

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A pointwise initial functor is initial in the hom-category. -/
noncomputable def isInitialOfPointwise
    (h : ∀ x : C.obj _⦋0⦌, D.obj.IsInitialVertex (F.hom.app _ x)) : IsInitial F := by
  have hi : IsInitial (CatEnrichedOrdinary.homEquiv F) := by
    rw [homEquiv_eq_mk]
    apply IsInitialVertex.isInitialMk
    exact isInitialVertex_of_forall_evalAt fun k ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact h k
  refine IsInitial.ofUniqueHom (fun H ↦ CatEnrichedOrdinary.Hom.mk
    (hi.to (CatEnrichedOrdinary.homEquiv H))) fun H α ↦ ?_
  exact congrArg CatEnrichedOrdinary.Hom.mk (hi.hom_ext α.base (hi.to _))

/-- A pointwise terminal functor is terminal in the hom-category. -/
noncomputable def isTerminalOfPointwise
    (h : ∀ x : C.obj _⦋0⦌, D.obj.IsTerminalVertex (F.hom.app _ x)) : IsTerminal F := by
  have ht : IsTerminal (CatEnrichedOrdinary.homEquiv F) := by
    rw [homEquiv_eq_mk]
    apply IsTerminalVertex.isTerminalMk
    exact isTerminalVertex_of_forall_evalAt fun k ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact h k
  refine IsTerminal.ofUniqueHom (fun H ↦ CatEnrichedOrdinary.Hom.mk
    (ht.from (CatEnrichedOrdinary.homEquiv H))) fun H α ↦ ?_
  exact congrArg CatEnrichedOrdinary.Hom.mk (ht.hom_ext α.base (ht.from _))

/-- A pointwise initial functor is left adjoint to a pointwise terminal functor. -/
noncomputable def adjunctionOfPointwise
    (hF : ∀ x : C.obj _⦋0⦌, D.obj.IsInitialVertex (F.hom.app _ x))
    (hG : ∀ y : D.obj _⦋0⦌, C.obj.IsTerminalVertex (G.hom.app _ y)) :
    Bicategory.Adjunction F G where
  unit := (isTerminalOfPointwise (F := F ≫ G) fun x ↦ hG (F.hom.app _ x)).from _
  counit := (isInitialOfPointwise (F := G ≫ F) fun y ↦ hF (G.hom.app _ y)).to _
  left_triangle := (isInitialOfPointwise (F := F) hF).hom_ext _ _
  right_triangle := (isTerminalOfPointwise (F := G) hG).hom_ext _ _

/-- A functor out of a terminal simplicial set has a right adjoint exactly when
it selects initial objects. -/
theorem isLeftAdjoint_iff_of_isTerminal (F : C ⟶ D) (hC : IsTerminal C.obj) :
    Bicategory.IsLeftAdjoint F ↔ ∀ x, D.obj.IsInitialVertex (F.hom.app _ x) := by
  constructor
  · intro h x
    exact (Bicategory.Adjunction.ofIsLeftAdjoint F).leftAdjoint_isInitialVertex_map
      (isInitialVertex_of_isTerminal hC x)
  · intro h
    exact .mk (adjunctionOfPointwise (F := F)
      (G := ObjectProperty.homMk (hC.from D.obj)) h
      fun _ ↦ isTerminalVertex_of_isTerminal hC _)

/-- A functor out of a terminal simplicial set has a left adjoint exactly when
it selects terminal objects. -/
theorem isRightAdjoint_iff_of_isTerminal (G : C ⟶ D) (hC : IsTerminal C.obj) :
    Bicategory.IsRightAdjoint G ↔ ∀ x, D.obj.IsTerminalVertex (G.hom.app _ x) := by
  constructor
  · intro h x
    exact (Bicategory.Adjunction.ofIsRightAdjoint G).rightAdjoint_isTerminalVertex_map
      (isTerminalVertex_of_isTerminal hC x)
  · intro h
    exact .mk (adjunctionOfPointwise (G := G)
      (F := ObjectProperty.homMk (hC.from D.obj))
      (fun _ ↦ isInitialVertex_of_isTerminal hC _) h)

/-- The unique functor to a point has a left adjoint if the source has an
initial vertex. -/
theorem isRightAdjoint_to_isTerminal (G : C ⟶ D) (hD : IsTerminal D.obj)
    {x : C.obj _⦋0⦌} (hx : C.obj.IsInitialVertex x) : Bicategory.IsRightAdjoint G :=
  .mk (adjunctionOfPointwise (G := G) (F := ObjectProperty.homMk (SSet.const x))
    (fun _ ↦ by simpa using hx) fun _ ↦ isTerminalVertex_of_isTerminal hD _)

/-- The unique functor to a point has a right adjoint if the source has a
terminal vertex. -/
theorem isLeftAdjoint_to_isTerminal (F : C ⟶ D) (hD : IsTerminal D.obj)
    {x : C.obj _⦋0⦌} (hx : C.obj.IsTerminalVertex x) : Bicategory.IsLeftAdjoint F :=
  .mk (adjunctionOfPointwise (F := F) (G := ObjectProperty.homMk (SSet.const x))
    (fun _ ↦ isInitialVertex_of_isTerminal hD _) fun _ ↦ by simpa using hx)

/-- The left adjoint functor criterion for functors from a point. -/
theorem isLeftAdjoint_iff_preservesColimits_of_isTerminal
    {A B : QCat.{max w u}} (F : A ⟶ B) (hA : IsTerminal A.obj) :
    Bicategory.IsLeftAdjoint F ↔ PreservesColimitsOfSize.{w, u} F.hom := by
  constructor
  · exact fun _ ↦ (Bicategory.Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  · intro h
    exact (isLeftAdjoint_iff_of_isTerminal F hA).2 fun x ↦
      PreservesColimitsOfSize.isInitialVertex_map.{w, u} F.hom
        (isInitialVertex_of_isTerminal hA x)

/-- The right adjoint functor criterion for functors from a point. -/
theorem isRightAdjoint_iff_preservesLimits_of_isTerminal
    {A B : QCat.{max w u}} (G : A ⟶ B) (hA : IsTerminal A.obj) :
    Bicategory.IsRightAdjoint G ↔ PreservesLimitsOfSize.{w, u} G.hom := by
  constructor
  · exact fun _ ↦ (Bicategory.Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits
  · intro h
    exact (isRightAdjoint_iff_of_isTerminal G hA).2 fun x ↦
      PreservesLimitsOfSize.isTerminalVertex_map.{w, u} G.hom
        (isTerminalVertex_of_isTerminal hA x)

end SSet.QCat
