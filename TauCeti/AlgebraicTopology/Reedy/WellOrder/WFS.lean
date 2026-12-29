/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Assembly
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# The Reedy weak factorization system on a well order

The strict-prefix recursive factorization and diagonal lifting construction give a weak
factorization system between upstream Reedy latching maps and levelwise maps. The empty order is
handled by factoring through the identity.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

open WellOrder

variable {J : Type w} [LinearOrder J] [WellFoundedLT J]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
  (L R : MorphismProperty C)

/-- Recursive factorization for the upstream Reedy left class, including the empty order. -/
instance hasFactorization_reedyLeft [HasFactorization L R] [L.RespectsIso] [R.RespectsIso] :
    HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J) := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      have _ : IsEmpty J := hJ
      exact ⟨fun {X Y} φ ↦ ⟨
        { Z := X
          i := 𝟙 X
          p := φ
          fac := Category.id_comp φ
          hi := (reedyLeft_iff (⊤ : MorphismProperty J) L (𝟙 X)).2
            (fun j ↦ (hJ.false j).elim)
          hp := fun j ↦ (hJ.false j).elim }⟩⟩
  | inr hJ =>
      have _ : Nonempty J := hJ
      let _ : OrderBot J := WellFoundedLT.toOrderBot J
      let _ : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
      infer_instance

/-- The Reedy left class and levelwise right class form a weak factorization system. -/
instance isWeakFactorizationSystem_reedyLeft [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J) := by
  have _ : L.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs L R]
    infer_instance
  have _ : R.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs L R]
    infer_instance
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_reedyLeft hφ
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) hπ

end CategoryTheory.MorphismProperty
