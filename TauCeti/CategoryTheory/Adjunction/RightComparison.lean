/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Transitions from right-adjoint comparisons

For a common source object, the units of the stage adjunctions define
transition maps between its pullbacks. Coherence of those transitions
follows from coherence of the corresponding right-adjoint comparisons.
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {B C₁ C₂ C₃ : Type*} [Category* B] [Category* C₁] [Category* C₂] [Category* C₃]
variable {L₁ : B ⥤ C₁} {L₂ : B ⥤ C₂} {L₃ : B ⥤ C₃}
variable {R₁ : C₁ ⥤ B} {R₂ : C₂ ⥤ B} {R₃ : C₃ ⥤ B}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
variable {U : C₂ ⥤ C₁} {V : C₃ ⥤ C₂} {W : C₃ ⥤ C₁}

/-- The transition from one stage pullback to the restriction of the next,
obtained by transposing the unit at the next stage across the comparison. -/
def transitionOfRightComparison (e : R₂ ⟶ U ⋙ R₁) (P : B) :
    L₁.obj P ⟶ U.obj (L₂.obj P) :=
  (adj₁.homEquiv P _).symm (adj₂.unit.app P ≫ e.app (L₂.obj P))

/-- Restriction of the stage transition takes the first unit to the second,
after transport along the right-adjoint comparison. -/
@[reassoc (attr := simp)]
theorem unit_map_transitionOfRightComparison (e : R₂ ⟶ U ⋙ R₁) (P : B) :
    adj₁.unit.app P ≫ R₁.map (adj₁.transitionOfRightComparison adj₂ e P) =
      adj₂.unit.app P ≫ e.app (L₂.obj P) := by
  exact (adj₁.homEquiv P (U.obj (L₂.obj P))).apply_symm_apply
    (adj₂.unit.app P ≫ e.app (L₂.obj P))

/-- The right-adjoint comparison induces a transition natural in the source object. -/
@[reassoc]
theorem transitionOfRightComparison_naturality
    (e : R₂ ⟶ U ⋙ R₁) {P Q : B} (f : P ⟶ Q) :
    adj₁.transitionOfRightComparison adj₂ e P ≫ U.map (L₂.map f) =
      L₁.map f ≫ adj₁.transitionOfRightComparison adj₂ e Q := by
  apply (adj₁.homEquiv P _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  have h₁ : f ≫ adj₁.unit.app Q = adj₁.unit.app P ≫ R₁.map (L₁.map f) :=
    adj₁.unit.naturality f
  have h₂ : f ≫ adj₂.unit.app Q = adj₂.unit.app P ≫ R₂.map (L₂.map f) :=
    adj₂.unit.naturality f
  rw [adj₁.unit_map_transitionOfRightComparison_assoc adj₂ e,
    ← reassoc_of% h₁, adj₁.unit_map_transitionOfRightComparison adj₂ e, reassoc_of% h₂]
  have h := e.naturality (L₂.map f)
  simp only [Functor.comp_map] at h
  rw [h]

/-- Coherent right-adjoint comparisons induce coherent stage transitions. -/
theorem transitionOfRightComparison_comp (e : R₂ ⟶ U ⋙ R₁) (d : R₃ ⟶ V ⋙ R₂)
    (s : R₃ ⟶ W ⋙ R₁) (k : V ⋙ U ⟶ W) (P : B)
    (h : s.app (L₃.obj P) = d.app (L₃.obj P) ≫
      e.app (V.obj (L₃.obj P)) ≫ R₁.map (k.app (L₃.obj P))) :
    adj₁.transitionOfRightComparison adj₃ s P =
      adj₁.transitionOfRightComparison adj₂ e P ≫
        U.map (adj₂.transitionOfRightComparison adj₃ d P) ≫ k.app (L₃.obj P) := by
  apply (adj₁.homEquiv P _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  rw [unit_map_transitionOfRightComparison, unit_map_transitionOfRightComparison_assoc, h]
  have hn := (e.naturality (adj₂.transitionOfRightComparison adj₃ d P)).symm
  -- Expand the map of the composite right functor in naturality.
  change e.app (L₂.obj P) ≫ R₁.map (U.map (adj₂.transitionOfRightComparison adj₃ d P)) =
    R₂.map (adj₂.transitionOfRightComparison adj₃ d P) ≫ e.app (V.obj (L₃.obj P)) at hn
  rw [reassoc_of% hn, unit_map_transitionOfRightComparison_assoc]

/-- If the right comparison at `L₁.obj P` is the image under `R₁` of the component
of `k`, then the induced transition is that component of `k`. -/
theorem transitionOfRightComparison_id {U : C₁ ⥤ C₁}
    (e : R₁ ⟶ U ⋙ R₁) (k : 𝟭 C₁ ⟶ U) (P : B)
    (h : e.app (L₁.obj P) = R₁.map (k.app (L₁.obj P))) :
    adj₁.transitionOfRightComparison adj₁ e P = k.app (L₁.obj P) := by
  apply (adj₁.homEquiv P _).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, unit_map_transitionOfRightComparison, h]

universe v₁ v₂ v₃

section

variable {C D E : Type*} [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {L : C ⥤ E} {R : E ⥤ C} {F : C ⥤ D} {U : D ⥤ E} (adj : F ⊣ U ⋙ R) (b : L ⊣ R)

/-- The transpose of the unit followed by the lifted counit equals the other counit. -/
@[reassoc]
theorem homEquiv_symm_unit_comp_map_counit (Y : D) :
    (b.homEquiv _ _).symm (adj.unit.app (R.obj (U.obj Y))) ≫ U.map (adj.counit.app Y) =
      b.counit.app (U.obj Y) := by
  rw [← b.homEquiv_naturality_right_symm]
  change (b.homEquiv _ _).symm (adj.unit.app _ ≫ (U ⋙ R).map (adj.counit.app Y)) = _
  rw [adj.right_triangle_components]
  simp [homEquiv_counit]

end

end CategoryTheory.Adjunction
