/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Stage comparisons from compatible right adjoints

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
def transitionOfRightCompIso (e : U ⋙ R₁ ≅ R₂) (P : B) :
    L₁.obj P ⟶ U.obj (L₂.obj P) :=
  (adj₁.homEquiv P _).symm (adj₂.unit.app P ≫ e.inv.app (L₂.obj P))

/-- Restriction of the stage transition takes the first unit to the second,
after transport along the right-adjoint comparison. -/
@[reassoc]
theorem unit_map_transitionOfRightCompIso (e : U ⋙ R₁ ≅ R₂) (P : B) :
    adj₁.unit.app P ≫ R₁.map (adj₁.transitionOfRightCompIso adj₂ e P) =
      adj₂.unit.app P ≫ e.inv.app (L₂.obj P) := by
  exact (adj₁.homEquiv P (U.obj (L₂.obj P))).apply_symm_apply
    (adj₂.unit.app P ≫ e.inv.app (L₂.obj P))

/-- Coherent right-adjoint comparisons induce coherent stage transitions. -/
theorem transitionOfRightCompIso_comp (e : U ⋙ R₁ ≅ R₂) (d : V ⋙ R₂ ≅ R₃)
    (s : W ⋙ R₁ ≅ R₃) (k : V ⋙ U ≅ W) (P : B)
    (h : s.inv.app (L₃.obj P) = d.inv.app (L₃.obj P) ≫
      e.inv.app (V.obj (L₃.obj P)) ≫ R₁.map (k.hom.app (L₃.obj P))) :
    adj₁.transitionOfRightCompIso adj₃ s P =
      adj₁.transitionOfRightCompIso adj₂ e P ≫
        U.map (adj₂.transitionOfRightCompIso adj₃ d P) ≫ k.hom.app (L₃.obj P) := by
  apply (adj₁.homEquiv P _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  rw [unit_map_transitionOfRightCompIso, unit_map_transitionOfRightCompIso_assoc, h]
  have hn := (e.inv.naturality (adj₂.transitionOfRightCompIso adj₃ d P)).symm
  -- Naturality of the inverse comparison evaluates the composite right functor as two maps.
  change e.inv.app (L₂.obj P) ≫ R₁.map (U.map (adj₂.transitionOfRightCompIso adj₃ d P)) =
    R₂.map (adj₂.transitionOfRightCompIso adj₃ d P) ≫ e.inv.app (V.obj (L₃.obj P)) at hn
  rw [reassoc_of% hn, unit_map_transitionOfRightCompIso_assoc]

/-- The comparison for an identity stage transition is the supplied identity
comparison of the right-adjoint functor itself. -/
theorem transitionOfRightCompIso_id {U : C₁ ⥤ C₁}
    (e : U ⋙ R₁ ≅ R₁) (k : U ≅ 𝟭 C₁) (P : B)
    (h : e.inv.app (L₁.obj P) = R₁.map (k.inv.app (L₁.obj P))) :
    adj₁.transitionOfRightCompIso adj₁ e P = k.inv.app (L₁.obj P) := by
  apply (adj₁.homEquiv P _).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, unit_map_transitionOfRightCompIso, h]

end CategoryTheory.Adjunction
