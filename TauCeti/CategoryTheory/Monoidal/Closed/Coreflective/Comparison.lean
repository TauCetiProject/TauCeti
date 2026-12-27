/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.CategoryTheory.Monoidal.Closed.Coreflective.Basic

/-!
# Comparing internal Homs under a coreflective inclusion

Let `i : D ⥤ C` be fully faithful and strong monoidal with right adjoint `r`. For `X : D`
with `X` and `i.obj X` closed, `Adjunction.ihomCoreflectiveIso` compares the chosen internal
Hom on `D` with the coreflection of the ambient internal Hom. The theorem
`Adjunction.ihomCoreflectiveIso_def` identifies this comparison with right adjoint uniqueness.
The isomorphism preserves evaluation by `Adjunction.ihomCoreflectiveIso_hom_app_ev`. For another
such object `W`, `Adjunction.ihomCoreflectiveIso_hom_app_pre` gives naturality in the first
variable.
-/

public section

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalClosed Functor.OplaxMonoidal

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {i : D ⥤ C} [i.Monoidal] [i.Full] [i.Faithful] {r : C ⥤ D} (adj : i ⊣ r)
  (X : D) [Closed X] [Closed (i.obj X)]

/-- The chosen internal Hom on the subcategory is naturally isomorphic to the coreflection
of the ambient internal Hom. -/
noncomputable def ihomCoreflectiveIso : ihom X ≅ i ⋙ ihom (i.obj X) ⋙ r :=
  (ihom.adjunction X).rightAdjointUniq (adj.tensorLeftAdjunctionOfCoreflective X)

/-- The comparison is the canonical isomorphism between the two right adjoints to
tensoring on the left with `X`. -/
theorem ihomCoreflectiveIso_def :
    adj.ihomCoreflectiveIso X =
      (ihom.adjunction X).rightAdjointUniq (adj.tensorLeftAdjunctionOfCoreflective X) := (rfl)

/-- The comparison carries the chosen evaluation to the counit of the restricted adjunction. -/
@[reassoc (attr := simp)]
theorem ihomCoreflectiveIso_hom_app_ev (Y : D) :
    X ◁ (adj.ihomCoreflectiveIso X).hom.app Y ≫
      (adj.tensorLeftAdjunctionOfCoreflective X).counit.app Y = (ihom.ev X).app Y := by
  rw [ihomCoreflectiveIso_def]
  exact rightAdjointUniq_hom_app_counit (ihom.adjunction X)
    (adj.tensorLeftAdjunctionOfCoreflective X) Y

/-- Precomposition in the subcategory corresponds to precomposition in the ambient category
followed by coreflection. -/
@[reassoc]
theorem ihomCoreflectiveIso_hom_app_pre {W : D} [Closed W] [Closed (i.obj W)]
    (f : W ⟶ X) (Y : D) :
    (pre f).app Y ≫ (adj.ihomCoreflectiveIso W).hom.app Y =
      (adj.ihomCoreflectiveIso X).hom.app Y ≫ r.map ((pre (i.map f)).app (i.obj Y)) := by
  apply ((adj.tensorLeftAdjunctionOfCoreflective W).homEquiv _ _).symm.injective
  rw [homEquiv_counit, homEquiv_counit]
  simp only [tensorLeft, curriedTensor, whiskerLeft_comp, Category.assoc,
    ihomCoreflectiveIso_hom_app_ev, id_tensor_pre_app_comp_ev]
  rw [← ihomCoreflectiveIso_hom_app_ev adj X Y, ← whisker_exchange_assoc]
  apply i.map_injective
  simp only [Functor.map_comp, map_tensorLeftAdjunctionOfCoreflective_counit_app]
  dsimp only [Functor.comp_obj]
  rw [← δ_natural_left_assoc, ← δ_natural_right_assoc i W (r.map ((pre (i.map f)).app (i.obj Y)))]
  congr 1
  congr 1
  rw [← whiskerLeft_comp_assoc _ (i.map (r.map ((pre (i.map f)).app (i.obj Y)))),
    adj.counit_naturality ((pre (i.map f)).app (i.obj Y)),
    whiskerLeft_comp_assoc _ (adj.counit.app _),
    id_tensor_pre_app_comp_ev]
  exact (whisker_exchange_assoc (i.map f) (adj.counit.app _) _).symm

end CategoryTheory.Adjunction
