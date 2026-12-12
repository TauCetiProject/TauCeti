/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Pullback and global sections of internal Homs

For arbitrary module sheaves, the internal-Hom pullback comparison takes the section of a
module map to the section of its pullback. Equivalently, uncurrying a pulled-back section gives
the pulled-back map.

The comparison for linear functionals also commutes with precomposition and evaluation.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

/-- The canonical pullback comparison for linear functionals. -/
noncomputable def pullbackInternalDualComparison {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) :
    (pullback f).obj ((ihom M).obj (𝟙_ Y.Modules)) ⟶
      (ihom ((pullback f).obj M)).obj (𝟙_ X.Modules) :=
  ((pullback f).ihomComparison M).app (𝟙_ Y.Modules) ≫
    (ihom ((pullback f).obj M)).map (pullbackObjUnitIso f).hom

/-- The comparison is internal-Hom pullback followed by the unit isomorphism. -/
theorem pullbackInternalDualComparison_def {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) :
    f.pullbackInternalDualComparison M =
      ((pullback f).ihomComparison M).app (𝟙_ Y.Modules) ≫
        (ihom ((pullback f).obj M)).map (pullbackObjUnitIso f).hom :=
  (rfl)

/-- The comparison is contravariantly natural in the module sheaf. -/
@[reassoc]
theorem pullbackInternalDualComparison_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Modules} (q : A ⟶ B) :
    (pullback f).map ((pre q).app (𝟙_ Y.Modules)) ≫ f.pullbackInternalDualComparison A =
      f.pullbackInternalDualComparison B ≫ (pre ((pullback f).map q)).app (𝟙_ X.Modules) := by
  let G := pullback f
  simp only [pullbackInternalDualComparison, Category.assoc]
  rw [G.map_pre_app_comp_ihomComparison_app_assoc q]
  exact congrArg (((G.ihomComparison B).app (𝟙_ Y.Modules)) ≫ ·)
    (pre_comm_ihom_map (G.map q) (pullbackObjUnitIso f).hom)

/-- Dualizing a commutative square of pulled-back module maps reverses its isomorphisms. -/
@[reassoc]
theorem pullback_map_pre_app_comp_pullbackInternalDualComparison {X Y : Scheme.{u}}
    (f : X ⟶ Y) {A B : Y.Modules} (q : A ⟶ B) {M N : X.Modules}
    (s : (pullback f).obj A ≅ M) (t : (pullback f).obj B ≅ N) (a : M ⟶ N)
    (hq : (pullback f).map q ≫ t.hom = s.hom ≫ a) :
    (pullback f).map ((pre q).app (𝟙_ Y.Modules)) ≫
        f.pullbackInternalDualComparison A ≫ (pre s.inv).app (𝟙_ X.Modules) =
      f.pullbackInternalDualComparison B ≫ (pre t.inv).app (𝟙_ X.Modules) ≫
        (pre a).app (𝟙_ X.Modules) := by
  have heq : s.inv ≫ (pullback f).map q = a ≫ t.inv :=
    (t.eq_comp_inv).2 (by rw [Category.assoc, hq, s.inv_hom_id_assoc])
  rw [pullbackInternalDualComparison_naturality_assoc f q,
    pre_app_comp_eq_of_comp_eq heq (𝟙_ X.Modules)]

/-- The tensor and unit comparisons identify evaluation of pulled-back functionals
with pullback of evaluation. -/
@[reassoc]
theorem pullbackInternalDualComparison_evaluation {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) :
    δ (pullback f) M ((ihom M).obj (𝟙_ Y.Modules)) ≫
      (𝟙 ((pullback f).obj M) ⊗ₘ f.pullbackInternalDualComparison M) ≫
        (ihom.ev ((pullback f).obj M)).app (𝟙_ X.Modules) =
    (pullback f).map ((ihom.ev M).app (𝟙_ Y.Modules)) ≫ (pullbackObjUnitIso f).hom := by
  simp only [pullbackInternalDualComparison, id_tensorHom]
  rw [← pullback_η]
  have h := congrArg (δ (pullback f) M ((ihom M).obj (𝟙_ Y.Modules)) ≫ ·)
    (Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev (pullback f) M)
  simpa only [Category.assoc, Functor.Monoidal.δ_μ_assoc] using h

/-- Pulling back a section of an internal Hom and then evaluating is the pullback of its
uncurried map. -/
theorem pullback_map_uncurry' {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} (s : 𝟙_ Y.Modules ⟶ (ihom M).obj N) :
    (pullback f).map (uncurry' s) =
      uncurry' ((pullbackObjUnitIso f).inv ≫ (pullback f).map s ≫
        ((pullback f).ihomComparison M).app N) := by
  have hu : (ρ_ ((pullback f).obj M)).inv ≫ (pullback f).obj M ◁ (pullbackObjUnitIso f).inv =
      (pullback f).map (ρ_ M).inv ≫ δ (pullback f) M (𝟙_ Y.Modules) := by
    rw [oplax_right_unitality (pullback f) M, pullback_η f]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [uncurry', uncurry_eq, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [Functor.ihomComparison_ev, ← Category.assoc (ρ_ _).inv, hu, Category.assoc,
    δ_natural_right_assoc]
  rw [Functor.Monoidal.δ_μ_assoc]

end AlgebraicGeometry.Scheme.Hom
