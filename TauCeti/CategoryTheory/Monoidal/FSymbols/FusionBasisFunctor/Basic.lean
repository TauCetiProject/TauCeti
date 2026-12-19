/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Transport of normalized fusion bases

A fully faithful linear monoidal functor carries a fusion basis, including its
chosen unit identification and both normalized unit channels, to its image family.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FusionBasis
universe u v w u' v' z
variable {ι : Type u}
  {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  {S : ι → C} (φ : FusionBasis R S N) (F : C ⥤ D)
  [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]

/-- The composite hom equivalence applies the actual tensorator to the image morphism. -/
theorem homLinearEquiv_tensorator_apply (X Y Z : C) (f : X ⊗ Y ⟶ Z) :
    ((F.homLinearEquiv R _ _).trans
      (Linear.homCongr R (Functor.Monoidal.μIso F X Y).symm (Iso.refl _))) f =
      Functor.LaxMonoidal.μ F X Y ≫ F.map f := by
  simp only [LinearEquiv.trans_apply, Functor.homLinearEquiv_apply, Linear.homCongr_apply,
    Iso.symm_inv, Functor.Monoidal.μIso_hom, Iso.refl_hom, Category.comp_id]

/-- A linear monoidal embedding transports the whole normalized fusion basis. -/
def map : FusionBasis R (fun a ↦ F.obj (S a)) N where
  unitIso := Functor.Monoidal.εIso F ≪≫ F.mapIso φ.unitIso
  basis a b c := (φ.basis a b c).map ((F.homLinearEquiv R _ _).trans
    (Linear.homCongr R (Functor.Monoidal.μIso F (S a) (S b)).symm (Iso.refl _)))
  basis_unitLeft a := by
    simp only [Module.Basis.map_apply, homLinearEquiv_tensorator_apply,
      φ.basis_unitLeft, F.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.OplaxMonoidal.left_unitality_hom, Functor.Monoidal.μ_δ_assoc]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.εIso_inv,
      comp_whiskerRight, Category.assoc]
  basis_unitRight a := by
    simp only [Module.Basis.map_apply, homLinearEquiv_tensorator_apply,
      φ.basis_unitRight, F.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.OplaxMonoidal.right_unitality_hom, Functor.Monoidal.μ_δ_assoc]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.εIso_inv,
      whiskerLeft_comp, Category.assoc]

/-- The transported basis uses the actual monoidal tensorator. -/
@[simp]
theorem map_basis (a b c : ι) (i : Fin (N.N a b c)) :
    (φ.map F).basis a b c i = Functor.LaxMonoidal.μ F (S a) (S b) ≫
      F.map (φ.basis a b c i) := by
  simp only [map, Module.Basis.map_apply, homLinearEquiv_tensorator_apply]

/-- The transported unit identification uses the actual monoidal unit map. -/
@[simp]
theorem map_unitIso_hom :
    (φ.map F).unitIso.hom = Functor.LaxMonoidal.ε F ≫ F.map φ.unitIso.hom := by
  simp only [map, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom]

/-- The inverse unit identification uses the actual oplax unit map. -/
@[simp]
theorem map_unitIso_inv :
    (φ.map F).unitIso.inv = F.map φ.unitIso.inv ≫ Functor.OplaxMonoidal.η F := by
  simp only [map, Iso.trans_inv, Functor.Monoidal.εIso_inv, Functor.mapIso_inv]

end TauCeti.FusionBasis
