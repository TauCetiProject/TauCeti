/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul

/-!
# Multiplicativity of the exterior-power sheafification map

The comparison from sectionwise exterior powers to their associated sheaves preserves wedge
products, by monoidality of the sheafification unit. The construction follows the symmetric
power comparison in `TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections`.
-/

public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace SheafOfModules

open TauCeti.SheafOfModules (ringCatSheaf)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

/-- The comparison from exterior powers of sections to sections of the exterior powers. -/
def exteriorPowerUnit (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.exteriorPower n).obj M.val ⟶
      ((exteriorPower R n).obj M).val :=
  (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app _ ≫
    (SheafOfModules.forget (ringCatSheaf R)).map (exteriorPowerIso n M).inv

/-- The comparison is the sheafification unit followed by the identification of the exterior
power sheaf. -/
theorem exteriorPowerUnit_def (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    exteriorPowerUnit n M =
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app _ ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (exteriorPowerIso n M).inv :=
  (rfl)

/-- The exterior-power comparison sends a wedge of sections to the corresponding sheaf wedge. -/
@[simp]
theorem exteriorPowerUnit_app (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) (U : Cᵒᵖ)
    (m : Fin n → M.val.obj U) :
    PresheafOfModules.Hom.app' (R := R.obj) (exteriorPowerUnit n M) U
      (ModuleCat.exteriorPower.mk m) = M.exteriorPowerMk (R := R) U m := by
  rw [exteriorPowerUnit_def, exteriorPowerMk_def,
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
  -- Composition and the forgetful functor evaluate componentwise at the same object.
  rfl

/-- The exterior-power comparison is natural in the sheaf of modules. -/
@[reassoc]
theorem exteriorPowerUnit_naturality (n : ℕ) {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) :
    (PresheafOfModulesOfCommRing.exteriorPower n).map φ.val ≫ exteriorPowerUnit n N =
      exteriorPowerUnit n M ≫ ((exteriorPower R n).map φ).val := by
  let G := SheafOfModules.forget (ringCatSheaf R)
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit
  let f := (PresheafOfModulesOfCommRing.exteriorPower n).map φ.val
  change f ≫ (η.app _ ≫ G.map (exteriorPowerIso n N).inv) =
    (η.app _ ≫ G.map (exteriorPowerIso n M).inv) ≫ G.map ((exteriorPower R n).map φ)
  rw [exteriorPower_map, G.map_comp, G.map_comp]
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  exact η.naturality_assoc f _

/-- The exterior-power comparison intertwines sectionwise multiplication and sheaf exterior
multiplication. -/
@[reassoc]
theorem exteriorPowerUnit_mul (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    (exteriorPowerUnit i M ⊗ₘ exteriorPowerUnit j M) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
          (exteriorPowerMul M i j).val =
      PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j ≫ exteriorPowerUnit (i + j) M := by
  let G := SheafOfModules.forget (ringCatSheaf R)
  let S := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let P := fun n ↦ (PresheafOfModulesOfCommRing.exteriorPower n).obj M.val
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit
  -- Expose the unit of sheafification and express underlying morphisms through the forgetful
  -- functor so the monoidal naturality laws apply.
  change ((η.app (P i) ≫ G.map (exteriorPowerIso i M).inv) ⊗ₘ
      (η.app (P j) ≫ G.map (exteriorPowerIso j M).inv)) ≫
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (exteriorPowerMul M i j) = _
  rw [exteriorPowerMul_def, G.map_comp, G.map_comp, G.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id]
  have h : η.app (P i ⊗ P j) = (η.app (P i) ⊗ₘ η.app (P j)) ≫
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ S (P i) (P j)) :=
    (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := η) (P i) (P j))
  -- The commutative-ring and ring presentations coincide after unfolding the ring sheaf.
  erw [CategoryTheory.Functor.map_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [CategoryTheory.Functor.map_comp]
  erw [← reassoc_of% h]
  exact (η.naturality_assoc (PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j) _).symm

end SheafOfModules
