/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula

/-!
# Free right modules for an adjunction

For an adjunction `F ⊣ R` with lax monoidal `R`, the native right-module comparison
`Z ⊗ R(𝟙) ⟶ R(F(Z))` extends the actual adjunction unit on free generators.
It is an isomorphism whenever its underlying `tensorUnitComparison` is invertible.
In particular, this holds when `F` is strong monoidal, the adjunction is monoidal,
and `Z` has a right dual. A pointwise invertible comparison gives a natural
isomorphism; a right rigid source supplies this hypothesis in the monoidal case.
The underlying inverse is the inverse of `tensorUnitComparison`.

Right modules are left modules in the monoidal opposite, so the free module is
`freeMod (mop (R(𝟙)))` evaluated at `mop Z`, with tensor order `Z ⊗ R(𝟙)`.
For `F = Center.forget`, the scalar monoid is the monoid of
`Center.rightAdjointCommMon`, using the lax structure induced by the adjunction.

## References

* Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, AMS 2015,
  Lemma 8.12.2(ii), equation (8.43), printed p.222, and Lemma 7.9.4,
  equation (7.25), printed pp.147–148.
  [Author manuscript](https://math.mit.edu/~etingof/egnobookfinal.pdf).
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite

universe v₁ v₂ u₁ u₂
namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal] (adj : F ⊣ R)

/-- Extend the adjunction unit to a morphism of native right modules. -/
def freeRightModComparison (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (TauCeti.freeMod (mop (R.obj (𝟙_ D)))).obj (mop Z) ⟶
      R.toRightModOfUnit.obj (F.obj Z) := by
  letI := Functor.monObjObj (F := R) (𝟙_ D)
  exact TauCeti.freeModDesc _ _ ((adj.unit.app Z).mop ≫
    eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)).symm)

/-- On the actual free generators, the comparison is the adjunction unit. -/
@[reassoc]
theorem freeRightModComparison_generators (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    TauCeti.freeModι (mop (R.obj (𝟙_ D))) (mop Z) ≫
      (adj.freeRightModComparison Z).hom ≫
        eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)) = (adj.unit.app Z).mop := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  rw [freeRightModComparison, TauCeti.freeModι_desc_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The underlying morphism is `tensorUnitComparison`, in the public carrier identification. -/
@[reassoc (attr := simp)]
theorem freeRightModComparison_hom (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (adj.freeRightModComparison Z).hom ≫
      eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)) =
        (adj.tensorUnitComparison Z).mop := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  rw [freeRightModComparison, TauCeti.freeModDesc_hom,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  -- The self-action notation γ reduces to ModObj.smul; no transport lemma rewrites γ itself.
  change (mop (R.obj (𝟙_ D))) ◁ (adj.unit.app Z).mop ≫
    ((mop (R.obj (𝟙_ D))) ◁ eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)).symm ≫
      (R.toRightModOfUnit.obj (F.obj Z)).mod.smul ≫
        eqToHom (R.toRightModOfUnit_obj_X (F.obj Z))) = _
  rw [MonoidalCategory.whiskerLeft_eqToHom, R.toRightModOfUnit_obj_mod_smul]
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, unmop_whiskerLeft, Quiver.Hom.unmop_mop]
  exact (adj.tensorUnitComparison_def Z).symm

/-- The comparison's carrier map is the projection comparison followed by inverse transport. -/
theorem freeRightModComparison_hom_eq (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (adj.freeRightModComparison Z).hom =
      (adj.tensorUnitComparison Z).mop ≫
        eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)).symm := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  apply (cancel_mono (eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)))).mp
  simp only [adj.freeRightModComparison_hom, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The free extensions form a natural transformation of right-module functors. -/
def freeRightModComparisonNatTrans :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj (𝟙_ D))) ⟶
      F ⋙ R.toRightModOfUnit := by
  letI := Functor.monObjObj (F := R) (𝟙_ D)
  refine { app := fun Z ↦ adj.freeRightModComparison Z, naturality := ?_ }
  intro Z W f
  apply Mod.Hom.ext
  apply (cancel_mono (eqToHom (R.toRightModOfUnit_obj_X (F.obj W)))).mp
  simp only [Functor.comp_map, mopFunctor_map]
  -- freeMod has no separate carrier-map equation; its public abbreviation computes the whiskering.
  change ((mop (R.obj (𝟙_ D))) ◁ f.mop ≫
      (adj.freeRightModComparison W).hom) ≫
        eqToHom (R.toRightModOfUnit_obj_X (F.obj W)) =
    ((adj.freeRightModComparison Z).hom ≫
      (R.toRightModOfUnit.map (F.map f)).hom) ≫
        eqToHom (R.toRightModOfUnit_obj_X (F.obj W))
  simp only [Category.assoc, R.toRightModOfUnit_map_hom_comp,
    adj.freeRightModComparison_hom_assoc, adj.freeRightModComparison_hom]
  apply Quiver.Hom.unmop_inj
  simp only [unmop_comp, unmop_whiskerLeft, Quiver.Hom.unmop_mop]
  exact adj.tensorUnitComparison_naturality f

/-- The component of the natural transformation is the free extension of the unit. -/
@[simp]
theorem freeRightModComparisonNatTrans_app (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    adj.freeRightModComparisonNatTrans.app Z = adj.freeRightModComparison Z := by
  rfl

/-- An invertible carrier projection comparison gives an isomorphism of right modules. -/
instance isIso_freeRightModComparison (Z : C) [IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    IsIso (adj.freeRightModComparison Z) := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  have : IsIso (adj.tensorUnitComparison Z).mop := (mopFunctor C).map_isIso _
  have : IsIso ((Mod.forget (D := Cᴹᵒᵖ) (mop (R.obj (𝟙_ D)))).map
      (adj.freeRightModComparison Z)) := by
    rw [Mod.forget_map, adj.freeRightModComparison_hom_eq]
    exact inferInstanceAs (IsIso ((adj.tensorUnitComparison Z).mop ≫
      eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)).symm))
  exact isIso_of_reflects_iso (adj.freeRightModComparison Z)
    (Mod.forget (D := Cᴹᵒᵖ) (mop (R.obj (𝟙_ D))))

/-- The free right-module isomorphism for an invertible projection comparison. -/
def freeRightModComparisonIso (Z : C) [IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (TauCeti.freeMod (mop (R.obj (𝟙_ D)))).obj (mop Z) ≅
      R.toRightModOfUnit.obj (F.obj Z) := by
  letI := Functor.monObjObj (F := R) (𝟙_ D)
  exact asIso (adj.freeRightModComparison Z)

/-- The forward module isomorphism is the free extension of the unit. -/
@[simp]
theorem freeRightModComparisonIso_hom (Z : C) [IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (adj.freeRightModComparisonIso Z).hom = adj.freeRightModComparison Z := by
  rfl

/-- The underlying inverse is the inverse projection comparison in the public carriers. -/
@[reassoc (attr := simp)]
theorem freeRightModComparisonIso_inv_hom (Z : C) [IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    eqToHom (R.toRightModOfUnit_obj_X (F.obj Z)).symm ≫
      (adj.freeRightModComparisonIso Z).inv.hom =
        (inv (adj.tensorUnitComparison Z)).mop := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  apply (cancel_epi (adj.tensorUnitComparison Z).mop).mp
  rw [← Category.assoc, ← adj.freeRightModComparison_hom_eq]
  simp only [← adj.freeRightModComparisonIso_hom Z, ← Mod.comp_hom',
    Iso.hom_inv_id, Mod.id_hom', ← mop_comp, IsIso.hom_inv_id, mop_id, mop_tensorObj]

/-- Pointwise invertible comparisons form a natural isomorphism of native right modules. -/
def freeRightModComparisonNatIso [∀ Z, IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj (𝟙_ D))) ≅
      F ⋙ R.toRightModOfUnit := by
  letI := Functor.monObjObj (F := R) (𝟙_ D)
  refine NatIso.ofComponents (fun Z ↦ adj.freeRightModComparisonIso Z) ?_
  intro Z W f
  exact adj.freeRightModComparisonNatTrans.naturality f

/-- The natural isomorphism's forward transformation is the prescribed free extension. -/
@[simp]
theorem freeRightModComparisonNatIso_hom [∀ Z, IsIso (adj.tensorUnitComparison Z)] :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    adj.freeRightModComparisonNatIso.hom = adj.freeRightModComparisonNatTrans := by
  rfl

/-- The natural isomorphism has the prescribed free extension as its forward component. -/
@[simp]
theorem freeRightModComparisonNatIso_hom_app [∀ Z, IsIso (adj.tensorUnitComparison Z)] (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    adj.freeRightModComparisonNatIso.hom.app Z = adj.freeRightModComparison Z := by
  rfl

/-- The inverse component is the inverse morphism in the native module category. -/
@[simp]
theorem freeRightModComparisonNatIso_inv_app [∀ Z, IsIso (adj.tensorUnitComparison Z)] (Z : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    adj.freeRightModComparisonNatIso.inv.app Z = (adj.freeRightModComparisonIso Z).inv := by
  rfl

end CategoryTheory.Adjunction
