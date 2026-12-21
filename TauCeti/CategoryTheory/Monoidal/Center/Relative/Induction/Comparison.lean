/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Functoriality
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Induction.Adjunction

/-!
# Comparing induction into the Drinfeld centre with induction into a relative centre

Let `F : C ⥤ D` be a strong monoidal, additive, `k`-linear functor out of a finite semisimple rigid
category `C`. Write `I : C ⥤ Center C` for induction into the Drinfeld centre, `I_F : D ⥤ Z(F)` for
induction into the centre of `F`, and `J_F : Center C ⥤ Z(F)` for the functor transporting
half-braidings along `F`. This file constructs the natural isomorphism `I ⋙ J_F ≅ F ⋙ I_F`.

Its component at `X` is the comparison `F (⨁ S, S ⊗ X ⊗ Sᘁ) ≅ ⨁ S, F S ⊗ F X ⊗ F Sᘁ` given by
additivity of `F` and its tensorator. It commutes with the half-braidings because both are built
from the same dual bases and the same mates in `C`.

If the tensor unit of `C` is simple, both induction functors are right adjoint to forgetful
functors, and the isomorphism is the mate of the identification of `J_F ⋙ U_F` with `U ⋙ F`.
Consequently it carries the image under `J_F` of the unit of `U ⊣ I` at `Z` to the unit of
`U_F ⊣ I_F` at `J_F Z`, so a splitting of the former gives one of the latter. This concerns only
the objects `J_F Z`, not arbitrary objects of `Z(F)`.

For `F = 𝟭 C`, the equivalence `Center C ≌ Z(𝟭 C)` identifies `I_{𝟭 C}` with `I`.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.mapInductionObjIso`: the comparison of underlying objects;
* `CategoryTheory.Functor.RelativeCenter.inductionCompOfCenterIso`: the natural isomorphism
  `Center.induction k C ⋙ ofCenter F ≅ F ⋙ induction k F`;
* `CategoryTheory.Functor.RelativeCenter.inductionIdCompToCenterIso`: induction into the centre of
  `𝟭 C` is induction into the Drinfeld centre;
* `CategoryTheory.Functor.RelativeCenter.mateEquiv_ofCenterCompForgetIso_hom`: the comparison is
  the mate of `ofCenterCompForgetIso F`;
* `CategoryTheory.Functor.RelativeCenter.isSplitMono_forgetInductionAdjunction_unit_app_ofCenter`:
  transport of splittings of the unit.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Section 3.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits TauCeti Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Forget

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Transporting half-braidings along `F` and forgetting them is forgetting them and applying
`F`. -/
@[expose, simps!]
def ofCenterCompForgetIso : ofCenter F ⋙ forget F ≅ Center.forget C ⋙ F :=
  Iso.refl _

/-- A strong monoidal functor carries the morphism `X ⟶ Y ⊗ X ⊗ Z` built from `c : 𝟙_ C ⟶ Y ⊗ Z` and
`b : X ⊗ Y ⟶ Y ⊗ X` to the one built from their images. -/
private theorem map_wedge {X Y Z : C} (c : 𝟙_ C ⟶ Y ⊗ Z) (b : X ⊗ Y ⟶ Y ⊗ X) :
    F.map ((ρ_ X).inv ≫ X ◁ c ≫ (α_ X Y Z).inv ≫ b ▷ Z ≫ (α_ Y X Z).hom) ≫
      δ F Y (X ⊗ Z) ≫ F.obj Y ◁ δ F X Z =
    (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (ε F ≫ F.map c ≫ δ F Y Z) ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
      (μ F X Y ≫ F.map b ≫ δ F Y X) ▷ F.obj Z ≫ (α_ _ _ _).hom := by
  rw [Functor.OplaxMonoidal.right_unitality F, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, η_ε_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, δ_natural_right_assoc,
    Functor.OplaxMonoidal.associativity_inv_assoc, ← comp_whiskerRight_assoc, δ_μ_assoc,
    comp_whiskerRight_assoc, δ_natural_left_assoc, Functor.OplaxMonoidal.associativity]
  simp only [Functor.map_comp, Category.assoc]

end Forget

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

/-- The building block `inductionTerm` of the relative half-braiding is the image under `F` of the
building block of the absolute one, conjugated by the tensorator of `F`. -/
theorem δ_whiskerRight_comp_inductionTerm (X : C) {A B Y Y' : C} (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    (δ F A (X ⊗ Aᘁ) ≫ F.obj A ◁ δ F X Aᘁ) ▷ F.obj Y ≫ inductionTerm k F (F.obj X) g f =
      μ F (A ⊗ X ⊗ Aᘁ) Y ≫ F.map (Center.inductionTerm k X g f) ≫
        δ F Y' (B ⊗ X ⊗ Bᘁ) ≫ F.obj Y' ◁ (δ F B (X ⊗ Bᘁ) ≫ F.obj B ◁ δ F X Bᘁ) := by
  have h₁ : Center.inductionTerm k X g f = (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫
      f ▷ (X ⊗ Aᘁ ⊗ Y) ≫ (α_ _ _ _).hom ≫ Y' ◁ B ◁ X ◁ Center.inductionMate k Y g := by
    rw [Center.inductionTerm_apply]; monoidal
  have h₂ : inductionTerm k F (F.obj X) g f = (α_ _ _ _).hom ≫ F.obj A ◁ (α_ _ _ _).hom ≫
      (F.map f ≫ δ F Y' B) ▷ (F.obj X ⊗ F.obj Aᘁ ⊗ F.obj Y) ≫ (α_ _ _ _).hom ≫
        F.obj Y' ◁ F.obj B ◁ F.obj X ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g)) := by
    rw [inductionTerm_apply]; monoidal
  rw [h₁, h₂]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  simp

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The components of the relative half-braiding of an induced object are the images under `F` of
those of the absolute one, conjugated by the tensorator of `F`. -/
theorem δ_whiskerRight_comp_inductionβComponent (X U : C) (S T : SimpleClasses C) :
    (δ F S.repr (X ⊗ S.reprᘁ) ≫ F.obj S.repr ◁ δ F X S.reprᘁ) ▷ F.obj U ≫
        inductionβComponent k F (F.obj X) U S T =
      μ F (S.repr ⊗ X ⊗ S.reprᘁ) U ≫ F.map (Center.inductionβComponent k X U S T) ≫
        δ F U (T.repr ⊗ X ⊗ T.reprᘁ) ≫
          F.obj U ◁ (δ F T.repr (X ⊗ T.reprᘁ) ≫ F.obj T.repr ◁ δ F X T.reprᘁ) := by
  rw [inductionβComponent_eq k F (F.obj X) U S T (Module.finBasis k _),
    Center.inductionβComponent_eq k X U S T (Module.finBasis k _)]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Functor.map_sum,
    δ_whiskerRight_comp_inductionTerm]

variable [Fintype (SimpleClasses C)] [HasFiniteBiproducts D]

/-- The comparison `F (⨁ S, S ⊗ X ⊗ Sᘁ) ≅ ⨁ S, F S ⊗ F X ⊗ F Sᘁ` given by additivity of `F` and its
tensorator. -/
def mapInductionObjIso (X : C) :
    F.obj (Center.inductionObj X) ≅ inductionObj F (F.obj X) :=
  F.mapBiproduct (Center.inductionSummand X) ≪≫
    biproduct.mapIso fun S ↦ (μIso F S.repr (X ⊗ S.reprᘁ)).symm ≪≫
      whiskerLeftIso (F.obj S.repr) (μIso F X S.reprᘁ).symm

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D] in
/-- The components of `mapInductionObjIso` are tensorators of `F`. -/
@[reassoc (attr := simp)]
theorem mapInductionObjIso_hom_π (X : C) (S : SimpleClasses C) :
    (mapInductionObjIso F X).hom ≫ biproduct.π (inductionSummand F (F.obj X)) S =
      F.map (biproduct.π (Center.inductionSummand X) S) ≫
        δ F S.repr (X ⊗ S.reprᘁ) ≫ F.obj S.repr ◁ δ F X S.reprᘁ := by
  simp only [mapInductionObjIso, Iso.trans_hom, Functor.mapBiproduct_hom, biproduct.mapIso_hom,
    Category.assoc, biproduct.map_π]
  exact biproduct.lift_π_assoc _ _ _

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D] in
/-- The inclusions of the summands are carried by `F` to the inclusions of the summands. -/
@[reassoc (attr := simp)]
theorem map_ι_mapInductionObjIso_hom (X : C) (S : SimpleClasses C) :
    F.map (biproduct.ι (Center.inductionSummand X) S) ≫ (mapInductionObjIso F X).hom =
      δ F S.repr (X ⊗ S.reprᘁ) ≫ F.obj S.repr ◁ δ F X S.reprᘁ ≫
        biproduct.ι (inductionSummand F (F.obj X)) S := by
  classical
  refine biproduct.hom_ext _ _ fun T ↦ ?_
  simp only [Category.assoc, mapInductionObjIso_hom_π, ← F.map_comp_assoc]
  by_cases h : S = T
  · subst h; simp
  · simp [biproduct.ι_π_ne _ h]

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D] in
/-- `mapInductionObjIso` is natural. -/
@[reassoc]
theorem mapInductionObjIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (Center.inductionMap f) ≫ (mapInductionObjIso F Y).hom =
      (mapInductionObjIso F X).hom ≫ inductionMap F (F.map f) := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  simp only [Category.assoc, mapInductionObjIso_hom_π, biproduct.map_π,
    mapInductionObjIso_hom_π_assoc, ← F.map_comp_assoc]
  simp only [Functor.map_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    δ_natural_left]
  simp only [MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc]

/-- `mapInductionObjIso` commutes with the half-braidings of the induced objects. -/
theorem mapInductionObjIso_hom_comm (X U : C) :
    (mapInductionObjIso F X).hom ▷ F.obj U ≫ inductionβHom k F (F.obj X) U =
      (μ F (Center.inductionObj X) U ≫ F.map (Center.inductionβHom k X U) ≫
        δ F U (Center.inductionObj X)) ≫ F.obj U ◁ (mapInductionObjIso F X).hom := by
  rw [← cancel_epi ((mapInductionObjIso F X).inv ▷ F.obj U), inv_hom_whiskerRight_assoc]
  refine inductionObj_hom_ext F _ fun S T ↦ ?_
  rw [ι_whiskerRight_inductionβHom_whiskerLeft_π, ← cancel_epi
    ((δ F S.repr (X ⊗ S.reprᘁ) ≫ F.obj S.repr ◁ δ F X S.reprᘁ) ▷ F.obj U),
    δ_whiskerRight_comp_inductionβComponent, ← Center.ι_whiskerRight_inductionβHom_whiskerLeft_π]
  simp only [← comp_whiskerRight_assoc, Category.assoc, ← map_ι_mapInductionObjIso_hom_assoc,
    Iso.hom_inv_id, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp,
    mapInductionObjIso_hom_π]
  simp only [Functor.map_comp, Category.assoc, μ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc]

variable [LeftRigidCategory C]

/-- **Induction commutes with transporting half-braidings**: inducing into the Drinfeld centre of
`C` and then transporting along `F` is applying `F` and then inducing into the centre of `F`. -/
def inductionCompOfCenterIso :
    Center.induction k C ⋙ ofCenter F ≅ F ⋙ induction k F :=
  NatIso.ofComponents
    (fun X ↦ isoMk (mapInductionObjIso F X) fun U ↦ by
      simpa using mapInductionObjIso_hom_comm k F X U)
    fun f ↦ by ext; exact mapInductionObjIso_hom_naturality F f

/-- The morphism underlying `inductionCompOfCenterIso` is `mapInductionObjIso`. -/
@[simp]
theorem inductionCompOfCenterIso_hom_app_f (X : C) :
    ((inductionCompOfCenterIso k F).hom.app X).f = (mapInductionObjIso F X).hom :=
  (rfl)

/-- The morphism underlying the inverse of `inductionCompOfCenterIso` is the inverse of
`mapInductionObjIso`. -/
@[simp]
theorem inductionCompOfCenterIso_inv_app_f (X : C) :
    ((inductionCompOfCenterIso k F).inv.app X).f = (mapInductionObjIso F X).inv :=
  (rfl)

variable (C) in
/-- Induction into the centre of the identity functor is induction into the Drinfeld centre, through
the equivalence `centerEquiv C`. -/
def inductionIdCompToCenterIso : induction k (𝟭 C) ⋙ toCenter C ≅ Center.induction k C :=
  (Iso.isoCompInverse (H := centerEquiv C)
    (inductionCompOfCenterIso k (𝟭 C) ≪≫ Functor.leftUnitor _)).symm

/-- On underlying objects, `inductionIdCompToCenterIso` matches the summands of the two induced
objects. -/
@[reassoc (attr := simp)]
theorem inductionIdCompToCenterIso_inv_app_f_π (X : C) (S : SimpleClasses C) :
    ((inductionIdCompToCenterIso k C).inv.app X).f ≫
        biproduct.π (inductionSummand (𝟭 C) X) S =
      biproduct.π (Center.inductionSummand X) S := by
  have h : ((inductionIdCompToCenterIso k C).inv.app X).f =
      𝟙 _ ≫ (mapInductionObjIso (𝟭 C) X).hom ≫ 𝟙 _ := by
    simp only [inductionIdCompToCenterIso, Iso.symm_inv, Iso.isoCompInverse_hom_app]
    rfl
  rw [h, Category.id_comp, Category.comp_id]
  refine (mapInductionObjIso_hom_π (𝟭 C) X S).trans ?_
  simp

variable [Simple (𝟙_ C)]

/-- The comparison of underlying objects carries the image of the unit of the absolute adjunction to
the unit of the relative one. -/
@[reassoc]
theorem map_unit_app_f_comp_mapInductionObjIso_hom (Z : Center C) :
    F.map ((Center.forgetInductionAdjunction k C).unit.app Z).f ≫ (mapInductionObjIso F Z.1).hom =
      ((forgetInductionAdjunction k F).unit.app ((ofCenter F).obj Z)).f := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  refine Eq.trans ?_ (forgetInductionAdjunction_unit_app_f_comp_π k F ((ofCenter F).obj Z) S).symm
  rw [ofCenter_obj_halfBraiding, HalfBraiding.map_β_hom]
  refine (Category.assoc _ _ _).trans <| (congrArg _ (mapInductionObjIso_hom_π F Z.1 S)).trans <|
    (F.map_comp_assoc _ _ _).symm.trans ?_
  exact (congrArg (F.map · ≫ _) (Center.forgetInductionAdjunction_unit_app_f_comp_π k C Z S)).trans
    (map_wedge F _ _)

/-- The comparison carries the image of the unit of the absolute adjunction to the unit of the
relative one. -/
@[reassoc]
theorem ofCenter_map_unit_app_comp_inductionCompOfCenterIso_hom_app (Z : Center C) :
    (ofCenter F).map ((Center.forgetInductionAdjunction k C).unit.app Z) ≫
        (inductionCompOfCenterIso k F).hom.app ((Center.forget C).obj Z) ≫
          (induction k F).map ((ofCenterCompForgetIso F).inv.app Z) =
      (forgetInductionAdjunction k F).unit.app ((ofCenter F).obj Z) := by
  rw [ofCenterCompForgetIso_inv_app]
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((induction k F).map_id _)).trans
    (Category.comp_id _))).trans ?_
  ext
  exact map_unit_app_f_comp_mapInductionObjIso_hom k F Z

/-- The comparison `inductionCompOfCenterIso` is the mate, under the adjunctions between forgetting
half-braidings and induction, of the identification `ofCenterCompForgetIso`. -/
theorem mateEquiv_ofCenterCompForgetIso_hom :
    mateEquiv (Center.forgetInductionAdjunction k C) (forgetInductionAdjunction k F)
        (ofCenterCompForgetIso F).hom = (inductionCompOfCenterIso k F).hom :=
  (Adjunction.mateEquiv_eq_iff_unit_compat _ _ _ _).2 fun Z ↦
    (ofCenter_map_unit_app_comp_inductionCompOfCenterIso_hom_app k F Z).symm

/-- If the unit of the absolute adjunction is a split monomorphism at `Z`, then so is the unit of
the relative adjunction at the transported object `(ofCenter F).obj Z`. -/
theorem isSplitMono_forgetInductionAdjunction_unit_app_ofCenter (Z : Center C)
    [IsSplitMono ((Center.forgetInductionAdjunction k C).unit.app Z)] :
    IsSplitMono ((forgetInductionAdjunction k F).unit.app ((ofCenter F).obj Z)) := by
  let e := (inductionCompOfCenterIso k F).app ((Center.forget C).obj Z) ≪≫
    (induction k F).mapIso ((ofCenterCompForgetIso F).symm.app Z)
  have h : (ofCenter F).map ((Center.forgetInductionAdjunction k C).unit.app Z) ≫ e.hom =
      (forgetInductionAdjunction k F).unit.app ((ofCenter F).obj Z) :=
    ofCenter_map_unit_app_comp_inductionCompOfCenterIso_hom_app k F Z
  refine IsSplitMono.mk' ⟨e.inv ≫
    (ofCenter F).map (retraction ((Center.forgetInductionAdjunction k C).unit.app Z)), ?_⟩
  refine (congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans ?_)
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp, IsSplitMono.id, Functor.map_id]
  rfl

end Fusion

end CategoryTheory.Functor.RelativeCenter
