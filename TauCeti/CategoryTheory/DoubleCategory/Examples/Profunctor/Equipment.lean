/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Profunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.CategoryTheory.Profunctor.Adjunction
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic

/-!
# Companions, conjoints, and fibrations in `ProfDbl`

Under the orientation of `TauCeti.ProfDbl.{u}` (`Loose C D := Profunctor.{u} C D` with loose
composition `P.comp Q`), every functor `F : C ⟶ D` admits:

* a **companion** `(toFunctor F).toProfunctor : Loose C D`, with unit
  `(toFunctor F).profunctorUnitMap` and counit `𝟙 (toFunctor F).toProfunctor`,
* a **conjoint** `(toFunctor F).toProfunctorRev : Loose D C`, with unit
  `(toFunctor F).profunctorUnitMap` and counit `𝟙 (toFunctor F).toProfunctorRev`,
* a bicategorical adjunction `companion F ⊣ conjoint F` in `LooseBicat ProfDbl.{u}` whose unit is
  an isomorphism iff `toFunctor F` is full and faithful.

Moreover, `PseudoDoubleCategory.srcTgt ProfDbl.{u}` from `LooseArrow ProfDbl.{u}` to
`ProfDbl.{u} × ProfDbl.{u}` is both a fibration (`Functor.IsFibered (srcTgt ProfDbl.{u})`) and an
opfibration (`Functor.IsFibered (srcTgt ProfDbl.{u}).op`), with cartesian restriction given by
`Q.whiskerLeft₂ (toFunctor F) (toFunctor G)` and cocartesian extension given by
`(conjoint F ⊙ P) ⊙ companion G`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Example 4.15.
-/

public section

universe u

open _root_.CategoryTheory

namespace TauCeti.ProfDbl

open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Companions and conjoints -/

section CompanionsConjoints

/-- The companion loose arrow of a functor `F : C ⟶ D` in `ProfDbl.{u}`:
`(toFunctor F).toProfunctor`. -/
-- Exposed so companion cells compute as natural transformations.
@[expose]
def companion {C D : ProfDbl.{u}} (F : C ⟶ D) : Loose C D :=
  (toFunctor F).toProfunctor

/-- The conjoint loose arrow of a functor `F : C ⟶ D` in `ProfDbl.{u}`:
`(toFunctor F).toProfunctorRev`. -/
-- Exposed so conjoint cells compute as natural transformations.
@[expose]
def conjoint {C D : ProfDbl.{u}} (F : C ⟶ D) : Loose D C :=
  (toFunctor F).toProfunctorRev

@[simp]
theorem companion_id (C : ProfDbl.{u}) : companion (𝟙 C) = looseId C :=
  Functor.toProfunctor_id C

@[simp]
theorem conjoint_id (C : ProfDbl.{u}) : conjoint (𝟙 C) = looseId C :=
  Functor.toProfunctorRev_id C

/-- The unit cell exhibiting `companion F` as a companion of `F`. -/
def companionUnit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    Cell (looseId C) (companion F) (𝟙 C) F :=
  (toFunctor F).profunctorUnitMap

/-- The natural transformation underlying `companionUnit F`. -/
theorem companionUnit_eq {C D : ProfDbl.{u}} (F : C ⟶ D) :
    companionUnit F = (toFunctor F).profunctorUnitMap := (rfl)

/-- The counit cell exhibiting `companion F` as a companion of `F`. -/
def companionCounit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    Cell (companion F) (looseId D) F (𝟙 D) :=
  𝟙 (toFunctor F).toProfunctor

/-- The natural transformation underlying `companionCounit F`. -/
theorem companionCounit_eq {C D : ProfDbl.{u}} (F : C ⟶ D) :
    companionCounit F = 𝟙 (toFunctor F).toProfunctor := (rfl)

/-- The companion unit pasted above its counit is the unit cell of `F`. -/
theorem companionUnit_vcomp_counit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    vcomp (companionUnit F) (companionCounit F) (Category.id_comp F) (Category.comp_id F) =
      unitCell F :=
  Functor.framedVComp_profunctorUnitMap_id_toProfunctor (toFunctor F)

/-- The loose composite of the companion unit and counit is the identity cell after applying the
loose unitors. -/
theorem companionUnit_hcomp_counit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    vcomp
        (vcomp (leftUnitorInv (companion F)) (hcomp (companionUnit F) (companionCounit F))
          (Category.id_comp _) (Category.id_comp _))
        (rightUnitor (companion F)) (Category.id_comp _) (Category.id_comp _) =
      cellId (companion F) := by
  rw [vcomp_eq, vcomp_eq, hcomp_eq, leftUnitorInv_eq, rightUnitor_eq, cellId_eq]
  simp only [globularOfNatTrans_eq]
  exact Profunctor.framedVComp_iso_sandwich _ _ _
    (Functor.framedHComp_profunctorUnitMap_id_toProfunctor_comp (toFunctor F))

/-- The unit cell exhibiting `conjoint F` as a conjoint of `F`. -/
def conjointUnit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    Cell (looseId C) (conjoint F) F (𝟙 C) :=
  (toFunctor F).profunctorUnitMap

/-- The natural transformation underlying `conjointUnit F`. -/
theorem conjointUnit_eq {C D : ProfDbl.{u}} (F : C ⟶ D) :
    conjointUnit F = (toFunctor F).profunctorUnitMap := (rfl)

/-- The counit cell exhibiting `conjoint F` as a conjoint of `F`. -/
def conjointCounit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    Cell (conjoint F) (looseId D) (𝟙 D) F :=
  𝟙 (toFunctor F).toProfunctorRev

/-- The natural transformation underlying `conjointCounit F`. -/
theorem conjointCounit_eq {C D : ProfDbl.{u}} (F : C ⟶ D) :
    conjointCounit F = 𝟙 (toFunctor F).toProfunctorRev := (rfl)

/-- The conjoint unit pasted above its counit is the unit cell of `F`. -/
theorem conjointUnit_vcomp_counit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    vcomp (conjointUnit F) (conjointCounit F) (Category.comp_id F) (Category.id_comp F) =
      unitCell F :=
  Functor.framedVComp_profunctorUnitMap_id_toProfunctorRev (toFunctor F)

/-- The loose composite of the conjoint counit and unit is the identity cell after applying the
loose unitors. -/
theorem conjointCounit_hcomp_unit {C D : ProfDbl.{u}} (F : C ⟶ D) :
    vcomp
        (vcomp (rightUnitorInv (conjoint F)) (hcomp (conjointCounit F) (conjointUnit F))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (conjoint F)) (Category.id_comp _) (Category.id_comp _) =
      cellId (conjoint F) := by
  rw [vcomp_eq, vcomp_eq, hcomp_eq, rightUnitorInv_eq, leftUnitor_eq, cellId_eq]
  simp only [globularOfNatTrans_eq]
  exact Profunctor.framedVComp_iso_sandwich _ _ _
    (Functor.framedHComp_id_toProfunctorRev_profunctorUnitMap_comp (toFunctor F))

end CompanionsConjoints

/-! ### Companion–conjoint adjunction in `LooseBicat ProfDbl` -/

section CompanionAdjunction

private def companionData {C D : ProfDbl.{u}} (F : C ⟶ D) : Companion F where
  loose := companion F
  unit := companionUnit F
  counit := companionCounit F
  unit_vcomp_counit := companionUnit_vcomp_counit F
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := companionUnit_hcomp_counit F

private def conjointData {C D : ProfDbl.{u}} (F : C ⟶ D) : Conjoint F where
  loose := conjoint F
  unit := conjointUnit F
  counit := conjointCounit F
  unit_vcomp_counit := conjointUnit_vcomp_counit F
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := conjointCounit_hcomp_unit F

/-- For any functor `F : C ⟶ D`, `companion F` is left adjoint to `conjoint F` in
`LooseBicat ProfDbl.{u}`. -/
def companionAdjunction {C D : ProfDbl.{u}} (F : C ⟶ D) :
    @Bicategory.Adjunction (LooseBicat ProfDbl.{u}) _ ⟨C⟩ ⟨D⟩ (companion F) (conjoint F) :=
  (companionData F).adjunction (conjointData F)

/-- The unit of `companionAdjunction F` is the loose composite of `companionUnit F` and
`conjointUnit F`, precomposed with the inverse left unitor of `looseId C`. -/
theorem companionAdjunction_unit_eq_hcomp {C D : ProfDbl.{u}} (F : C ⟶ D) :
    (companionAdjunction F).unit =
      vcomp (leftUnitorInv (looseId C)) (hcomp (companionUnit F) (conjointUnit F))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [companionAdjunction, Companion.adjunction_unit,
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
  rfl

/-- The counit of `companionAdjunction F` is the loose composite of `conjointCounit F` and
`companionCounit F`, postcomposed with the left unitor of `looseId D`. -/
theorem companionAdjunction_counit_eq_hcomp {C D : ProfDbl.{u}} (F : C ⟶ D) :
    (companionAdjunction F).counit =
      vcomp (hcomp (conjointCounit F) (companionCounit F)) (leftUnitor (looseId D))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [companionAdjunction, Companion.adjunction_counit,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
  rfl

/-- The adjunction unit is the profunctor adjunction unit viewed as a globular cell. -/
theorem companionAdjunction_unit_eq_globularOfNatTrans {C D : ProfDbl.{u}} (F : C ⟶ D) :
    (companionAdjunction F).unit =
      globularOfNatTrans (C := C) (D := C) (P := looseId C) (Q := companion F ⊙ conjoint F)
        (toFunctor F).toProfunctorAdjunction.unit := by
  rw [companionAdjunction_unit_eq_hcomp, Functor.toProfunctorAdjunction_unit_eq_framedHComp,
    vcomp_eq, hcomp_eq, leftUnitorInv_eq]
  symm
  simp only [globularOfNatTrans_eq]
  -- Tight identity functors reduce to identity frames of the underlying profunctors.
  erw [Profunctor.framedVComp_globular_left]
  apply cell_ext (C := C) (D := C) (C' := C) (D' := C)
  intro X Y p
  dsimp only [companionUnit, conjointUnit]
  -- Evaluate the globular inclusion after identifying the loose identity with Profunctor.id.
  erw [globularOfNatTrans_app_app_apply, NatTrans.comp_app_app_apply,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_hom_app_app_apply,
    NatTrans.comp_app_app_apply]

/-- The adjunction counit is the profunctor adjunction counit viewed as a globular cell. -/
theorem companionAdjunction_counit_eq_globularOfNatTrans {C D : ProfDbl.{u}} (F : C ⟶ D) :
    (companionAdjunction F).counit =
      globularOfNatTrans (C := D) (D := D) (P := conjoint F ⊙ companion F) (Q := looseId D)
        (toFunctor F).toProfunctorAdjunction.counit := by
  rw [companionAdjunction_counit_eq_hcomp, Functor.toProfunctorAdjunction_counit_eq_framedHComp,
    vcomp_eq, hcomp_eq, leftUnitor_eq]
  symm
  simp only [globularOfNatTrans_eq]
  -- Tight identity functors reduce to identity frames of the underlying profunctors.
  erw [Profunctor.framedVComp_globular_right]
  apply cell_ext (C := D) (D := D) (C' := D) (D' := D)
  intro X Y p
  dsimp only [conjointCounit, companionCounit]
  -- Evaluate the globular inclusion after identifying the loose identity with Profunctor.id.
  erw [globularOfNatTrans_app_app_apply, NatTrans.comp_app_app_apply,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_hom_app_app_apply,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂Map_app_app]

/-- The unit of `companion F ⊣ conjoint F` is an isomorphism iff `toFunctor F` is full and
faithful. -/
theorem isIso_companionAdjunction_unit_iff {C D : ProfDbl.{u}} (F : C ⟶ D) :
    IsIso (companionAdjunction F).unit ↔ (toFunctor F).Full ∧ (toFunctor F).Faithful := by
  rw [companionAdjunction_unit_eq_globularOfNatTrans]
  -- The `LooseBicat` hom-category is definitionally `LooseHom C C`; `erw` unfolds that wrapper.
  erw [isIso_globularOfNatTrans_iff]
  exact Functor.isIso_toProfunctorAdjunction_unit_iff (toFunctor F)

/-- The unit of `companion F ⊣ conjoint F` is an isomorphism iff `toFunctor F` admits a
`Functor.FullyFaithful` witness. -/
theorem isIso_companionAdjunction_unit_iff_nonempty_fullyFaithful {C D : ProfDbl.{u}}
    (F : C ⟶ D) :
    IsIso (companionAdjunction F).unit ↔ Nonempty (toFunctor F).FullyFaithful := by
  rw [companionAdjunction_unit_eq_globularOfNatTrans]
  -- The `LooseBicat` hom-category is definitionally `LooseHom C C`; `erw` unfolds that wrapper.
  erw [isIso_globularOfNatTrans_iff]
  exact Functor.isIso_toProfunctorAdjunction_unit_iff_nonempty_fullyFaithful (toFunctor F)

end CompanionAdjunction

/-! ### Cartesian restrictions and fibration structure -/

section Restriction

/-- Restriction of a profunctor `Q : Loose C' D'` along functors `(F, G)`. -/
-- Exposed so restriction cells compute as natural transformations.
@[expose]
def restrict {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (Q : Profunctor.{u} C' D') (G : D ⟶ D') :
    Profunctor.{u} C D :=
  Q.whiskerLeft₂ (toFunctor F) (toFunctor G)

/-- Restriction along `(F, G)` is globularly isomorphic to `(companion F ⊙ Q) ⊙ conjoint G`. -/
def restrictIso {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (Q : Profunctor.{u} C' D') (G : D ⟶ D') :
    Iso (C := LooseHom C D) ((companion F ⊙ Q) ⊙ conjoint G) (restrict F Q G) :=
  (ofProfCat.{u}.mapFunctor (ProfCat.of C) (ProfCat.of D)).mapIso
    ((toFunctor F).toProfunctorCompCompToProfunctorRevIso Q (toFunctor G))

@[simp]
theorem restrictIso_hom {C D C' D' : ProfDbl.{u}} (F : C ⟶ C')
    (Q : Profunctor.{u} C' D') (G : D ⟶ D') :
    (restrictIso F Q G).hom =
      globularOfNatTrans
        ((toFunctor F).toProfunctorCompCompToProfunctorRevIso Q (toFunctor G)).hom := (rfl)

@[simp]
theorem restrictIso_inv {C D C' D' : ProfDbl.{u}} (F : C ⟶ C')
    (Q : Profunctor.{u} C' D') (G : D ⟶ D') :
    (restrictIso F Q G).inv =
      globularOfNatTrans
        ((toFunctor F).toProfunctorCompCompToProfunctorRevIso Q (toFunctor G)).inv := (rfl)

/-- The canonical cartesian cell from `restrict F Q G` to `Q` with frames `(F, G)`. -/
def restrictCell {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (Q : Loose C' D') (G : D ⟶ D') :
    Cell (restrict F Q G) Q F G :=
  𝟙 _

/-- The restriction cell is the identity transformation of the restricted profunctor. -/
theorem restrictCell_eq {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (Q : Loose C' D')
    (G : D ⟶ D') : restrictCell F Q G = 𝟙 (restrict F Q G) := (rfl)

/-- Cartesian factorization of a cell `θ : Cell P Q F' G'` through `restrictCell F Q G`. -/
def restrictLift {C D C' D' A B : ProfDbl.{u}} (F : C ⟶ C') (Q : Profunctor.{u} C' D')
    (G : D ⟶ D') {P : Profunctor.{u} A B} {H : A ⟶ C} {K : B ⟶ D} {F' : A ⟶ C'} {G' : B ⟶ D'}
    (hF : H ≫ F = F') (hG : K ≫ G = G') (θ : Cell P Q F' G') :
    Cell P (restrict F Q G) H K :=
  let θ' : P ⟶ Q.whiskerLeft₂ (toFunctor F') (toFunctor G') := θ
  θ' ≫ eqToHom (by subst hF hG; rfl) ≫
    (Q.whiskerLeft₂CompIso (toFunctor H) (toFunctor K) (toFunctor F) (toFunctor G)).inv

/-- The cartesian lift pasted above `restrictCell F Q G` recovers `θ`. -/
theorem restrictLift_vcomp_restrictCell {C D C' D' A B : ProfDbl.{u}}
    (F : C ⟶ C') (Q : Profunctor.{u} C' D') (G : D ⟶ D')
    {P : Profunctor.{u} A B} {H : A ⟶ C} {K : B ⟶ D} {F' : A ⟶ C'} {G' : B ⟶ D'}
    (hF : H ≫ F = F') (hG : K ≫ G = G') (θ : Cell P Q F' G') :
    vcomp (restrictLift F Q G hF hG θ) (restrictCell F Q G) hF hG = θ := by
  subst hF hG
  ext X Y p
  dsimp only [vcomp_eq, restrictLift, restrictCell]
  -- Restriction and composite-frame types agree at default transparency;
  -- component lemmas reduce the transport to identity evaluation.
  erw [Profunctor.framedVComp_app_app_apply, NatTrans.comp_app_app_apply,
    Profunctor.whiskerLeft₂CompIso_inv_app_app_apply]
  rfl

/-- Any cell pasted above `restrictCell F Q G` to yield `θ` equals `restrictLift F Q G`. -/
theorem restrictLift_unique {C D C' D' A B : ProfDbl.{u}}
    (F : C ⟶ C') (Q : Profunctor.{u} C' D') (G : D ⟶ D')
    {P : Profunctor.{u} A B} {H : A ⟶ C} {K : B ⟶ D} {F' : A ⟶ C'} {G' : B ⟶ D'}
    (hF : H ≫ F = F') (hG : K ≫ G = G') (θ : Cell P Q F' G')
    (φ : Cell P (restrict F Q G) H K)
    (hφ : vcomp φ (restrictCell F Q G) hF hG = θ) :
    φ = restrictLift F Q G hF hG θ := by
  subst hF hG
  rw [← hφ]
  ext X Y p
  dsimp only [vcomp_eq, restrictLift, restrictCell]
  -- Restriction and composite-frame types agree at default transparency;
  -- component lemmas reduce the transport to identity evaluation.
  erw [NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂CompIso_inv_app_app_apply,
    Profunctor.framedVComp_app_app_apply]
  rfl

/-- The morphism in `LooseArrow ProfDbl.{u}` representing `restrictCell F Q G`. -/
def restrictHom {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (Q : Loose C' D') (G : D ⟶ D') :
    (⟨C, D, restrict F Q G⟩ : LooseArrow ProfDbl.{u}) ⟶ ⟨C', D', Q⟩ :=
  ⟨F, G, restrictCell F Q G⟩

/-- `restrictHom F Q G` is strongly cartesian for `srcTgt ProfDbl.{u}` over `(F, G)`. -/
theorem isStronglyCartesian_restrictHom {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (Q : Loose C' D') (G : D ⟶ D') :
    (PseudoDoubleCategory.srcTgt ProfDbl.{u}).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom F G) (restrictHom F Q G) := by
  refine { toIsHomLift := Functor.isHomLift_iff_map_eq.mpr rfl,
           universal_property' := ?_ }
  intro X g φ hφ
  rcases X with ⟨Xsrc, Xtgt, P⟩
  let gl : Xsrc ⟶ C := g.1
  let gr : Xtgt ⟶ D := g.2
  obtain ⟨hF, hG⟩ := (LooseArrow.isHomLift_srcTgt_iff (gl ≫ F) (gr ≫ G) φ).mp hφ
  refine ⟨⟨gl, gr, restrictLift F Q G hF.symm hG.symm φ.cell⟩,
    ⟨Functor.isHomLift_iff_map_eq.mpr (Prod.ext rfl rfl), ?_⟩, ?_⟩
  · refine LooseArrow.Hom.ext' hF.symm hG.symm ?_
    rw [LooseArrow.comp_cell]
    dsimp only [restrictHom]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl hF.symm hG.symm).trans
      (heq_of_eq (restrictLift_vcomp_restrictCell F Q G hF.symm hG.symm φ.cell))
  · rintro ⟨Hl, Kr, ψ⟩ ⟨hψ₁, hψ₂⟩
    have hlift := Functor.isHomLift_iff_map_eq.mp hψ₁
    obtain ⟨rfl, rfl⟩ : Hl = gl ∧ Kr = gr :=
      ⟨congrArg Prod.fst hlift, congrArg Prod.snd hlift⟩
    let ψ' : (⟨Xsrc, Xtgt, P⟩ : LooseArrow ProfDbl.{u}) ⟶ ⟨C, D, restrict F Q G⟩ := ⟨gl, gr, ψ⟩
    have hheq : HEq (ψ' ≫ restrictHom F Q G).cell φ.cell := by rw [hψ₂]
    rw [LooseArrow.comp_cell] at hheq
    dsimp only [restrictHom] at hheq
    have hcell : vcomp ψ (restrictCell F Q G) hF.symm hG.symm = φ.cell :=
      eq_of_heq ((PseudoDoubleCategory.vcomp_heq_vcomp ψ (restrictCell F Q G)
        hF.symm hG.symm rfl rfl).trans hheq)
    exact LooseArrow.Hom.ext' rfl rfl (heq_of_eq
      (restrictLift_unique F Q G hF.symm hG.symm φ.cell ψ hcell))

/-- `PseudoDoubleCategory.srcTgt ProfDbl.{u}` is a fibration. -/
instance isFibered_srcTgt : (PseudoDoubleCategory.srcTgt ProfDbl.{u}).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X ⟨C, D⟩ f =>
    ⟨⟨C, D, restrict f.1 X.loose f.2⟩, restrictHom f.1 X.loose f.2,
      isStronglyCartesian_restrictHom f.1 X.loose f.2⟩

end Restriction

/-! ### Cocartesian extensions and opfibration structure -/

section Extension

/-- Extension of a profunctor `P : Loose C D` along functors `(F, G)`:
`(conjoint F ⊙ P) ⊙ companion G`. -/
-- Exposed so extension cells compute through the companion/conjoint adjunctions.
@[expose]
def extend {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') :
    Profunctor.{u} C' D' :=
  ((conjoint F).comp P).comp (companion G)

/-- Bijection between natural transformations `(extend F P G ⟶ S)` and cells `Cell P S F G`. -/
def extendCellEquiv {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') (S : Profunctor.{u} C' D') :
    (extend F P G ⟶ S) ≃ Cell P S F G :=
  let adjF : @Bicategory.Adjunction ProfCat.{u, u} _ (ProfCat.of C) (ProfCat.of C')
      (toFunctor F).toProfunctor (toFunctor F).toProfunctorRev :=
    (toFunctor F).toProfunctorAdjunction
  let adjG : @Bicategory.Adjunction ProfCat.{u, u} _ (ProfCat.of D) (ProfCat.of D')
      (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev :=
    (toFunctor G).toProfunctorAdjunction
  (adjG.homEquiv₂ (a := ProfCat.of C') (g := (conjoint F).comp P) (h := S)).trans <|
    (adjF.homEquiv₁ (d := ProfCat.of D) (g := P) (h := S.comp (conjoint G))).symm.trans <|
      (Iso.homCongr (Iso.refl P)
          ((Bicategory.associator (B := ProfCat.{u, u}) (a := ProfCat.of C)
            (b := ProfCat.of C') (c := ProfCat.of D') (d := ProfCat.of D)
            (toFunctor F).toProfunctor S (toFunctor G).toProfunctorRev).symm ≪≫
            (toFunctor F).toProfunctorCompCompToProfunctorRevIso S (toFunctor G)))

/-- The extension bijection inserts the two companion–conjoint adjunction units. -/
theorem extendCellEquiv_apply {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') (S : Profunctor.{u} C' D')
    (φ : extend F P G ⟶ S) :
    extendCellEquiv F P G S φ =
      P.leftUnitor.inv ≫
        Profunctor.whiskerRight P (toFunctor F).toProfunctorAdjunction.unit ≫
        ((toFunctor F).toProfunctor.associator (toFunctor F).toProfunctorRev P).hom ≫
        (toFunctor F).toProfunctor.whiskerLeft
          (((toFunctor F).toProfunctorRev.comp P).rightUnitor.inv ≫
            ((toFunctor F).toProfunctorRev.comp P).whiskerLeft
              (toFunctor G).toProfunctorAdjunction.unit ≫
            (((toFunctor F).toProfunctorRev.comp P).associator
              (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev).inv ≫
            Profunctor.whiskerRight (toFunctor G).toProfunctorRev φ) ≫
        ((toFunctor F).toProfunctor.associator S (toFunctor G).toProfunctorRev).inv ≫
        ((toFunctor F).toProfunctorCompCompToProfunctorRevIso S (toFunctor G)).hom := by
  -- The defining equivalence is a composite of the two adjunction hom-equivalences
  -- and homCongr. Their toFun projections give these unit insertions; the ProfCat
  -- operations are the profunctor operations. Only association and identities remain.
  change (𝟙 P ≫
      (P.leftUnitor.inv ≫
        Profunctor.whiskerRight P (toFunctor F).toProfunctorAdjunction.unit ≫
        ((toFunctor F).toProfunctor.associator (toFunctor F).toProfunctorRev P).hom ≫
        (toFunctor F).toProfunctor.whiskerLeft
          (((toFunctor F).toProfunctorRev.comp P).rightUnitor.inv ≫
            ((toFunctor F).toProfunctorRev.comp P).whiskerLeft
              (toFunctor G).toProfunctorAdjunction.unit ≫
            (((toFunctor F).toProfunctorRev.comp P).associator
              (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev).inv ≫
            Profunctor.whiskerRight (toFunctor G).toProfunctorRev φ)) ≫
      (((toFunctor F).toProfunctor.associator S (toFunctor G).toProfunctorRev).inv ≫
        ((toFunctor F).toProfunctorCompCompToProfunctorRevIso S (toFunctor G)).hom)) = _
  simp only [Category.id_comp, Category.assoc]

/-- The inverse extension bijection removes the two companion–conjoint adjunction units. -/
theorem extendCellEquiv_symm_apply {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') (S : Profunctor.{u} C' D')
    (θ : Cell P S F G) :
    (extendCellEquiv F P G S).symm θ =
      ((toFunctor G).toProfunctorAdjunction.homEquiv₂
        (a := ProfCat.of C') (g := (conjoint F).comp P) (h := S)).symm
        ((toFunctor F).toProfunctorAdjunction.homEquiv₁
          (d := ProfCat.of D) (g := P) (h := S.comp (conjoint G))
          (θ ≫ ((toFunctor F).toProfunctorCompCompToProfunctorRevIso S (toFunctor G)).inv ≫
            ((toFunctor F).toProfunctor.associator S (toFunctor G).toProfunctorRev).hom)) := by
  rfl

private theorem extendCellEquiv_comp_aux {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') {S T : Profunctor.{u} C' D'}
    (φ : ((toFunctor F).toProfunctorRev.comp P).comp (toFunctor G).toProfunctor ⟶ S) (ψ : S ⟶ T) :
    P.leftUnitor.inv ≫
      Profunctor.whiskerRight P (toFunctor F).toProfunctorAdjunction.unit ≫
      ((toFunctor F).toProfunctor.associator (toFunctor F).toProfunctorRev P).hom ≫
      (toFunctor F).toProfunctor.whiskerLeft
        (((toFunctor F).toProfunctorRev.comp P).rightUnitor.inv ≫
          ((toFunctor F).toProfunctorRev.comp P).whiskerLeft
            (toFunctor G).toProfunctorAdjunction.unit ≫
          (((toFunctor F).toProfunctorRev.comp P).associator
            (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev).inv ≫
          Profunctor.whiskerRight (toFunctor G).toProfunctorRev (φ ≫ ψ)) ≫
      ((toFunctor F).toProfunctor.associator T (toFunctor G).toProfunctorRev).inv ≫
      ((toFunctor F).toProfunctorCompCompToProfunctorRevIso T (toFunctor G)).hom =
    (P.leftUnitor.inv ≫
      Profunctor.whiskerRight P (toFunctor F).toProfunctorAdjunction.unit ≫
      ((toFunctor F).toProfunctor.associator (toFunctor F).toProfunctorRev P).hom ≫
      (toFunctor F).toProfunctor.whiskerLeft
        (((toFunctor F).toProfunctorRev.comp P).rightUnitor.inv ≫
          ((toFunctor F).toProfunctorRev.comp P).whiskerLeft
            (toFunctor G).toProfunctorAdjunction.unit ≫
          (((toFunctor F).toProfunctorRev.comp P).associator
            (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev).inv ≫
          Profunctor.whiskerRight (toFunctor G).toProfunctorRev φ) ≫
      ((toFunctor F).toProfunctor.associator S (toFunctor G).toProfunctorRev).inv ≫
      ((toFunctor F).toProfunctorCompCompToProfunctorRevIso S (toFunctor G)).hom) ≫
    Profunctor.whiskerLeft₂Map ψ (toFunctor F) (toFunctor G) := by
  have hswap :
      (toFunctor F).toProfunctor.whiskerLeft
          (Profunctor.whiskerRight (toFunctor G).toProfunctorRev ψ) ≫
        ((toFunctor F).toProfunctor.associator T (toFunctor G).toProfunctorRev).inv =
      ((toFunctor F).toProfunctor.associator S (toFunctor G).toProfunctorRev).inv ≫
        Profunctor.whiskerRight (toFunctor G).toProfunctorRev
          ((toFunctor F).toProfunctor.whiskerLeft ψ) := by
    simp
  rw [Profunctor.comp_whiskerRight]
  calc
    _ = P.leftUnitor.inv ≫
          Profunctor.whiskerRight P (toFunctor F).toProfunctorAdjunction.unit ≫
          ((toFunctor F).toProfunctor.associator (toFunctor F).toProfunctorRev P).hom ≫
          ((toFunctor F).toProfunctor.whiskerLeft
            (((toFunctor F).toProfunctorRev.comp P).rightUnitor.inv ≫
              ((toFunctor F).toProfunctorRev.comp P).whiskerLeft
                (toFunctor G).toProfunctorAdjunction.unit ≫
              (((toFunctor F).toProfunctorRev.comp P).associator
                (toFunctor G).toProfunctor (toFunctor G).toProfunctorRev).inv ≫
              Profunctor.whiskerRight (toFunctor G).toProfunctorRev φ) ≫
            ((toFunctor F).toProfunctor.whiskerLeft
              (Profunctor.whiskerRight (toFunctor G).toProfunctorRev ψ) ≫
            ((toFunctor F).toProfunctor.associator T (toFunctor G).toProfunctorRev).inv)) ≫
          ((toFunctor F).toProfunctorCompCompToProfunctorRevIso T (toFunctor G)).hom := by
      simp only [Profunctor.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [hswap]
      simp only [Category.assoc, Functor.toProfunctorCompCompToProfunctorRevIso_hom_naturality]

/-- `extendCellEquiv` is natural with respect to postcomposition by natural transformations
`ψ : S ⟶ T`. -/
theorem extendCellEquiv_naturality {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') {S T : Profunctor.{u} C' D'}
    (φ : extend F P G ⟶ S) (ψ : S ⟶ T) :
    extendCellEquiv F P G T (φ ≫ ψ) =
      extendCellEquiv F P G S φ ≫ Profunctor.whiskerLeft₂Map ψ (toFunctor F) (toFunctor G) := by
  rw [extendCellEquiv_apply, extendCellEquiv_apply]
  exact extendCellEquiv_comp_aux F P G φ ψ

/-- The canonical opcartesian cell from `P` to `extend F P G` with frames `(F, G)`. -/
def extendCell {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') :
    Cell P (extend F P G) F G :=
  extendCellEquiv F P G (extend F P G) (𝟙 _)

/-- Postcomposing the extension cell by a transformation realizes the extension bijection. -/
theorem extendCell_comp_whiskerLeft₂Map {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D') {S : Profunctor.{u} C' D'}
    (φ : extend F P G ⟶ S) :
    (extendCell F P G : P ⟶ (extend F P G).whiskerLeft₂ (toFunctor F) (toFunctor G)) ≫
        Profunctor.whiskerLeft₂Map φ (toFunctor F) (toFunctor G) =
      extendCellEquiv F P G S φ := by
  simpa [extendCell] using (extendCellEquiv_naturality F P G (𝟙 _) φ).symm

/-- Opcartesian factorization of a cell `θ : Cell P R F' G'` through `extendCell F P G`. -/
def extendDesc {C D C' D' E₁ E₂ : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D')
    {R : Profunctor.{u} E₁ E₂} {H : C' ⟶ E₁} {K : D' ⟶ E₂} {F' : C ⟶ E₁} {G' : D ⟶ E₂}
    (hF : F ≫ H = F') (hG : G ≫ K = G') (θ : Cell P R F' G') :
    Cell (extend F P G) R H K :=
  let θ' : P ⟶ R.whiskerLeft₂ (toFunctor F') (toFunctor G') := θ
  (extendCellEquiv F P G (R.whiskerLeft₂ (toFunctor H) (toFunctor K))).symm
    (θ' ≫ eqToHom (by subst hF hG; rfl) ≫
      (R.whiskerLeft₂CompIso (toFunctor F) (toFunctor G) (toFunctor H) (toFunctor K)).inv)

private lemma vcomp_extend_eq {C D C' D' E₁ E₂ : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D')
    {R : Profunctor.{u} E₁ E₂} {H : C' ⟶ E₁} {K : D' ⟶ E₂}
    (α : Cell P (extend F P G) F G) (β : Cell (extend F P G) R H K) :
    vcomp α β rfl rfl =
      (α : P ⟶ (extend F P G).whiskerLeft₂ (toFunctor F) (toFunctor G)) ≫
        Profunctor.whiskerLeft₂Map
          (β : extend F P G ⟶ R.whiskerLeft₂ (toFunctor H) (toFunctor K))
          (toFunctor F) (toFunctor G) ≫
        (R.whiskerLeft₂CompIso (toFunctor F) (toFunctor G) (toFunctor H) (toFunctor K)).hom := by
  ext X Y p
  dsimp only [vcomp_eq]
  -- Evaluate the specified frame transport with the profunctor component API.
  erw [Profunctor.framedVComp_app_app_apply, NatTrans.comp_app_app_apply,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂Map_app_app,
    Profunctor.whiskerLeft₂CompIso_hom_app_app_apply]
  rfl

/-- `extendCell F P G` pasted above `extendDesc F P G` recovers `θ`. -/
theorem extendCell_vcomp_extendDesc {C D C' D' E₁ E₂ : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D')
    {R : Profunctor.{u} E₁ E₂} {H : C' ⟶ E₁} {K : D' ⟶ E₂} {F' : C ⟶ E₁} {G' : D ⟶ E₂}
    (hF : F ≫ H = F') (hG : G ≫ K = G') (θ : Cell P R F' G') :
    vcomp (extendCell F P G) (extendDesc F P G hF hG θ) hF hG = θ := by
  subst hF hG
  rw [vcomp_extend_eq, ← Category.assoc, extendCell_comp_whiskerLeft₂Map]
  dsimp only [extendDesc]
  rw [Equiv.apply_symm_apply]
  -- After substituting the frames, their functor transport is reflexive;
  -- default transparency identifies the restricted extension with its profunctor expression.
  erw [eqToHom_refl, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Any cell pasted below `extendCell F P G` to yield `θ` equals `extendDesc F P G`. -/
theorem extendDesc_unique {C D C' D' E₁ E₂ : ProfDbl.{u}}
    (F : C ⟶ C') (P : Profunctor.{u} C D) (G : D ⟶ D')
    {R : Profunctor.{u} E₁ E₂} {H : C' ⟶ E₁} {K : D' ⟶ E₂} {F' : C ⟶ E₁} {G' : D ⟶ E₂}
    (hF : F ≫ H = F') (hG : G ≫ K = G') (θ : Cell P R F' G')
    (φ : Cell (extend F P G) R H K)
    (hφ : vcomp (extendCell F P G) φ hF hG = θ) :
    φ = extendDesc F P G hF hG θ := by
  subst hF hG
  rw [← hφ, vcomp_extend_eq, ← Category.assoc, extendCell_comp_whiskerLeft₂Map]
  dsimp only [extendDesc]
  -- After substituting the frames, their functor transport is reflexive;
  -- default transparency identifies the restricted extension with its profunctor expression.
  erw [eqToHom_refl, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Equiv.symm_apply_apply]

/-- The morphism in `LooseArrow ProfDbl.{u}` representing `extendCell F P G`. -/
def extendHom {C D C' D' : ProfDbl.{u}} (F : C ⟶ C') (P : Loose C D) (G : D ⟶ D') :
    (⟨C, D, P⟩ : LooseArrow ProfDbl.{u}) ⟶ ⟨C', D', extend F P G⟩ :=
  ⟨F, G, extendCell F P G⟩

/-- `extendHom F P G` is strongly cocartesian for `srcTgt ProfDbl.{u}` over `(F, G)`. -/
theorem isStronglyCocartesian_extendHom {C D C' D' : ProfDbl.{u}}
    (F : C ⟶ C') (P : Loose C D) (G : D ⟶ D') :
    (PseudoDoubleCategory.srcTgt ProfDbl.{u}).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom F G) (extendHom F P G) := by
  refine { toIsHomLift := Functor.isHomLift_iff_map_eq.mpr rfl,
           universal_property' := ?_ }
  intro Y g φ hφ
  rcases Y with ⟨Ysrc, Ytgt, Q⟩
  let gl : C' ⟶ Ysrc := g.1
  let gr : D' ⟶ Ytgt := g.2
  obtain ⟨hF, hG⟩ := (LooseArrow.isHomLift_srcTgt_iff (F ≫ gl) (G ≫ gr) φ).mp hφ
  refine ⟨⟨gl, gr, extendDesc F P G hF.symm hG.symm φ.cell⟩,
    ⟨Functor.isHomLift_iff_map_eq.mpr (Prod.ext rfl rfl), ?_⟩, ?_⟩
  · refine LooseArrow.Hom.ext' hF.symm hG.symm ?_
    rw [LooseArrow.comp_cell]
    dsimp only [extendHom]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl hF.symm hG.symm).trans
      (heq_of_eq (extendCell_vcomp_extendDesc F P G hF.symm hG.symm φ.cell))
  · rintro ⟨Hl, Kr, ψ⟩ ⟨hψ₁, hψ₂⟩
    have hlift := Functor.isHomLift_iff_map_eq.mp hψ₁
    obtain ⟨rfl, rfl⟩ : Hl = gl ∧ Kr = gr :=
      ⟨congrArg Prod.fst hlift, congrArg Prod.snd hlift⟩
    let ψ' : (⟨C', D', extend F P G⟩ : LooseArrow ProfDbl.{u}) ⟶ ⟨Ysrc, Ytgt, Q⟩ := ⟨gl, gr, ψ⟩
    have hheq : HEq (extendHom F P G ≫ ψ').cell φ.cell := by rw [hψ₂]
    rw [LooseArrow.comp_cell] at hheq
    dsimp only [extendHom] at hheq
    have hcell : vcomp (extendCell F P G) ψ hF.symm hG.symm = φ.cell :=
      eq_of_heq ((PseudoDoubleCategory.vcomp_heq_vcomp (extendCell F P G) ψ
        hF.symm hG.symm rfl rfl).trans hheq)
    exact LooseArrow.Hom.ext' rfl rfl (heq_of_eq
      (extendDesc_unique F P G hF.symm hG.symm φ.cell ψ hcell))

/-- `(PseudoDoubleCategory.srcTgt ProfDbl.{u}).op` is a fibration (i.e. `srcTgt ProfDbl.{u}` is
an opfibration). -/
instance isFibered_srcTgt_op : (PseudoDoubleCategory.srcTgt ProfDbl.{u}).op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).mpr fun X ⟨C', D'⟩ f =>
    ⟨⟨C', D', extend f.1 X.loose f.2⟩, extendHom f.1 X.loose f.2,
      isStronglyCocartesian_extendHom f.1 X.loose f.2⟩

end Extension

end TauCeti.ProfDbl
