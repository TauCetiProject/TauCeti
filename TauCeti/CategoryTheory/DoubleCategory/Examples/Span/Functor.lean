/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Span.Functor

/-!
# Double functoriality of spans

A functor between categories with pullbacks acts on spans and framed cells by applying it
to every object and arrow. This gives a normal oplax double functor `SpanDbl.mapOplax`.
Its composition comparison is the canonical map from the image of a pullback to the
pullback of the images. All these comparisons are invertible exactly when the functor
preserves pullbacks; in that case `SpanDbl.mapPseudo` is a pseudo double functor.

Natural transformations give tight transformations, packaged as the hom-category functor
`SpanDbl.mapFunctor`. The construction reuses `CategoryTheory.Span.SpanBicat.mapOplax`
and `CategoryTheory.Span.FramedHom.ofNatTrans`, including their coherence laws.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20.
-/

public section

universe u₁ v₁ u₂ v₂

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct Bicategory

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]

/-- Apply a functor to every object and arrow of a span and of a framed span cell. -/
-- Exposed so the endpoint and loose-arrow maps compute in the dependent comparison-cell types.
@[expose, implicit_reducible]
def mapPrelax (F : C ⥤ D) : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D) where
  obj a := ⟨F.obj a.of⟩
  map f := InducedCategory.homMk (F.map f.hom)
  map_id a := InducedCategory.hom_ext (F.map_id a.of)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f.hom g.hom)
  mapLoose m := Span.map F (by simp) (by simp) m
  mapCell α := FramedHom.map F (by simp) (by simp) α
  mapCell_id m := by
    apply cell_ext
    rw [cell_cast_hom]
    exact F.map_id m.apex
  mapCell_vcomp α β hf hg :=
    FramedHom.map_vcomp F (by simp) (by simp) α β
      (congrArg InducedCategory.Hom.hom hf) (congrArg InducedCategory.Hom.hom hg)

@[simp]
theorem mapPrelax_toFunctor (F : C ⥤ D) :
    (mapPrelax F).toFunctor = (isoCat C).functor ⋙ F ⋙ (isoCat D).inverse := by
  rw [isoCat_functor, isoCat_inverse]
  -- The explicit object and arrow fields of mapPrelax are those of this composite.
  rfl

theorem mapPrelax_obj (F : C ⥤ D) (a : SpanDbl C) :
    (mapPrelax F).obj a = ⟨F.obj a.of⟩ := (rfl)

@[simp]
theorem mapPrelax_map_hom (F : C ⥤ D) {a b : SpanDbl C} (f : a ⟶ b) :
    ((mapPrelax F).map f).hom = F.map f.hom := (rfl)

@[simp]
theorem mapPrelax_mapLoose (F : C ⥤ D) {a b : SpanDbl C} (m : Loose a b) :
    (mapPrelax F).mapLoose m = Span.map F (by simp) (by simp) m := (rfl)

@[simp]
theorem mapPrelax_mapCell_hom (F : C ⥤ D) {a b c d : SpanDbl C}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    FramedHom.hom ((mapPrelax F).mapCell α) = F.map (FramedHom.hom α) := (rfl)

@[simp]
theorem mapPrelax_mapGlobular_hom (F : C ⥤ D) {a b : SpanDbl C}
    {m n : Loose a b} (α : Globular m n) :
    FramedHom.hom ((mapPrelax F).mapGlobular α) = F.map (FramedHom.hom α) := by
  rw [PrelaxDoubleFunctor.mapGlobular_def, cell_cast_hom, mapPrelax_mapCell_hom]

private theorem globular_whiskerLeft_globularEquiv_symm_hom {a b c : SpanDbl C}
    (m : Loose a b) {n n' : Loose b c}
    (β : Quiver.Hom (V := (⟨b.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨c.of⟩) n n') :
    FramedHom.hom (Globular.whiskerLeft m ((FramedHom.globularEquiv _ _).symm β)) =
      (@Bicategory.whiskerLeft (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ m n n' β).hom := by
  simpa only [LooseBicat.whiskerLeft_def] using
    looseBicat_whiskerLeft_hom_eq (x := ⟨a⟩) (y := ⟨b⟩) (z := ⟨c⟩) m
      (FramedHom.globularEquiv_symm_apply_hom _ _ β)

private theorem globular_whiskerRight_globularEquiv_symm_hom {a b c : SpanDbl C}
    {m m' : Loose a b}
    (α : Quiver.Hom (V := (⟨a.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨b.of⟩) m m') (n : Loose b c) :
    FramedHom.hom (Globular.whiskerRight ((FramedHom.globularEquiv _ _).symm α) n) =
      (@Bicategory.whiskerRight (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ m m' α n).hom := by
  simpa only [LooseBicat.whiskerRight_def] using
    looseBicat_whiskerRight_hom_eq (x := ⟨a⟩) (y := ⟨b⟩) (z := ⟨c⟩) n
      (FramedHom.globularEquiv_symm_apply_hom _ _ α)

/-- The normal oplax double functor on spans induced by an arbitrary functor.
The loose composition comparison is the canonical comparison of pullbacks. -/
-- Exposed so the endpoint, loose-arrow and comparison maps compute in dependent APIs.
@[expose, implicit_reducible]
noncomputable def mapOplax (F : C ⥤ D) : OplaxDoubleFunctor (SpanDbl C) (SpanDbl D) where
  toPrelaxDoubleFunctor := mapPrelax F
  mapUnit a := (FramedHom.globularEquiv _ _).symm
    (SpanBicat.mapIdIso (Wₗ := ⊤) (Wᵣ := ⊤) F (by simp) (by simp) ⟨a.of⟩).hom
  mapComp {a b c} m n := (FramedHom.globularEquiv _ _).symm
    (SpanBicat.mapComp (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) F (by simp) (by simp) m n)
  mapUnit_naturality {a c} f := by
    exact FramedHom.map_unitCell (X := ⟨a.of⟩) (Y := ⟨c.of⟩) F (by simp) (by simp) f.hom
  mapComp_naturality {a b c a' b' c'} {m m' n n' f g h} α β := by
    exact FramedHom.map_hcomp_vcomp_mapComp (X₁ := ⟨a.of⟩) (Y₁ := ⟨b.of⟩) (Z₁ := ⟨c.of⟩)
      (X₂ := ⟨a'.of⟩) (Y₂ := ⟨b'.of⟩) (Z₂ := ⟨c'.of⟩) F (by simp) (by simp) α β
  mapComp_assoc {a b c d} m n p := by
    apply cell_ext
    have h := congrArg Span.Hom.hom
      ((SpanBicat.mapOplax (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤)
        F (by simp) (by simp)).map₂_associator
          (a := ⟨a.of⟩) (b := ⟨b.of⟩) (c := ⟨c.of⟩) (d := ⟨d.of⟩) m n p)
    simp +instances only [globular_comp_hom, mapPrelax_mapGlobular_hom, associator_hom,
      globular_whiskerLeft_globularEquiv_symm_hom,
      globular_whiskerRight_globularEquiv_symm_hom,
      FramedHom.globularEquiv_symm_apply_hom]
    exact h
  mapUnit_left {a b} m := by
    apply cell_ext
    have h := congrArg Span.Hom.hom
      ((SpanBicat.mapOplax (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤)
        F (by simp) (by simp)).map₂_leftUnitor (a := ⟨a.of⟩) (b := ⟨b.of⟩) m)
    simp +instances only [globular_comp_hom, mapPrelax_mapGlobular_hom, leftUnitor_hom,
      globular_whiskerRight_globularEquiv_symm_hom,
      FramedHom.globularEquiv_symm_apply_hom]
    exact h.symm
  mapUnit_right {a b} m := by
    apply cell_ext
    have h := congrArg Span.Hom.hom
      ((SpanBicat.mapOplax (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤)
        F (by simp) (by simp)).map₂_rightUnitor (a := ⟨a.of⟩) (b := ⟨b.of⟩) m)
    simp +instances only [globular_comp_hom, mapPrelax_mapGlobular_hom, rightUnitor_hom,
      globular_whiskerLeft_globularEquiv_symm_hom,
      FramedHom.globularEquiv_symm_apply_hom]
    exact h.symm

@[simp]
theorem mapOplax_toPrelaxDoubleFunctor (F : C ⥤ D) :
    (mapOplax F).toPrelaxDoubleFunctor = mapPrelax F := (rfl)

@[simp]
theorem mapOplax_mapUnit_hom (F : C ⥤ D) (a : SpanDbl C) :
    FramedHom.hom ((mapOplax F).mapUnit a) = 𝟙 (F.obj a.of) :=
  SpanBicat.mapIdIso_hom_hom F (by simp) (by simp) ⟨a.of⟩

@[simp]
theorem mapOplax_mapComp_hom (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapOplax F).mapComp m n) =
      (SpanBicat.mapComp (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
        F (by simp) (by simp) m n).hom := (rfl)

/-- The unit comparisons of the induced span double functor are always invertible. -/
instance isNormal_mapOplax (F : C ⥤ D) : (mapOplax F).IsNormal where
  isIsoCell_mapUnit a := (isIsoCell_iff_isIso_hom _).mpr <| by
    rw [mapOplax_mapUnit_hom]
    exact IsIso.id (F.obj a.of)

@[simp]
theorem invCell_mapOplax_mapUnit_hom (F : C ⥤ D) (a : SpanDbl C) :
    FramedHom.hom (invCell ((mapOplax F).mapUnit a)) = 𝟙 (F.obj a.of) := by
  have h := congrArg FramedHom.hom (vcomp_invCell ((mapOplax F).mapUnit a))
  simp only [vcomp_hom, mapOplax_mapUnit_hom, cellId_hom] at h
  exact (Category.id_comp _).symm.trans h

private theorem isIsoCell_mapOplax_mapComp_iff_spanBicat (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    IsIsoCell ((mapOplax F).mapComp m n) ↔
      IsIso (SpanBicat.mapComp (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
        (Wₗ' := ⊤) (Wᵣ' := ⊤) F (by simp) (by simp) m n) := by
  rw [isIsoCell_iff_isIso_hom, mapOplax_mapComp_hom, ← Span.isIso_iff_isIso_hom]

/-- The composition comparison at two spans is invertible exactly when their defining
pullback is preserved. -/
theorem isIsoCell_mapOplax_mapComp_iff_preservesLimit (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    IsIsoCell ((mapOplax F).mapComp m n) ↔ PreservesLimit (cospan m.r n.l) F :=
  (isIsoCell_mapOplax_mapComp_iff_spanBicat F m n).trans
    (SpanBicat.isIso_mapComp_iff_preservesLimit (Wₗ' := ⊤) (Wᵣ' := ⊤)
      (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) F (by simp) (by simp) m n)

/-- The induced oplax span double functor has invertible composition comparisons exactly
when the original functor preserves pullbacks. -/
theorem forall_isIsoCell_mapOplax_mapComp_iff_preservesLimitsOfShape (F : C ⥤ D) :
    (∀ {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c),
      IsIsoCell ((mapOplax F).mapComp m n)) ↔ PreservesLimitsOfShape WalkingCospan F := by
  rw [← SpanBicat.forall_isIso_mapComp_iff_preservesLimitsOfShape F]
  exact ⟨fun h a b c m n ↦
      (isIsoCell_mapOplax_mapComp_iff_spanBicat F (a := ⟨a.of⟩) (b := ⟨b.of⟩) (c := ⟨c.of⟩)
        m n).mp (h (a := ⟨a.of⟩) (b := ⟨b.of⟩) (c := ⟨c.of⟩) m n),
    fun h a b c m n ↦
      (isIsoCell_mapOplax_mapComp_iff_spanBicat F m n).mpr
        (h (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n)⟩

instance isIsoCell_mapOplax_mapComp (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) [PreservesLimit (cospan m.r n.l) F] :
    IsIsoCell ((mapOplax F).mapComp m n) :=
  (isIsoCell_mapOplax_mapComp_iff_preservesLimit F m n).mpr inferInstance

@[reassoc (attr := simp)]
theorem invCell_mapOplax_mapComp_hom_πₗ (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) [PreservesLimit (cospan m.r n.l) F] :
    FramedHom.hom (invCell ((mapOplax F).mapComp m n)) ≫
        F.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) := by
  have h := congrArg (fun α ↦ FramedHom.hom α ≫
    SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
      (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n))
    (invCell_vcomp ((mapOplax F).mapComp m n))
  rw [vcomp_hom, Category.assoc, mapOplax_mapComp_hom, SpanBicat.mapComp_hom_πₗ,
    cellId_hom, Category.id_comp] at h
  exact h

@[reassoc (attr := simp)]
theorem invCell_mapOplax_mapComp_hom_πᵣ (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) [PreservesLimit (cospan m.r n.l) F] :
    FramedHom.hom (invCell ((mapOplax F).mapComp m n)) ≫
        F.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) := by
  have h := congrArg (fun α ↦ FramedHom.hom α ≫
    SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
      (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n))
    (invCell_vcomp ((mapOplax F).mapComp m n))
  rw [vcomp_hom, Category.assoc, mapOplax_mapComp_hom, SpanBicat.mapComp_hom_πᵣ,
    cellId_hom, Category.id_comp] at h
  exact h

/-- A pullback-preserving functor induces a pseudo double functor between span double
categories. -/
-- Exposed so its endpoint and loose-arrow maps compute in the comparison-cell apex lemmas.
@[expose]
noncomputable def mapPseudo (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    PseudoDoubleFunctor (SpanDbl C) (SpanDbl D) :=
  PseudoDoubleFunctor.ofOplax (mapOplax F)

@[simp]
theorem mapPseudo_toOplax (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    (mapPseudo F).toOplax = mapOplax F :=
  PseudoDoubleFunctor.toOplax_ofOplax _

@[simp]
theorem mapPseudo_toPrelaxDoubleFunctor (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] :
    (mapPseudo F).toPrelaxDoubleFunctor = mapPrelax F := (rfl)

@[simp]
theorem mapPseudo_mapUnit_hom_hom (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (a : SpanDbl C) :
    FramedHom.hom ((mapPseudo F).mapUnit a).hom = 𝟙 (F.obj a.of) := by
  dsimp only [mapPseudo]
  rw [PseudoDoubleFunctor.ofOplax_mapUnit, CellIso.symm_hom,
    OplaxDoubleFunctor.mapUnitIso_inv, cell_cast_hom, invCell_mapOplax_mapUnit_hom]

@[simp]
theorem mapPseudo_mapUnit_inv_hom (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (a : SpanDbl C) :
    FramedHom.hom ((mapPseudo F).mapUnit a).inv = 𝟙 (F.obj a.of) := by
  dsimp only [mapPseudo]
  rw [PseudoDoubleFunctor.ofOplax_mapUnit, CellIso.symm_inv,
    OplaxDoubleFunctor.mapUnitIso_hom, mapOplax_mapUnit_hom]

@[simp]
theorem mapPseudo_mapComp_inv_hom (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapPseudo F).mapComp m n).inv =
      (SpanBicat.mapComp (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
        F (by simp) (by simp) m n).hom := by
  dsimp only [mapPseudo]
  rw [PseudoDoubleFunctor.ofOplax_mapComp, CellIso.symm_inv,
    IsIsoCell.toGlobularIso_hom, mapOplax_mapComp_hom]

@[simp]
theorem mapPseudo_mapComp_hom_hom_πₗ (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) := by
  dsimp only [mapPseudo]
  rw [PseudoDoubleFunctor.ofOplax_mapComp, CellIso.symm_hom, IsIsoCell.toGlobularIso_inv,
    cell_cast_hom]
  exact invCell_mapOplax_mapComp_hom_πₗ F m n

-- reassoc leaves the left side left-associated across the opaque mapPseudo endpoint types.
@[simp]
theorem mapPseudo_mapComp_hom_hom_πₗ_assoc (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) {Z : D} (h : F.obj m.apex ⟶ Z) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) ≫ h =
      SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) ≫ h := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ h) (mapPseudo_mapComp_hom_hom_πₗ F m n))

@[simp]
theorem mapPseudo_mapComp_hom_hom_πᵣ (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) := by
  dsimp only [mapPseudo]
  rw [PseudoDoubleFunctor.ofOplax_mapComp, CellIso.symm_hom, IsIsoCell.toGlobularIso_inv,
    cell_cast_hom]
  exact invCell_mapOplax_mapComp_hom_πᵣ F m n

-- reassoc leaves the left side left-associated across the opaque mapPseudo endpoint types.
@[simp]
theorem mapPseudo_mapComp_hom_hom_πᵣ_assoc (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) {Z : D} (h : F.obj n.apex ⟶ Z) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) ≫ h =
      SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        (Span.map F (by simp) (by simp) m) (Span.map F (by simp) (by simp) n) ≫ h := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ h) (mapPseudo_mapComp_hom_hom_πᵣ F m n))

/-- A natural transformation induces a tight transformation of the corresponding oplax
span double functors, with apex component at each span. -/
noncomputable def mapNatTrans {F G : C ⥤ D} (α : F ⟶ G) : mapOplax F ⟶ mapOplax G where
  toNatTrans := Functor.whiskerRight
    (Functor.whiskerLeft (inducedFunctor (SpanDbl.of (C := C))) α) (ofCat D)
  appLoose m := FramedHom.ofNatTrans α (by simp) (by simp) (by simp) (by simp) m
  naturality_cell β :=
    FramedHom.ofNatTrans_naturality α (by simp) (by simp) (by simp) (by simp) β
  mapUnit_compat a := by
    exact FramedHom.ofNatTrans_mapIdIso α (by simp) (by simp) (by simp) (by simp) ⟨a.of⟩
  mapComp_compat {a b c} m n := by
    exact FramedHom.ofNatTrans_mapComp (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
      α (by simp) (by simp) (by simp) (by simp) m n

theorem mapNatTrans_toNatTrans {F G : C ⥤ D} (α : F ⟶ G) :
    (mapNatTrans α).toNatTrans = Functor.whiskerRight
      (Functor.whiskerLeft (inducedFunctor (SpanDbl.of (C := C))) α) (ofCat D) := (rfl)

@[simp]
theorem mapNatTrans_app_hom {F G : C ⥤ D} (α : F ⟶ G) (a : SpanDbl C) :
    ((mapNatTrans α).app a).hom = α.app a.of := (rfl)

theorem mapNatTrans_appLoose_hom {F G : C ⥤ D} (α : F ⟶ G) {a b : SpanDbl C}
    (m : Loose a b) : FramedHom.hom ((mapNatTrans α).appLoose m) = α.app m.apex := (rfl)

@[simp]
theorem mapNatTrans_id (F : C ⥤ D) : mapNatTrans (𝟙 F) = 𝟙 (mapOplax F) := by
  refine OplaxTightTrans.ext (fun a ↦ ?_) (fun {a b} m ↦ ?_)
  · apply InducedCategory.hom_ext
    have h₁ := congrArg (fun τ : (mapPrelax F) ⟶ (mapPrelax F) ↦ (τ.app a).hom)
      (OplaxTightTrans.id_toPrelaxTightTrans (mapOplax F))
    have h₂ := congrArg (fun τ : (mapPrelax F).toFunctor ⟶ (mapPrelax F).toFunctor ↦
      (τ.app a).hom) (PrelaxTightTrans.id_toNatTrans (mapOplax F).toPrelaxDoubleFunctor)
    rw [mapNatTrans_app_hom, NatTrans.id_app, h₁, h₂, NatTrans.id_app, InducedCategory.id_hom]
    -- Reduce the endpoint fields: rewriting the endpoint changes the morphism type.
    dsimp only [mapOplax, mapPrelax]
  · apply cell_ext
    have h₁ := congrArg (fun τ : (mapPrelax F) ⟶ (mapPrelax F) ↦ FramedHom.hom (τ.appLoose m))
      (OplaxTightTrans.id_toPrelaxTightTrans (mapOplax F))
    have h₂ := congrArg FramedHom.hom
      (PrelaxTightTrans.id_appLoose (mapOplax F).toPrelaxDoubleFunctor m)
    rw [cell_cast_hom, mapNatTrans_appLoose_hom, NatTrans.id_app, h₁, h₂, cellId_hom]
    -- Reduce the loose-arrow fields and Span.map to identify the apex in the identity type.
    dsimp only [mapOplax, mapPrelax, Span.map]

@[simp]
theorem mapNatTrans_comp {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) :
    mapNatTrans (α ≫ β) = mapNatTrans α ≫ mapNatTrans β := by
  refine OplaxTightTrans.ext (fun a ↦ ?_) (fun {a b} m ↦ ?_)
  · apply InducedCategory.hom_ext
    have h₁ := congrArg (fun τ : (mapPrelax F) ⟶ (mapPrelax H) ↦ (τ.app a).hom)
      (OplaxTightTrans.comp_toPrelaxTightTrans (mapNatTrans α) (mapNatTrans β))
    have h₂ := congrArg (fun τ : (mapPrelax F).toFunctor ⟶ (mapPrelax H).toFunctor ↦
      (τ.app a).hom) (PrelaxTightTrans.comp_toNatTrans
        (mapNatTrans α).toPrelaxTightTrans (mapNatTrans β).toPrelaxTightTrans)
    rw [mapNatTrans_app_hom, NatTrans.comp_app, h₁, h₂, NatTrans.comp_app,
      InducedCategory.comp_hom, mapNatTrans_app_hom, mapNatTrans_app_hom]
  · apply cell_ext
    have h₁ := congrArg (fun τ : (mapPrelax F) ⟶ (mapPrelax H) ↦ FramedHom.hom (τ.appLoose m))
      (OplaxTightTrans.comp_toPrelaxTightTrans (mapNatTrans α) (mapNatTrans β))
    have h₂ := congrArg FramedHom.hom (PrelaxTightTrans.comp_appLoose
      (mapNatTrans α).toPrelaxTightTrans (mapNatTrans β).toPrelaxTightTrans m)
    rw [cell_cast_hom, mapNatTrans_appLoose_hom, NatTrans.comp_app, h₁, h₂, vcomp_hom,
      mapNatTrans_appLoose_hom, mapNatTrans_appLoose_hom]

/-- The action of spans on the category of functors and natural transformations. -/
-- Exposed so its object map computes in the type of mapFunctor_map.
@[expose]
noncomputable def mapFunctor : (C ⥤ D) ⥤ OplaxDoubleFunctor (SpanDbl C) (SpanDbl D) where
  obj := mapOplax
  map := mapNatTrans
  map_id := mapNatTrans_id
  map_comp := mapNatTrans_comp

@[simp]
theorem mapFunctor_obj (F : C ⥤ D) : mapFunctor.obj F = mapOplax F := (rfl)

@[simp]
theorem mapFunctor_map {F G : C ⥤ D} (α : F ⟶ G) :
    mapFunctor.map α = mapNatTrans α := (rfl)

end TauCeti.SpanDbl
