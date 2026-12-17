/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences of equipments and transfer of the equipment property

A pseudo double category `D` whose tight isomorphisms admit companions (equivalently, conjoints)
has an isofibration `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D`
(`TauCeti.isIsofibration_srcTgt_iff_forall_nonempty_companion_isIso`).

Consequently:
1. If `D` is equivalent in `DblCat` to an equipment `E` (more generally, if `F : D ⥤ E` and a
   normal lax double functor `G : LaxDoubleFunctor E D` admit a natural isomorphism
   `𝟭 D ≅ F ⋙ G.toFunctor`) and every tight isomorphism of `D` has a companion, then `D` is an
   equipment (`TauCeti.IsEquipment.of_iso_comp`, `TauCeti.DblCat.isEquipment_of_equivalence`).
2. A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
   (and equivalently in `EquipCat`) if and only if its tight functor `F.toFunctor` is an
   equivalence and every induced functor on globular hom-categories
   `F.toPrelaxDoubleFunctor.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an
   equivalence (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`,
   `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §7, Propositions 7.5, 7.7, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Isofibration characterization of `srcTgt` -/

section Isofibration

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- If every tight isomorphism in `D` has a companion, then every tight isomorphism has a
conjoint. -/
theorem nonempty_conjoint_of_isIso_of_forall_companion
    (h : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f))
    {a b : D} (f : a ⟶ b) [IsIso f] : Nonempty (Conjoint f) := by
  obtain ⟨C⟩ := h (asIso f).inv
  exact ⟨C.toConjointInv (asIso f).symm⟩

/-- If every tight isomorphism in `D` has a conjoint, then every tight isomorphism has a
companion. -/
theorem nonempty_companion_of_isIso_of_forall_conjoint
    (h : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f))
    {a b : D} (f : a ⟶ b) [IsIso f] : Nonempty (Companion f) := by
  obtain ⟨C⟩ := h (asIso f).inv
  exact ⟨C.toCompanionInv (asIso f).symm⟩

/-- Every tight isomorphism in `D` has a companion iff every tight isomorphism has a conjoint. -/
theorem forall_nonempty_companion_isIso_iff_forall_nonempty_conjoint_isIso :
    (∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) ↔
      (∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f)) :=
  ⟨fun h _ _ f _ => nonempty_conjoint_of_isIso_of_forall_companion h f,
    fun h _ _ f _ => nonempty_companion_of_isIso_of_forall_conjoint h f⟩

/-- `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight
isomorphism in `D` has a companion. -/
theorem isIsofibration_srcTgt_iff_forall_nonempty_companion_isIso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f) := by
  constructor
  · intro _ a b f _
    obtain ⟨⟨sx, tx, m⟩, φ, hφ⟩ :=
      (Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso
        (PseudoDoubleCategory.srcTgt D)).mp inferInstance
        ⟨b, b, looseId b⟩ (a, b) ((asIso f).prod (Iso.refl b))
    have hφ' : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom f (𝟙 b)) φ := by
      dsimp only [PseudoDoubleCategory.srcTgt_obj, Iso.prod_hom, asIso_hom, Iso.refl_hom] at hφ
      exact hφ
    have hφ_lift : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom f (𝟙 b)) φ := hφ'.toIsHomLift
    have hsx : sx = a := congrArg Prod.fst (CategoryTheory.IsHomLift.domain_eq
      (PseudoDoubleCategory.srcTgt D) (CategoryTheory.Prod.mkHom f (𝟙 b)) φ)
    have htx : tx = b := congrArg Prod.snd (CategoryTheory.IsHomLift.domain_eq
      (PseudoDoubleCategory.srcTgt D) (CategoryTheory.Prod.mkHom f (𝟙 b)) φ)
    cases hsx
    cases htx
    have hcart : IsCartesianCell (LooseArrow.cellOfIsHomLift (f := f) (g := 𝟙 b) φ) :=
      (isStronglyCartesian_srcTgt_iff (f := f) (g := 𝟙 b) φ).mp hφ'
    exact ⟨Companion.ofRestriction (Restriction.ofIsCartesianCell
      (LooseArrow.cellOfIsHomLift (f := f) (g := 𝟙 b) φ))⟩
  · intro h
    refine (Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso
      (PseudoDoubleCategory.srcTgt D)).mpr fun Y R e => ?_
    have : IsIso e.hom.1 := (CategoryTheory.Prod.fst D D).map_isIso e.hom
    have : IsIso e.hom.2 := (CategoryTheory.Prod.snd D D).map_isIso e.hom
    obtain ⟨F⟩ := h e.hom.1
    obtain ⟨G⟩ := nonempty_conjoint_of_isIso_of_forall_companion h e.hom.2
    let res := Restriction.ofCompanionConjoint F Y.loose G
    have : IsCartesianCell res.cell := res.isCartesianCell
    exact ⟨⟨R.1, R.2, res.loose⟩, ⟨e.hom.1, e.hom.2, res.cell⟩,
      IsCartesianCell.isStronglyCartesian res.cell⟩

/-- `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight
isomorphism in `D` has a conjoint. -/
theorem isIsofibration_srcTgt_iff_forall_nonempty_conjoint_isIso :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f) :=
  isIsofibration_srcTgt_iff_forall_nonempty_companion_isIso.trans
    forall_nonempty_companion_isIso_iff_forall_nonempty_conjoint_isIso

end Isofibration

/-! ### Transfer of companions, conjoints, and equipments -/

section Transfer

/-- If `D` admits a functor `F : D ⥤ E` and a normal lax double functor `G : LaxDoubleFunctor E D`
with a natural isomorphism `η : 𝟭 D ≅ F ⋙ G.toFunctor`, `E` has companions, and every tight
isomorphism in `D` has a companion, then `D` has companions. -/
theorem HasCompanions.of_iso_comp
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal]
    (η : 𝟭 D ≅ F ⋙ G.toFunctor) [HasCompanions E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.hom.app a)
    obtain ⟨C₂⟩ := hiso (η.inv.app b)
    have hf : (η.hom.app a ≫ G.map (F.map f)) ≫ η.inv.app b = f := by
      rw [← Functor.comp_map, ← η.hom.naturality f]
      simp
    exact ⟨((C₁.comp (G.mapCompanion (Companion.choose (F.map f)))).comp C₂).cast hf⟩

/-- If `D` admits a functor `F : D ⥤ E` and a normal lax double functor `G : LaxDoubleFunctor E D`
with a natural isomorphism `η : 𝟭 D ≅ F ⋙ G.toFunctor`, `E` has conjoints, and every tight
isomorphism in `D` has a conjoint, then `D` has conjoints. -/
theorem HasConjoints.of_iso_comp
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal]
    (η : 𝟭 D ≅ F ⋙ G.toFunctor) [HasConjoints E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.hom.app a)
    obtain ⟨C₂⟩ := hiso (η.inv.app b)
    have hf : (η.hom.app a ≫ G.map (F.map f)) ≫ η.inv.app b = f := by
      rw [← Functor.comp_map, ← η.hom.naturality f]
      simp
    exact ⟨((C₁.comp (G.mapConjoint (Conjoint.choose (F.map f)))).comp C₂).cast hf⟩

/-- If `D` admits a functor `F : D ⥤ E` and a normal lax double functor `G : LaxDoubleFunctor E D`
with a natural isomorphism `η : 𝟭 D ≅ F ⋙ G.toFunctor`, `E` is an equipment, and every tight
isomorphism in `D` has a companion, then `D` is an equipment. -/
theorem IsEquipment.of_iso_comp
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal]
    (η : 𝟭 D ≅ F ⋙ G.toFunctor) [IsEquipment E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) :
    IsEquipment D :=
  have : HasCompanions D := HasCompanions.of_iso_comp F G η hiso
  have : HasConjoints D := HasConjoints.of_iso_comp F G η
    (fun f _ => nonempty_conjoint_of_isIso_of_forall_companion hiso f)
  IsEquipment.of_hasCompanions_hasConjoints

end Transfer

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- If `D` and `E` are equivalent in `DblCat`, `E` has companions, and every tight isomorphism of
`D` has a companion, then `D` has companions. -/
theorem hasCompanions_of_equivalence (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) : HasCompanions D :=
  HasCompanions.of_iso_comp e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- If `D` and `E` are equivalent in `DblCat`, `E` has conjoints, and every tight isomorphism of
`D` has a conjoint, then `D` has conjoints. -/
theorem hasConjoints_of_equivalence (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Conjoint f)) : HasConjoints D :=
  HasConjoints.of_iso_comp e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and every tight isomorphism of
`D` has a companion, then `D` is an equipment. -/
theorem isEquipment_of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) : IsEquipment D :=
  IsEquipment.of_iso_comp e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- If `D` and `E` are equivalent in `DblCat`, `E` is an equipment, and `srcTgt D` is an
isofibration, then `D` is an equipment. -/
theorem isEquipment_of_equivalence_of_isIsofibration (e : Bicategory.Equivalence D E)
    [IsEquipment E] [(PseudoDoubleCategory.srcTgt D).IsIsofibration] : IsEquipment D :=
  isEquipment_of_equivalence e
    (isIsofibration_srcTgt_iff_forall_nonempty_companion_isIso.mp inferInstance)

/-- Across an equivalence in `DblCat` between pseudo double categories whose tight isomorphisms
have companions, `D` is an equipment iff `E` is an equipment. -/
theorem isEquipment_iff_of_equivalence (e : Bicategory.Equivalence D E)
    (hD : ∀ {a b : D} (f : a ⟶ b) [IsIso f], Nonempty (Companion f))
    (hE : ∀ {a b : E} (f : a ⟶ b) [IsIso f], Nonempty (Companion f)) :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => isEquipment_of_equivalence e.symm hE, fun _ => isEquipment_of_equivalence e hD⟩

end DblCat

/-! ### Fibers and hom-categories under pseudo double functors -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- `Functor.Fiber.mapSquare` for `F.mapLooseArrow` over `(a, b)` agrees with `F.mapHomFunctor a b`
under the canonical inclusion `LooseArrow.looseHomToFiber`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙ Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun {m n} α => ?_
  refine LooseArrow.fiber_hom_hext rfl rfl (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b)) ?_
  have h1 : ((LooseArrow.looseHomToFiber a b ⋙
      Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).map α).val.cell =
      F.mapCell α := rfl
  have h2 : ((F.mapHomFunctor a b ⋙
      LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).map α).val.cell =
      F.mapGlobular α := rfl
  rw [h1, h2, F.mapGlobular_def]
  exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm

/-- The induced fiber functor `Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)` is an
equivalence iff `F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      (F.looseHomToFiber_comp_mapSquare a b) ▸ inferInstance
    exact CategoryTheory.Functor.isEquivalence_of_comp_right (F.mapHomFunctor a b)
      (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence :=
      (F.looseHomToFiber_comp_mapSquare a b).symm ▸ inferInstance
    exact CategoryTheory.Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end PrelaxDoubleFunctor

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A pseudo double functor between equipments sends `srcTgt D`-cartesian morphisms to
`srcTgt E`-cartesian morphisms. -/
theorem isCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    CategoryTheory.Functor.IsFibered.isStronglyCartesian_of_isCartesian
      (PseudoDoubleCategory.srcTgt D) u φ
  have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    F.isStronglyCartesian_mapLooseArrow_map u φ
  infer_instance

/-- A pseudo double functor between equipments whose tight functor and globular hom-category
functors are equivalences induces an equivalence `F.mapLooseArrow` on loose-arrow categories. -/
theorem isEquivalence_mapLooseArrow_of_isEquipment [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  have : (F.toFunctor.prod F.toFunctor).IsEquivalence :=
    (F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence).isEquivalence_functor
  CategoryTheory.Functor.isEquivalence_of_mapSquare
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    (fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor a b).mpr
        (hfib a b))

end PseudoDoubleFunctor

/-! ### Bridge between `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence` -/

namespace DblCat.CompatibleEquivalences

open CategoryTheory _root_.CategoryTheory.Bicategory

variable {D E : DblCat.{u, v, w, x}}

private theorem isHomLift_srcTgt_of_heq {X Y : LooseArrow.{u, v, w, x} D} {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} (φ : X ⟶ Y)
    (ha : X.src = a) (hb : X.tgt = b) (hc : Y.src = c) (hd : Y.tgt = d)
    (hl : φ.left ≍ f) (hr : φ.right ≍ g) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ := by
  subst ha hb hc hd
  exact (LooseArrow.isHomLift_srcTgt_iff f g φ).mpr ⟨eq_of_heq hl, eq_of_heq hr⟩

private theorem toFiberCompatibleEquivalence_inverse_comp {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine CategoryTheory.Functor.hext
    (fun x => Prod.ext (Functor.congr_obj C.inverse_src x) (Functor.congr_obj C.inverse_tgt x))
    fun {x y} f => ?_
  have heq₁ : (C.looseArrow.inverse.map f).left ≍ C.tight.inverse.map f.left := by
    have h := Functor.congr_hom C.inverse_src f
    dsimp only [PseudoDoubleCategory.src] at h
    exact (conj_eqToHom_iff_heq' (C.looseArrow.inverse.map f).left (C.tight.inverse.map f.left)
      (Functor.congr_obj C.inverse_src x) (Functor.congr_obj C.inverse_src y).symm).mp
      (by simpa using h)
  have heq₂ : (C.looseArrow.inverse.map f).right ≍ C.tight.inverse.map f.right := by
    have h := Functor.congr_hom C.inverse_tgt f
    dsimp only [PseudoDoubleCategory.tgt] at h
    exact (conj_eqToHom_iff_heq' (C.looseArrow.inverse.map f).right (C.tight.inverse.map f.right)
      (Functor.congr_obj C.inverse_tgt x) (Functor.congr_obj C.inverse_tgt y).symm).mp
      (by simpa using h)
  have prod_heq : ∀ {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : D}
      {p : (a₁ ⟶ b₁) × (a₂ ⟶ b₂)} {q : (c₁ ⟶ d₁) × (c₂ ⟶ d₂)},
      a₁ = c₁ → b₁ = d₁ → a₂ = c₂ → b₂ = d₂ → p.1 ≍ q.1 → p.2 ≍ q.2 → p ≍ q := by
    intro _ _ _ _ _ _ _ _ p q ha hb hc hd h₁ h₂
    subst ha hb hc hd
    exact heq_of_eq (Prod.ext (eq_of_heq h₁) (eq_of_heq h₂))
  exact prod_heq (Functor.congr_obj C.inverse_src x) (Functor.congr_obj C.inverse_src y)
    (Functor.congr_obj C.inverse_tgt x) (Functor.congr_obj C.inverse_tgt y) heq₁ heq₂

private theorem toFiberCompatibleEquivalence_unit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  refine isHomLift_srcTgt_of_heq (C.looseArrow.unit.app X) rfl rfl ?_ ?_
    (C.unitIso_hom_left X) (C.unitIso_hom_right X)
  · calc (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).src
        = (C.looseArrow.inverse ⋙ PseudoDoubleCategory.src D).obj
            (C.looseArrow.functor.obj X) := rfl
      _ = (PseudoDoubleCategory.src E ⋙ C.tight.inverse).obj
            (C.looseArrow.functor.obj X) := Functor.congr_obj C.inverse_src _
      _ = C.tight.inverse.obj (C.tight.functor.obj X.src) := by
            rw [Functor.comp_obj, C.looseArrow_functor, PseudoDoubleCategory.src_obj,
              F.toPrelaxDoubleFunctor.mapLooseArrow_obj, C.tight_functor]
  · calc (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).tgt
        = (C.looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D).obj
            (C.looseArrow.functor.obj X) := rfl
      _ = (PseudoDoubleCategory.tgt E ⋙ C.tight.inverse).obj
            (C.looseArrow.functor.obj X) := Functor.congr_obj C.inverse_tgt _
      _ = C.tight.inverse.obj (C.tight.functor.obj X.tgt) := by
            rw [Functor.comp_obj, C.looseArrow_functor, PseudoDoubleCategory.tgt_obj,
              F.toPrelaxDoubleFunctor.mapLooseArrow_obj, C.tight_functor]

private theorem toFiberCompatibleEquivalence_counit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  refine isHomLift_srcTgt_of_heq (C.looseArrow.counit.app Y) ?_ ?_ rfl rfl
    (C.counitIso_hom_left Y) (C.counitIso_hom_right Y)
  · calc (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).src
        = (F.toPrelaxDoubleFunctor.mapLooseArrow.obj (C.looseArrow.inverse.obj Y)).src := by
            rw [C.looseArrow_functor]
      _ = F.obj ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.src D).obj Y) := rfl
      _ = F.obj (C.tight.inverse.obj Y.src) :=
            congrArg F.obj (Functor.congr_obj C.inverse_src Y)
      _ = C.tight.functor.obj (C.tight.inverse.obj Y.src) := by
            rw [C.tight_functor]
  · calc (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).tgt
        = (F.toPrelaxDoubleFunctor.mapLooseArrow.obj (C.looseArrow.inverse.obj Y)).tgt := by
            rw [C.looseArrow_functor]
      _ = F.obj ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D).obj Y) := rfl
      _ = F.obj (C.tight.inverse.obj Y.tgt) :=
            congrArg F.obj (Functor.congr_obj C.inverse_tgt Y)
      _ = C.tight.functor.obj (C.tight.inverse.obj Y.tgt) := by
            rw [C.tight_functor]

/-- View `DblCat.CompatibleEquivalences F` as a `Functor.CompatibleEquivalence` between
`srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def toFiberCompatibleEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := toFiberCompatibleEquivalence_inverse_comp C
  unit_isHomLift := toFiberCompatibleEquivalence_unit_isHomLift C
  counit_isHomLift := toFiberCompatibleEquivalence_counit_isHomLift C

@[simp]
theorem toFiberCompatibleEquivalence_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFiberCompatibleEquivalence.equiv = C.looseArrow :=
  (rfl)

private theorem ofFiberCompatibleEquivalence_unitIso_hom_proj
    (e₀ : CategoryTheory.Equivalence D E)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (π : D × D ⥤ D) (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D ⋙ π).map (e.equiv.unitIso.hom.app X) ≍
      π.map (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt)) := by
  have : (PseudoDoubleCategory.srcTgt D).IsHomLift
      (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt))
      (e.equiv.unit.app X) := e.unit_isHomLift X
  have : (PseudoDoubleCategory.srcTgt D ⋙ π).IsHomLift
      (π.map (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt)))
      (e.equiv.unit.app X) :=
    CategoryTheory.Functor.IsHomLift.map_comp (PseudoDoubleCategory.srcTgt D) π _ _
  have hcod := CategoryTheory.IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D ⋙ π)
    (π.map (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt)))
    (e.equiv.unit.app X)
  have hfac := CategoryTheory.IsHomLift.fac' (PseudoDoubleCategory.srcTgt D ⋙ π)
    (π.map (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt)))
    (e.equiv.unit.app X)
  refine (conj_eqToHom_iff_heq' ((PseudoDoubleCategory.srcTgt D ⋙ π).map (e.equiv.unit.app X))
    (π.map (CategoryTheory.Prod.mkHom (e₀.unit.app X.src) (e₀.unit.app X.tgt))) rfl
    hcod.symm).mp ?_
  simpa using hfac

/-- Reconstruct `DblCat.CompatibleEquivalences F` from a `Functor.CompatibleEquivalence` between
`srcTgt D` and `srcTgt E` over `e₀.prod e₀`. -/
def ofFiberCompatibleEquivalence {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E)
    (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := e.equiv
  tight_functor := ht
  looseArrow_functor := hl
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) e.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) e.inverse_comp
  unitIso_hom_left X :=
    ofFiberCompatibleEquivalence_unitIso_hom_proj e₀ e (CategoryTheory.Prod.fst D D) X
  unitIso_hom_right X :=
    ofFiberCompatibleEquivalence_unitIso_hom_proj e₀ e (CategoryTheory.Prod.snd D D) X

@[simp]
theorem ofFiberCompatibleEquivalence_tight {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E)
    (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ ht e hl).tight = e₀ :=
  (rfl)

@[simp]
theorem ofFiberCompatibleEquivalence_looseArrow {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E)
    (ht : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hl : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence e₀ ht e hl).looseArrow = e.equiv :=
  (rfl)

end DblCat.CompatibleEquivalences

end TauCeti

/-! ### Hom-category characterization of equivalences (Shulman, Corollary 7.9) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : TauCeti.DblCat.{u, v, w, x}}

/-- When `srcTgt D` is an isofibration, any equivalence `e : Bicategory.Equivalence D E` in `DblCat`
induces an equivalence on each globular hom-category `LooseHom a b`. -/
theorem isEquivalence_mapHomFunctor_of_isIsofibration (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hsq : (Functor.Fiber.mapSquare
      e.toCompatibleEquivalences.toFiberCompatibleEquivalence.functor_comp (a, b)).IsEquivalence :=
    e.toCompatibleEquivalences.toFiberCompatibleEquivalence.isEquivalence_mapSquare (a, b)
  have hsq' : (Functor.Fiber.mapSquare
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence := by
    have key : ∀ {F₁ F₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E},
        F₁ = F₂ → f₁ = f₂ →
        ∀ (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
        (w₂ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
        (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
        (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
      rintro F₁ F₂ f₁ f₂ rfl rfl _ _ h
      exact h
    exact key (by simp) (by rw [Equivalence.prod_functor]; simp)
      e.toCompatibleEquivalences.toFiberCompatibleEquivalence.functor_comp
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hsq
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp hsq'

/-- An equivalence `e : Bicategory.Equivalence D E` in `DblCat` out of an equipment induces an
equivalence on each globular hom-category `LooseHom a b` (Shulman [Sh, Proposition 7.5]). -/
theorem isEquivalence_mapHomFunctor [IsEquipment D] (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  e.isEquivalence_mapHomFunctor_of_isIsofibration a b

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory _root_.CategoryTheory.Bicategory

variable {D E : DblCat.{u, v, w, x}}

/-- Build `CompatibleEquivalences F` for a pseudo double functor `F : D ⟶ E` between equipments
whose tight functor and globular hom-category functors are equivalences. -/
noncomputable def compatibleEquivalencesOfIsEquipment [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let e₀ := F.toFunctor.asEquivalence
  let efib := Functor.CompatibleEquivalence.ofMapSquare (e₀ := e₀.prod e₀)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    (fun ⟨a, b⟩ =>
      (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor a b).mpr
        (hfib a b))
  CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ rfl efib
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

/-- Construct an equivalence `Bicategory.Equivalence D E` in `DblCat` extending a pseudo double
functor `F : D ⟶ E` between equipments when `F.toFunctor` and every `F.mapHomFunctor a b` are
equivalences (Shulman [Sh, Proposition 7.7]). -/
noncomputable def equivalenceOfIsEquipment [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  (compatibleEquivalencesOfIsEquipment F hfib).toEquivalence

@[simp]
theorem equivalenceOfIsEquipment_hom [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfIsEquipment F hfib).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
iff its tight functor and every globular hom-category functor are equivalences
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hF, hfib⟩
    exact ⟨equivalenceOfIsEquipment F hfib, equivalenceOfIsEquipment_hom F hfib⟩

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory _root_.CategoryTheory.Bicategory

/-- Equivalences in `EquipCat` correspond bijectively to equivalences between the underlying
pseudo double categories in `DblCat`. Exposed so `.hom` and `.inv` reduce in the types of
`unit` and `counit`. -/
@[expose]
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    Bicategory.Equivalence D E ≃ Bicategory.Equivalence D.toDblCat E.toDblCat where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).counit = e.counit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is part of an equivalence in `EquipCat` iff
its tight functor and every globular hom-category functor are equivalences
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans
    (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat) (E := E.toDblCat) F)

end TauCeti.EquipCat
