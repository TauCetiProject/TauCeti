/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Substitution
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Restriction and extension as a cleavage and cocleavage of fibers

For any equipment `D`, chosen restrictions and extensions equip the canonical projection
`PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` with a cleavage (`IsEquipment.cleavage`)
and a cocleavage (`IsEquipment.cocleavage`). Under the fiber equivalence
`LooseArrow.fiberEquivLooseHom`, the resulting pseudofunctor of fibers of any cleavage on
`srcTgt D` is strongly equivalent to restriction with lifted loose hom-categories
(`IsEquipment.restrictPseudofunctorLift D`)
(`IsEquipment.fiberPullbackIso`, `IsEquipment.fiberPseudofunctorStrongTrans`,
`IsEquipment.fiberPseudofunctorEquivalence`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory
  CategoryTheory.Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-! ### Comparison with the pseudofunctor of fibers of `srcTgt D` -/

section Fibers

variable (D) in
/-- The cleavage of `PseudoDoubleCategory.srcTgt D` induced by chosen restrictions
`IsEquipment.restrict`. -/
-- Exposed because the types of hom.left, hom.right and obj.loose depend on its chosen object.
@[expose]
noncomputable def cleavage : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage where
  obj {R S} fg X :=
    (LooseArrow.looseHomToFiber R.1 R.2).obj
      (restrict fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2)
  hom {R S} fg X :=
    (⟨fg.1, fg.2, restrictCell fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2⟩ :
        (⟨R.1, R.2, restrict fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2⟩ :
          LooseArrow D) ⟶ ⟨S.1, S.2, (LooseArrow.fiberToLooseHom S.1 S.2).obj X⟩) ≫
      Functor.Fiber.fiberInclusion.map
        (eqToHom (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber S.1 S.2) X))
  isCartesian {R S} fg X := by
    let φ : (⟨R.1, R.2, restrict fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2⟩ :
        LooseArrow D) ⟶ ⟨S.1, S.2, (LooseArrow.fiberToLooseHom S.1 S.2).obj X⟩ :=
      ⟨fg.1, fg.2, restrictCell fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2⟩
    have hs : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian fg φ :=
      (isCartesianCell_iff_isStronglyCartesian
        (restrictCell fg.1 ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) fg.2)).mp inferInstance
    have hcart : (PseudoDoubleCategory.srcTgt D).IsCartesian fg φ :=
      @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
        (PseudoDoubleCategory.srcTgt D) R S _ _ fg φ hs
    let e : (LooseArrow.looseHomToFiber S.1 S.2).obj
        ((LooseArrow.fiberToLooseHom S.1 S.2).obj X) ≅ X :=
      eqToIso (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber S.1 S.2) X)
    exact @Functor.IsCartesian.of_comp_iso _ _ _ _ (PseudoDoubleCategory.srcTgt D) R S _ _ fg
      φ hcart (Functor.Fiber.fiberInclusion.obj X) (Functor.Fiber.fiberInclusion.mapIso e)
      e.hom.property

variable (D) in
/-- The cocleavage of `PseudoDoubleCategory.srcTgt D` induced by chosen extensions
`IsEquipment.extend`. -/
-- Exposed because the codomain of hom depends on the chosen extension object.
@[expose]
noncomputable def cocleavage : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cocleavage where
  obj {R S} fg X :=
    (LooseArrow.looseHomToFiber S.1 S.2).obj
      (extend fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2)
  hom {R S} fg X :=
    Functor.Fiber.fiberInclusion.map
        (eqToHom
          (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber R.1 R.2) X).symm) ≫
      (⟨fg.1, fg.2, extendCell fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2⟩ :
        (⟨R.1, R.2, (LooseArrow.fiberToLooseHom R.1 R.2).obj X⟩ : LooseArrow D) ⟶
          ⟨S.1, S.2, extend fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2⟩)
  isCocartesian {R S} fg X := by
    let φ : (⟨R.1, R.2, (LooseArrow.fiberToLooseHom R.1 R.2).obj X⟩ : LooseArrow D) ⟶
        ⟨S.1, S.2, extend fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2⟩ :=
      ⟨fg.1, fg.2, extendCell fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2⟩
    have hs : (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian fg φ :=
      (isOpcartesianCell_iff_isStronglyCocartesian
        (extendCell fg.1 ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) fg.2)).mp inferInstance
    have hcocart : (PseudoDoubleCategory.srcTgt D).IsCocartesian fg φ :=
      @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _
        (PseudoDoubleCategory.srcTgt D) R S _ _ fg φ hs
    let e : X ≅ (LooseArrow.looseHomToFiber R.1 R.2).obj
        ((LooseArrow.fiberToLooseHom R.1 R.2).obj X) :=
      eqToIso (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber R.1 R.2) X).symm
    exact @Functor.IsCocartesian.of_iso_comp _ _ _ _ (PseudoDoubleCategory.srcTgt D) R S _ _ fg
      φ hcocart (Functor.Fiber.fiberInclusion.obj X) (Functor.Fiber.fiberInclusion.mapIso e)
      e.hom.property

/-- The object of a chosen cartesian lift is the canonical fiber object of the restriction. -/
@[simp]
theorem cleavage_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d)) :
    (cleavage D).obj (CategoryTheory.Prod.mkHom f g) X =
      (LooseArrow.looseHomToFiber a b).obj
        (restrict f ((LooseArrow.fiberToLooseHom c d).obj X) g) := rfl

/-- The object of a chosen cocartesian lift is the canonical fiber object of the extension. -/
@[simp]
theorem cocleavage_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b)) :
    (cocleavage D).obj (CategoryTheory.Prod.mkHom f g) X =
      (LooseArrow.looseHomToFiber c d).obj
        (extend f ((LooseArrow.fiberToLooseHom a b).obj X) g) := rfl

/-- The chosen cocartesian lift is the extension cell preceded by endpoint transport. -/
theorem cocleavage_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b)) :
    (cocleavage D).hom (CategoryTheory.Prod.mkHom f g) X =
      Functor.Fiber.fiberInclusion.map
          (eqToHom
            (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber a b) X).symm) ≫
        (⟨f, g, extendCell f ((LooseArrow.fiberToLooseHom a b).obj X) g⟩ :
          (⟨a, b, (LooseArrow.fiberToLooseHom a b).obj X⟩ : LooseArrow D) ⟶
            ⟨c, d, extend f ((LooseArrow.fiberToLooseHom a b).obj X) g⟩) := rfl

/-- The chosen cartesian lift over `(f, g)` has tight frames `f` and `g`. -/
@[simp]
theorem cleavage_hom_mk_left_right {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom c d) :
    ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
        ((LooseArrow.looseHomToFiber c d).obj m)).left = f ∧
      ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
          ((LooseArrow.looseHomToFiber c d).obj m)).right = g := by
  have hlift : (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g)
      ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
        ((LooseArrow.looseHomToFiber c d).obj m)) :=
    ((cleavage D).isCartesian (CategoryTheory.Prod.mkHom f g)
      ((LooseArrow.looseHomToFiber c d).obj m)).toIsHomLift
  exact (LooseArrow.isHomLift_srcTgt_iff f g
    ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
      ((LooseArrow.looseHomToFiber c d).obj m))).mp hlift

/-- The loose arrow of the chosen cartesian lift is the chosen restriction. -/
theorem cleavage_obj_loose {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (c, d)) :
    (Functor.Fiber.fiberInclusion.obj ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X)).loose =
      restrict f ((LooseArrow.fiberToLooseHom c d).obj X) g :=
  rfl

/-- The chosen cartesian lift of a canonical fiber object has the expected loose arrow. -/
theorem cleavage_obj_mk_loose {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : LooseHom c d) :
    (Functor.Fiber.fiberInclusion.obj ((cleavage D).obj (CategoryTheory.Prod.mkHom f g)
        ((LooseArrow.looseHomToFiber c d).obj m))).loose =
      restrict f m g :=
  (cleavage_obj_loose f g _).trans
    (congrArg (fun x ↦ restrict f x g) (by simp))

/-- The cell of the chosen cartesian lift of a canonical fiber object is the restriction cell,
up to heterogeneous equality. -/
theorem cleavage_hom_mk_cell_heq {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (n : LooseHom c d) :
    ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
        ((LooseArrow.looseHomToFiber c d).obj n)).cell ≍
      restrictCell f n g := by
  dsimp only [cleavage]
  rw [eqToHom_map]
  have h1 : ((⟨f, g, restrictCell f ((LooseArrow.fiberToLooseHom c d).obj
      ((LooseArrow.looseHomToFiber c d).obj n)) g⟩ :
        (⟨a, b, restrict f ((LooseArrow.fiberToLooseHom c d).obj
          ((LooseArrow.looseHomToFiber c d).obj n)) g⟩ : LooseArrow D) ⟶
          ⟨c, d, (LooseArrow.fiberToLooseHom c d).obj
            ((LooseArrow.looseHomToFiber c d).obj n)⟩) ≫
      eqToHom (congrArg Functor.Fiber.fiberInclusion.obj
        (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber c d)
          ((LooseArrow.looseHomToFiber c d).obj n)))).cell ≍
      restrictCell f ((LooseArrow.fiberToLooseHom c d).obj
        ((LooseArrow.looseHomToFiber c d).obj n)) g :=
    LooseArrow.comp_eqToHom_cell _
      (congrArg Functor.Fiber.fiberInclusion.obj
        (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber c d)
          ((LooseArrow.looseHomToFiber c d).obj n)))
  have h2 : (LooseArrow.fiberToLooseHom c d).obj
      ((LooseArrow.looseHomToFiber c d).obj n) = n := by simp
  exact h1.trans (by rw [h2])

/-- Pullback by the chosen cleavage, viewed as a loose arrow, is restriction.
This also computes iterated pullbacks by repeated rewriting. -/
theorem cleavage_pullback_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d)) :
    (LooseArrow.fiberToLooseHom a b).obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj X) =
      restrict f ((LooseArrow.fiberToLooseHom c d).obj X) g :=
  by simp [Functor.Cleavage.pullback_obj, cleavage]

/-- Pullback of a canonical fiber object, viewed as a loose arrow, is restriction. -/
theorem cleavage_pullback_obj_mk {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : LooseHom c d) :
    (LooseArrow.fiberToLooseHom a b).obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj
          ((LooseArrow.looseHomToFiber c d).obj n)) =
      (restrictFunctor f g).obj n := by
  -- Reduce the canonical fiber constructor to match the raw-constructor computation lemma.
  erw [cleavage_pullback_obj, LooseArrow.looseHomToFiber_obj, LooseArrow.fiberToLooseHom_obj_mk,
    restrictFunctor_obj]

private theorem cleavage_pullback_map_vcomp_restrictCell {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {mx my : LooseHom c d} (φ : (LooseArrow.looseHomToFiber c d).obj mx ⟶
      (LooseArrow.looseHomToFiber c d).obj my)
    {α : Globular mx my} (hα : φ.val.cell ≍ α)
    {β : Globular (restrict f mx g) (restrict f my g)}
    (hβ : (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).map φ).val.cell ≍ β) :
    vcomp β (restrictCell f my g) (Category.id_comp f) (Category.id_comp g) =
      vcomp (restrictCell f mx g) α (Category.comp_id f) (Category.comp_id g) := by
  let ψ := ((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).map φ
  have hl := PseudoDoubleCategory.vcomp_heq_of_heq
    (hm := cleavage_obj_mk_loose f g mx) (hn := cleavage_obj_mk_loose f g my) (hp := rfl)
    (LooseArrow.fiber_hom_left_right ψ).1 (LooseArrow.fiber_hom_left_right ψ).2
    (cleavage_hom_mk_left_right f g my).1 (cleavage_hom_mk_left_right f g my).2
    hβ (cleavage_hom_mk_cell_heq f g my) rfl rfl (Category.id_comp f) (Category.id_comp g)
  have hr := PseudoDoubleCategory.vcomp_heq_of_heq
    (hm := cleavage_obj_mk_loose f g mx) (hn := rfl) (hp := rfl)
    (cleavage_hom_mk_left_right f g mx).1 (cleavage_hom_mk_left_right f g mx).2
    (LooseArrow.fiber_hom_left_right φ).1 (LooseArrow.fiber_hom_left_right φ).2
    (cleavage_hom_mk_cell_heq f g mx) hα rfl rfl (Category.comp_id f) (Category.comp_id g)
  have hmid : (vcomp (Functor.Fiber.fiberInclusion.map ψ).cell
        ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
          ((LooseArrow.looseHomToFiber c d).obj my)).cell rfl rfl) ≍
      vcomp ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
          ((LooseArrow.looseHomToFiber c d).obj mx)).cell
        (Functor.Fiber.fiberInclusion.map φ).cell rfl rfl := by
    rw [← LooseArrow.comp_cell, ← LooseArrow.comp_cell]
    exact (Cell.cast_eq_iff_heq _ _ _ _).mp
      (LooseArrow.cell_cast_eq_of_eq
        ((cleavage D).pullback_map_fac (CategoryTheory.Prod.mkHom f g) φ))
  exact eq_of_heq (hl.symm.trans (hmid.trans hr))

private theorem cleavage_pullback_map_canonical {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {mx my : LooseHom c d} (φ : (LooseArrow.looseHomToFiber c d).obj mx ⟶
      (LooseArrow.looseHomToFiber c d).obj my) :
    (LooseArrow.fiberToLooseHom a b).map
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).map φ) =
      eqToHom (cleavage_pullback_obj_mk f g mx) ≫
        (restrictFunctor f g).map (eqToHom (by simp) ≫
          (LooseArrow.fiberToLooseHom c d).map φ ≫
          eqToHom (by simp)) ≫
        eqToHom (cleavage_pullback_obj_mk f g my).symm := by
  let ψ := ((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).map φ
  have hlr := LooseArrow.fiber_hom_left_right φ
  let α : mx ⟶ my := φ.val.cell.cast hlr.1 hlr.2
  have hα : φ.val.cell ≍ α :=
    (Cell.cast_eq_iff_heq φ.val.cell α hlr.1 hlr.2).mp rfl
  let β : Globular (restrict f mx g) (restrict f my g) :=
    eqToHom (cleavage_pullback_obj_mk f g mx).symm ≫
      (LooseArrow.fiberToLooseHom a b).map ψ ≫
      eqToHom (cleavage_pullback_obj_mk f g my)
  have hβ : ψ.val.cell ≍ β :=
    (LooseArrow.fiberToLooseHom_map_heq ψ).symm.trans
      ((conj_eqToHom_iff_heq' β ((LooseArrow.fiberToLooseHom a b).map ψ)
        (cleavage_pullback_obj_mk f g mx).symm (cleavage_pullback_obj_mk f g my)).mp rfl).symm
  rw [LooseArrow.fiberToLooseHom_map_eq_of_heq φ (by simp)
      (by simp) hα]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  have hβeq : β = restrictMap f g α := by
    refine IsCartesianCell.vcomp_ext (restrictCell f (my : Loose c d) g)
      (Category.id_comp f) (Category.id_comp g) ?_
    rw [cleavage_pullback_map_vcomp_restrictCell f g φ hα hβ, restrictMap_vcomp_restrictCell]
  dsimp only [β] at hβeq
  rw [restrictFunctor_map, ← hβeq]
  -- Normalize the definitionally equal restriction-functor endpoints before cancelling transport.
  change (LooseArrow.fiberToLooseHom a b).map ψ =
    eqToHom (cleavage_pullback_obj_mk f g mx) ≫
      (eqToHom (cleavage_pullback_obj_mk f g mx).symm ≫
        (LooseArrow.fiberToLooseHom a b).map ψ ≫ eqToHom (cleavage_pullback_obj_mk f g my)) ≫
      eqToHom (cleavage_pullback_obj_mk f g my).symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Pulling back along `(f, g)` via `IsEquipment.cleavage` and mapping to `LooseHom` agrees
strictly with mapping to `LooseHom` and applying `IsEquipment.restrictFunctor f g`. -/
theorem cleavage_pullback_comp_fiberToLooseHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    (cleavage D).pullback (CategoryTheory.Prod.mkHom f g) ⋙ LooseArrow.fiberToLooseHom a b =
      LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g := by
  refine Functor.hext ?_ ?_
  · intro X
    induction X using LooseArrow.fiber_ind with | mk mx =>
    exact ((cleavage_pullback_obj_mk f g mx).trans (congrArg (restrictFunctor f g).obj
      (by simp)).symm)
  · intro X Y φ
    induction X using LooseArrow.fiber_ind with | mk mx =>
    induction Y using LooseArrow.fiber_ind with | mk my =>
    have h1 := cleavage_pullback_map_canonical f g φ
    refine (conj_eqToHom_iff_heq'
      (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g) ⋙
        LooseArrow.fiberToLooseHom a b).map φ)
      ((LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g).map φ)
      ((cleavage_pullback_obj_mk f g mx).trans (congrArg (restrictFunctor f g).obj
        (by simp)).symm)
      ((cleavage_pullback_obj_mk f g my).trans (congrArg (restrictFunctor f g).obj
        (by simp)).symm).symm).mp ?_
    -- The induction principle presents raw fiber constructors; erw reduces their subtype wrappers.
    erw [Functor.comp_map, Functor.comp_map, h1]
    simp only [Functor.map_comp, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl

/-- For any cleavage `L` of `srcTgt D`, pullback along `(f, g)` is naturally isomorphic to
`restrictFunctor f g` under `LooseArrow.fiberToLooseHom`. -/
noncomputable def fiberPullbackIso (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    L.pullback (CategoryTheory.Prod.mkHom f g) ⋙ LooseArrow.fiberToLooseHom a b ≅
      LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g :=
  Functor.isoWhiskerRight (L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g))
      (LooseArrow.fiberToLooseHom a b) ≪≫
    eqToIso (cleavage_pullback_comp_fiberToLooseHom f g)

/-- The fiber comparison along identities, followed by `restrictIdIso`, is the image of
the cleavage's `pullbackId` under `fiberToLooseHom`. -/
theorem fiberPullbackIso_hom_app_id
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage) (a b : D)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b)) :
    (fiberPullbackIso L (𝟙 a) (𝟙 b)).hom.app X ≫
        (restrictIdIso a b).hom.app ((LooseArrow.fiberToLooseHom a b).obj X) =
      (LooseArrow.fiberToLooseHom a b).map ((L.pullbackId (a, b)).hom.app X) := by
  induction X using LooseArrow.fiber_ind with | mk mx =>
  -- Normalize the raw constructor supplied by fiber_ind to the canonical fiber functor.
  change (fiberPullbackIso L (𝟙 a) (𝟙 b)).hom.app
      ((LooseArrow.looseHomToFiber a b).obj mx) ≫
      (restrictIdIso a b).hom.app ((LooseArrow.fiberToLooseHom a b).obj
        ((LooseArrow.looseHomToFiber a b).obj mx)) =
    (LooseArrow.fiberToLooseHom a b).map ((L.pullbackId (a, b)).hom.app
      ((LooseArrow.looseHomToFiber a b).obj mx))
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b) :=
    (LooseArrow.looseHomToFiber a b).obj mx
  have hcleav : (LooseArrow.fiberToLooseHom a b).map
        (((cleavage D).pullbackId (a, b)).hom.app X₀) =
      eqToHom ((cleavage_pullback_obj_mk (𝟙 a) (𝟙 b) mx).trans
          (congrArg (fun x ↦ restrict (𝟙 a) x (𝟙 b))
            (by
          have hm : (LooseArrow.fiberToLooseHom a b).obj X₀ = mx := by simp [X₀]
          rw [hm]))) ≫
        (restrictIdIso a b).hom.app ((LooseArrow.fiberToLooseHom a b).obj X₀) := by
    have hcell : (((cleavage D).pullbackId (a, b)).hom.app X₀).val.cell ≍
        restrictCell (𝟙 a) ((LooseArrow.fiberToLooseHom a b).obj X₀) (𝟙 b) := by
      have hinc := (cleavage D).fiberInclusion_map_pullbackId_hom_app (a, b) X₀
      have h1 : (((cleavage D).pullbackId (a, b)).hom.app X₀).val.cell ≍
          ((cleavage D).hom (𝟙 (a, b)) X₀).cell := by
        -- fiberInclusion.map is the underlying morphism of the fiber subtype.
        change (Functor.Fiber.fiberInclusion.map
          (((cleavage D).pullbackId (a, b)).hom.app X₀)).cell ≍ _
        rw [hinc]
      exact h1.trans ((cleavage_hom_mk_cell_heq (𝟙 a) (𝟙 b) mx).trans
        (by
          have hm : (LooseArrow.fiberToLooseHom a b).obj X₀ = mx := by simp [X₀]
          rw [hm]))
    rw [LooseArrow.fiberToLooseHom_map_eq_of_heq (((cleavage D).pullbackId (a, b)).hom.app X₀)
        ((cleavage_pullback_obj_mk (𝟙 a) (𝟙 b) mx).trans
          (congrArg (fun x ↦ restrict (𝟙 a) x (𝟙 b)) (by simp [X₀])))
        rfl hcell,
      restrictIdIso_hom_app]
    simp only [eqToHom_refl, Category.comp_id]
  have hid := congrArg (LooseArrow.fiberToLooseHom a b).map
    (L.pullbackIso_hom_app_pullbackId_hom_app (cleavage D) (a, b)
      ((LooseArrow.looseHomToFiber a b).obj mx))
  rw [Functor.map_comp, hcleav] at hid
  dsimp only [X₀] at hid
  simp only [fiberPullbackIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, eqToIso.hom, eqToHom_app, Category.assoc]
  exact hid

private theorem cleavage_pullbackComp'_vcomp_heq
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (mx : LooseHom c d)
    {β : Globular (restrict hf' mx kg') (restrict h (restrict f mx g) k)}
    (hβ : (((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k)
        (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom hf' kg')
        (Prod.ext hf kg)).hom.app ((LooseArrow.looseHomToFiber c d).obj mx)).val.cell ≍ β) :
    let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d) :=
      (LooseArrow.looseHomToFiber c d).obj mx
    let ψ := ((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k)
      (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app
      X₀
    vcomp (Functor.Fiber.fiberInclusion.map ψ).cell
        (vcomp ((cleavage D).hom (CategoryTheory.Prod.mkHom h k)
            ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀)).cell
          ((cleavage D).hom (CategoryTheory.Prod.mkHom f g) X₀).cell rfl rfl) rfl rfl ≍
      vcomp β (vcomp (restrictCell h (restrict f mx g) k) (restrictCell f mx g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') := by
  intro X₀ ψ
  have hobj : (cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀ =
      (LooseArrow.looseHomToFiber a b).obj (restrict f mx g) := by
    -- Reduce the raw fiber constructor to match the existing computation lemma.
    erw [cleavage_obj, LooseArrow.looseHomToFiber_obj, LooseArrow.fiberToLooseHom_obj_mk]
    rfl
  have hhk : ((cleavage D).hom (CategoryTheory.Prod.mkHom h k)
        ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀)).cell ≍
      restrictCell h (restrict f mx g) k := by
    rw [hobj]
    exact cleavage_hom_mk_cell_heq h k (restrict f mx g)
  have hobj_loose :
      (Functor.Fiber.fiberInclusion.obj ((cleavage D).obj (CategoryTheory.Prod.mkHom h k)
        ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀))).loose =
      restrict h (restrict f mx g) k := by
    refine (cleavage_obj_loose h k _).trans (congrArg (fun y ↦ restrict h y k) ?_)
    exact cleavage_pullback_obj_mk f g mx
  have hlr_hk : ((cleavage D).hom (CategoryTheory.Prod.mkHom h k)
        ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀)).left = h ∧
      ((cleavage D).hom (CategoryTheory.Prod.mkHom h k)
        ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀)).right = k :=
    cleavage_hom_mk_left_right h k (restrict f ((LooseArrow.fiberToLooseHom c d).obj X₀) g)
  have hl1 := PseudoDoubleCategory.vcomp_heq_of_heq
    (hm := hobj_loose) (hn := cleavage_obj_mk_loose f g mx) (hp := rfl)
    hlr_hk.1 hlr_hk.2 (cleavage_hom_mk_left_right f g mx).1 (cleavage_hom_mk_left_right f g mx).2
    hhk (cleavage_hom_mk_cell_heq f g mx) rfl rfl hf kg
  exact PseudoDoubleCategory.vcomp_heq_of_heq
    (hm := cleavage_obj_mk_loose hf' kg' mx) (hn := hobj_loose) (hp := rfl)
    (LooseArrow.fiber_hom_left_right ψ).1 (LooseArrow.fiber_hom_left_right ψ).2
    (by rw [hlr_hk.1, (cleavage_hom_mk_left_right f g mx).1]; exact hf)
    (by rw [hlr_hk.2, (cleavage_hom_mk_left_right f g mx).2]; exact kg)
    hβ hl1 rfl rfl (Category.id_comp hf') (Category.id_comp kg')

private theorem cleavage_pullbackComp'_vcomp_restrictCell
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (mx : LooseHom c d)
    {β : Globular (restrict hf' mx kg') (restrict h (restrict f mx g) k)}
    (hβ : (((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k)
        (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom hf' kg')
        (Prod.ext hf kg)).hom.app ((LooseArrow.looseHomToFiber c d).obj mx)).val.cell ≍ β) :
    vcomp β (vcomp (restrictCell h (restrict f mx g) k) (restrictCell f mx g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') =
      restrictCell hf' mx kg' := by
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d) :=
    (LooseArrow.looseHomToFiber c d).obj mx
  let ψ := ((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k)
    (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app X₀
  have hfac := (cleavage D).pullbackComp'_hom_app_fac
    (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
    (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg) X₀
  have hl := cleavage_pullbackComp'_vcomp_heq h f hf' hf k g kg' kg mx hβ
  have hmid : (vcomp (Functor.Fiber.fiberInclusion.map ψ).cell
        (vcomp ((cleavage D).hom (CategoryTheory.Prod.mkHom h k)
            ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀)).cell
          ((cleavage D).hom (CategoryTheory.Prod.mkHom f g) X₀).cell rfl rfl) rfl rfl) ≍
      restrictCell hf' mx kg' := by
    rw [← LooseArrow.comp_cell, ← LooseArrow.comp_cell]
    exact ((Cell.cast_eq_iff_heq _ _ _ _).mp (LooseArrow.cell_cast_eq_of_eq hfac)).trans
      (cleavage_hom_mk_cell_heq hf' kg' mx)
  exact eq_of_heq (hl.symm.trans hmid)

private theorem pullback_comp_obj_eq {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (mx : LooseHom c d) :
    (restrictFunctor f g ⋙ restrictFunctor h k).obj mx =
      (LooseArrow.fiberToLooseHom a' b').obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom h k)).obj
          (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj
            ((LooseArrow.looseHomToFiber c d).obj mx))) := by
  -- Reduce the canonical fiber constructor to match the raw-constructor computation lemma.
  erw [cleavage_pullback_obj, cleavage_pullback_obj, LooseArrow.looseHomToFiber_obj,
    LooseArrow.fiberToLooseHom_obj_mk]
  rfl

private theorem cleavage_pullbackComp'_hom_app_map
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (mx : LooseHom c d) :
    (LooseArrow.fiberToLooseHom a' b').map
        (((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
          (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx)) =
      eqToHom (cleavage_pullback_obj_mk hf' kg' mx) ≫
        (restrictCompNatIso h f k g hf' hf kg' kg).hom.app mx ≫
        eqToHom (pullback_comp_obj_eq h f k g mx) := by
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d) :=
    (LooseArrow.looseHomToFiber c d).obj mx
  let ψ := ((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k)
    (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app X₀
  have hobj1 := cleavage_pullback_obj_mk hf' kg' mx
  have hobj2 : (LooseArrow.fiberToLooseHom a' b').obj
      (((cleavage D).pullback (CategoryTheory.Prod.mkHom h k)).obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj X₀)) =
      restrict h (restrict f mx g) k := by
    rw [cleavage_pullback_obj, cleavage_pullback_obj]
    simp [X₀]
  let β : Globular (restrict hf' mx kg') (restrict h (restrict f mx g) k) :=
    eqToHom hobj1.symm ≫ (LooseArrow.fiberToLooseHom a' b').map ψ ≫ eqToHom hobj2
  have hβ : ψ.val.cell ≍ β :=
    (LooseArrow.fiberToLooseHom_map_heq ψ).symm.trans
      ((conj_eqToHom_iff_heq' β ((LooseArrow.fiberToLooseHom a' b').map ψ)
        hobj1.symm hobj2).mp rfl).symm
  have : IsCartesianCell
      (vcomp (restrictCell h (restrict f (mx : Loose c d) g) k)
        (restrictCell f (mx : Loose c d) g) hf kg) := by
    subst hf kg
    exact isCartesianCell_vcomp _ _
  have hβeq : β = (restrictCompNatIso h f k g hf' hf kg' kg).hom.app mx :=
    IsCartesianCell.vcomp_ext _ (Category.id_comp hf') (Category.id_comp kg')
      ((cleavage_pullbackComp'_vcomp_restrictCell h f hf' hf k g kg' kg mx hβ).trans
        (by rw [restrictCompNatIso_hom_app,
          restrictCompIso_hom_vcomp h f mx k g hf' hf kg' kg]))
  rw [← hβeq]
  -- The target uses functor-composition objects; β uses the definitionally equal restrictions.
  change (LooseArrow.fiberToLooseHom a' b').map ψ =
    eqToHom hobj1 ≫ (eqToHom hobj1.symm ≫ (LooseArrow.fiberToLooseHom a' b').map ψ ≫
      eqToHom hobj2) ≫ eqToHom hobj2.symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem fiberPullbackIso_hom_app_comp_end
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (mx : LooseHom c d)
    (hend : (LooseArrow.fiberToLooseHom a' b').obj (((cleavage D).pullback
          (CategoryTheory.Prod.mkHom h k)).obj (((cleavage D).pullback
          (CategoryTheory.Prod.mkHom f g)).obj ((LooseArrow.looseHomToFiber c d).obj mx))) =
        (restrictFunctor h k).obj ((LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g).obj
          ((LooseArrow.looseHomToFiber c d).obj mx))) :
    (LooseArrow.fiberToLooseHom a' b').map
          ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom hf' kg')).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx)) ≫
        eqToHom (cleavage_pullback_obj_mk hf' kg' mx) ≫
        (restrictCompNatIso h f k g hf' hf kg' kg).hom.app mx ≫
        eqToHom ((pullback_comp_obj_eq h f k g mx).trans hend) =
      (LooseArrow.fiberToLooseHom a' b').map
          ((L.pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
            (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx)) ≫
        (LooseArrow.fiberToLooseHom a' b').map
          ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom h k)).hom.app
            ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj
              ((LooseArrow.looseHomToFiber c d).obj mx))) ≫
        (eqToIso (cleavage_pullback_comp_fiberToLooseHom h k)).hom.app
          ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj
            ((LooseArrow.looseHomToFiber c d).obj mx)) ≫
        (restrictFunctor h k).map ((LooseArrow.fiberToLooseHom a b).map
          ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g)).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx))) ≫
        (restrictFunctor h k).map
          ((eqToIso (cleavage_pullback_comp_fiberToLooseHom f g)).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx)) := by
  let X₀ := (LooseArrow.looseHomToFiber c d).obj mx
  have hcleav := cleavage_pullbackComp'_hom_app_map h f hf' hf k g kg' kg mx
  have hcomp := congrArg (LooseArrow.fiberToLooseHom a' b').map
    (L.pullbackIso_hom_app_pullbackComp'_hom_app (cleavage D)
      (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
      (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg) X₀)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hcleav] at hcomp
  let E := eqToIso (cleavage_pullback_comp_fiberToLooseHom h k)
  have hnat := E.hom.naturality
    ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g)).hom.app X₀)
  have heq : (LooseArrow.fiberToLooseHom a' b').map
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom h k)).map
          ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g)).hom.app X₀)) =
      E.hom.app ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj X₀) ≫
        (restrictFunctor h k).map ((LooseArrow.fiberToLooseHom a b).map
          ((L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g)).hom.app X₀)) ≫
        E.inv.app (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj X₀) := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (E.app _)).mpr hnat
  have hcomp_end := congrArg (· ≫ eqToHom hend) hcomp
  rw [heq] at hcomp_end
  simp only [Category.assoc, eqToHom_trans] at hcomp_end
  have hEinv : E.inv.app (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj X₀) ≫
      eqToHom hend =
      (restrictFunctor h k).map ((eqToIso (cleavage_pullback_comp_fiberToLooseHom f g)).hom.app
        X₀) := by
    simp only [E, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_map]
  rw [hEinv] at hcomp_end
  exact hcomp_end

/-- The fiber comparison respects `pullbackComp'` and `restrictCompNatIso` for the
factorizations `h ≫ f = hf'` and `k ≫ g = kg'`. -/
theorem fiberPullbackIso_hom_app_comp
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg')
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d)) :
    (fiberPullbackIso L hf' kg').hom.app X ≫
        (restrictCompNatIso h f k g hf' hf kg' kg).hom.app
          ((LooseArrow.fiberToLooseHom c d).obj X) =
      (LooseArrow.fiberToLooseHom a' b').map
          ((L.pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
            (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app X) ≫
        (fiberPullbackIso L h k).hom.app ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj X) ≫
          (restrictFunctor h k).map ((fiberPullbackIso L f g).hom.app X) := by
  induction X using LooseArrow.fiber_ind with | mk mx =>
  -- Normalize the raw constructor from fiber_ind before rewriting natural-transformation apps.
  change (fiberPullbackIso L hf' kg').hom.app ((LooseArrow.looseHomToFiber c d).obj mx) ≫
      (restrictCompNatIso h f k g hf' hf kg' kg).hom.app
        ((LooseArrow.fiberToLooseHom c d).obj ((LooseArrow.looseHomToFiber c d).obj mx)) =
    (LooseArrow.fiberToLooseHom a' b').map
        ((L.pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
          (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app
          ((LooseArrow.looseHomToFiber c d).obj mx)) ≫
      (fiberPullbackIso L h k).hom.app ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj
        ((LooseArrow.looseHomToFiber c d).obj mx)) ≫
      (restrictFunctor h k).map ((fiberPullbackIso L f g).hom.app
        ((LooseArrow.looseHomToFiber c d).obj mx))
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d) :=
    (LooseArrow.looseHomToFiber c d).obj mx
  have hnat_comp := (restrictCompNatIso h f k g hf' hf kg' kg).hom.naturality
    (eqToHom (by simp : (LooseArrow.fiberToLooseHom c d).obj
      ((LooseArrow.looseHomToFiber c d).obj mx) = mx))
  have hend : (LooseArrow.fiberToLooseHom a' b').obj (((cleavage D).pullback
        (CategoryTheory.Prod.mkHom h k)).obj (((cleavage D).pullback
        (CategoryTheory.Prod.mkHom f g)).obj X₀)) =
      (restrictFunctor h k).obj ((restrictFunctor f g).obj
        ((LooseArrow.fiberToLooseHom c d).obj X₀)) := by
    rw [cleavage_pullback_obj, cleavage_pullback_obj]
    rfl
  have hmid : (eqToIso (cleavage_pullback_comp_fiberToLooseHom hf' kg')).hom.app X₀ ≫
        (restrictCompNatIso h f k g hf' hf kg' kg).hom.app
          ((LooseArrow.fiberToLooseHom c d).obj X₀) =
      eqToHom (cleavage_pullback_obj_mk hf' kg' mx) ≫
        (restrictCompNatIso h f k g hf' hf kg' kg).hom.app mx ≫
        eqToHom ((pullback_comp_obj_eq h f k g mx).trans hend) := by
    rw [← cancel_mono ((restrictFunctor f g ⋙ restrictFunctor h k).map
      (eqToHom (by simp : (LooseArrow.fiberToLooseHom c d).obj
      ((LooseArrow.looseHomToFiber c d).obj mx) = mx)))]
    dsimp only [X₀]
    simp only [eqToIso.hom, eqToHom_app, Category.assoc]
    rw [← hnat_comp]
    simp only [Functor.comp_map, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.comp_id]
  dsimp only [fiberPullbackIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  simp only [Category.assoc]
  rw [hmid, Functor.map_comp]
  exact fiberPullbackIso_hom_app_comp_end L h f hf' hf k g kg' kg mx hend

/-- Restriction with its loose hom-categories lifted into the universes of the fibers of
`srcTgt D`. This permits comparison even when the tight universes exceed the loose ones. -/
-- Exposed so the component functors and their lifted endpoints can be used in the comparison.
@[expose]
noncomputable def restrictPseudofunctorLift (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D] :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{max v x, max u w} :=
  let obj (p : (D × D)ᵒᵖ) : Cat.{max v x, max u w} :=
    Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom p.unop.1 p.unop.2)))
  let map {p q : (D × D)ᵒᵖ} (fg : p ⟶ q) : obj p ⥤ obj q :=
    { obj n := ULiftHom.objUp.{max u w, v} ⟨(restrictFunctor fg.unop.1 fg.unop.2).obj
        (ULift.down (ULiftHom.objDown.{max u w, v} n))⟩
      map α := ⟨(restrictFunctor fg.unop.1 fg.unop.2).map α.down⟩
      map_id n := ULift.ext ((restrictFunctor fg.unop.1 fg.unop.2).map_id (ULift.down
        (ULiftHom.objDown.{max u w, v} n)))
      map_comp α β := ULift.ext ((restrictFunctor fg.unop.1 fg.unop.2).map_comp α.down β.down) }
  let mapId (p : (D × D)ᵒᵖ) : map (𝟙 p) ≅ 𝟭 (obj p) :=
    NatIso.ofComponents (fun n ↦ (ULiftHomULiftCategory.equiv.{v, u} _).functor.mapIso
      ((restrictIdIso p.unop.1 p.unop.2).app (ULift.down (ULiftHom.objDown.{max u w, v} n))))
      (fun α ↦ ULift.ext ((restrictIdIso p.unop.1 p.unop.2).hom.naturality α.down))
  let mapComp {p q r : (D × D)ᵒᵖ} (fg : p ⟶ q) (hk : q ⟶ r)
      (comp : p ⟶ r) (hc : fg ≫ hk = comp) : map comp ≅ map fg ⋙ map hk :=
    NatIso.ofComponents (fun n ↦ (ULiftHomULiftCategory.equiv.{v, u} _).functor.mapIso
      ((restrictCompNatIso hk.unop.1 fg.unop.1 hk.unop.2 fg.unop.2
        comp.unop.1 (congrArg (fun t ↦ t.unop.1) hc)
        comp.unop.2 (congrArg (fun t ↦ t.unop.2) hc)).app (ULift.down (ULiftHom.objDown.{max u w,
          v} n))))
      (fun α ↦ ULift.ext ((restrictCompNatIso hk.unop.1 fg.unop.1 hk.unop.2 fg.unop.2
        comp.unop.1 (congrArg (fun t ↦ t.unop.1) hc)
        comp.unop.2 (congrArg (fun t ↦ t.unop.2) hc)).hom.naturality α.down))
  LocallyDiscrete.mkCatPseudofunctor map mapId mapComp
    (fun _ _ _ _ _ _ hfg hgh hfgh hfgh' n ↦ ULift.ext
      (restrictCompNatIso_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (congrArg (fun k ↦ k.unop.2) hfg) (congrArg (fun k ↦ k.unop.2) hgh)
        (congrArg (fun k ↦ k.unop.2) hfgh) (congrArg (fun k ↦ k.unop.2) hfgh') (ULift.down
          (ULiftHom.objDown.{max u w, v} n))))
    (fun _ hf n ↦ ULift.ext
      (restrictCompNatIso_left_unitality _ (congrArg (fun k ↦ k.unop.1) hf)
        _ (congrArg (fun k ↦ k.unop.2) hf) (ULift.down (ULiftHom.objDown.{max u w, v} n))))
    (fun _ hf n ↦ ULift.ext
      (restrictCompNatIso_right_unitality _ (congrArg (fun k ↦ k.unop.1) hf)
        _ (congrArg (fun k ↦ k.unop.2) hf) (ULift.down (ULiftHom.objDown.{max u w, v} n))))

/-- The lifted restriction pseudofunctor takes values in lifted loose hom-categories. -/
@[simp]
theorem restrictPseudofunctorLift_obj (S : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorLift D).obj S =
      Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom S.as.unop.1 S.as.unop.2))) := (rfl)

/-- The object action of lifted restriction is the lift of the original restriction. -/
@[simp]
theorem restrictPseudofunctorLift_map_obj {S T : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T)
    (n : ULiftHom.{v} (ULift.{u} (LooseHom S.as.unop.1 S.as.unop.2))) :
    ((restrictPseudofunctorLift D).map f).toFunctor.obj n =
      ULiftHom.objUp.{max u w, v} ⟨(restrictFunctor f.as.unop.1 f.as.unop.2).obj
        (ULift.down (ULiftHom.objDown.{max u w, v} n))⟩ := (rfl)

/-- The morphism action of lifted restriction is the lift of the original restriction map. -/
@[simp]
theorem restrictPseudofunctorLift_map_map {S T : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T)
    {m n : ULiftHom.{v} (ULift.{u} (LooseHom S.as.unop.1 S.as.unop.2))} (α : m ⟶ n) :
    ((restrictPseudofunctorLift D).map f).toFunctor.map α =
      ⟨(restrictFunctor f.as.unop.1 f.as.unop.2).map α.down⟩ := (rfl)

private noncomputable def fiberPullbackIsoLift
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    L.pullback (CategoryTheory.Prod.mkHom f g) ⋙ LooseArrow.fiberToLooseHom a b ⋙
        (ULiftHomULiftCategory.equiv.{v, u} _).functor ≅
      (LooseArrow.fiberToLooseHom c d ⋙ (ULiftHomULiftCategory.equiv.{v, u} _).functor) ⋙
        ((restrictPseudofunctorLift D).map (CategoryTheory.Prod.mkHom f g).op.toLoc).toFunctor :=
  NatIso.ofComponents (fun X ↦ (ULiftHomULiftCategory.equiv.{v, u} _).functor.mapIso
    ((fiberPullbackIso L f g).app X))
    (fun φ ↦ ULift.ext ((fiberPullbackIso L f g).hom.naturality φ))

/-- For any cleavage of `srcTgt D`, the strong comparison from the pseudofunctor of fibers
to restriction, with the loose hom-categories lifted to the fibers' universes. -/
noncomputable def fiberPseudofunctorStrongTrans
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage) :
    L.pseudofunctor ⟶ restrictPseudofunctorLift D where
  app S := (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2 ⋙
    (ULiftHomULiftCategory.equiv.{v, u} _).functor).toCatHom
  naturality f := Cat.Hom.isoMk (fiberPullbackIsoLift L f.as.unop.1 f.as.unop.2)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor
      (restrictPseudofunctorLift D)
      (fun S ↦ (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2 ⋙
        (ULiftHomULiftCategory.equiv.{v, u} _).functor).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (fiberPullbackIsoLift L f.as.unop.1 f.as.unop.2)) η
  -- At a fiber object, the Cat wrappers reduce to components and identities. Reducing once
  -- also exposes the ULiftHom morphism, so ULift.ext reduces coherence to the unlifted law.
  naturality_id S := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ ULift.ext ?_))
    change (fiberPullbackIso L (𝟙 S.as.unop.1) (𝟙 S.as.unop.2)).hom.app X ≫
        (restrictIdIso S.as.unop.1 S.as.unop.2).hom.app
          ((LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).obj X) =
      (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).map
        ((L.pullbackId S.as.unop).hom.app X) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact fiberPullbackIso_hom_app_id L S.as.unop.1 S.as.unop.2 X
  naturality_comp f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ ULift.ext ?_))
    change (fiberPullbackIso L (f ≫ g).as.unop.1 (f ≫ g).as.unop.2).hom.app X ≫
        (restrictCompNatIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2
          (f ≫ g).as.unop.1 rfl (f ≫ g).as.unop.2 rfl).hom.app
          ((LooseArrow.fiberToLooseHom _ _).obj X) =
      (LooseArrow.fiberToLooseHom _ _).map
          ((L.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app X) ≫ 𝟙 _ ≫
        (fiberPullbackIso L g.as.unop.1 g.as.unop.2).hom.app
          ((L.pullback f.as.unop).obj X) ≫ 𝟙 _ ≫
        (restrictFunctor g.as.unop.1 g.as.unop.2).map
          ((fiberPullbackIso L f.as.unop.1 f.as.unop.2).hom.app X) ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact fiberPullbackIso_hom_app_comp L g.as.unop.1 f.as.unop.1 (f ≫ g).as.unop.1 rfl
      g.as.unop.2 f.as.unop.2 (f ≫ g).as.unop.2 rfl X

/-- The component of the fiber comparison is the fiber equivalence followed by universe lift. -/
@[simp]
theorem fiberPseudofunctorStrongTrans_app
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    (S : LocallyDiscrete (D × D)ᵒᵖ) :
    (fiberPseudofunctorStrongTrans L).app S =
      (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2 ⋙
        (ULiftHomULiftCategory.equiv.{v, u} _).functor).toCatHom := by rfl

/-- The naturality component of the fiber comparison is the lifted component of
`fiberPullbackIso`. Heterogeneous equality avoids exposing the transformation's component data. -/
@[simp]
theorem fiberPseudofunctorStrongTrans_naturality_hom
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {S T : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) S.as.unop) :
    ((fiberPseudofunctorStrongTrans L).naturality f).hom.toNatTrans.app X ≍
      (ULiftHomULiftCategory.equiv.{v, u} (LooseHom T.as.unop.1 T.as.unop.2)).functor.map
        ((fiberPullbackIso L f.as.unop.1 f.as.unop.2).hom.app X) := by rfl

/-- The pseudofunctor of fibers of `srcTgt D` is equivalent to restriction on the lifted
loose hom-categories, without any inequality between the tight and loose universes. -/
noncomputable def fiberPseudofunctorEquivalence
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage) :
    Bicategory.Equivalence L.pseudofunctor (restrictPseudofunctorLift D) :=
  have : ∀ S, ((fiberPseudofunctorStrongTrans L).app S).toFunctor.IsEquivalence := fun S ↦ by
    rw [fiberPseudofunctorStrongTrans_app, Functor.toCatHom_toFunctor,
      ← LooseArrow.fiberEquivLooseHom_functor]
    exact ((LooseArrow.fiberEquivLooseHom S.as.unop.1 S.as.unop.2).trans
      (ULiftHomULiftCategory.equiv.{v, u} _)).isEquivalence_functor
  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (fiberPseudofunctorStrongTrans L)

end Fibers

end IsEquipment

end TauCeti
