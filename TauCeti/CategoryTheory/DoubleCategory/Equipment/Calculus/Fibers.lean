/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Substitution
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage

/-!
# Restriction and extension as a cleavage and cocleavage of fibers

For any equipment `D`, chosen restrictions and extensions equip the canonical projection
`PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` with a cleavage (`IsEquipment.cleavage`)
and a cocleavage (`IsEquipment.cocleavage`). Under the fiber equivalence
`LooseArrow.fiberEquivLooseHom`, the resulting pseudofunctor of fibers of any cleavage on
`srcTgt D` is strongly equivalent to `IsEquipment.restrictPseudofunctor D`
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

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-! ### Comparison with the pseudofunctor of fibers of `srcTgt D` -/

section Fibers

omit [IsEquipment D] in
private theorem fiber_ind {a b : D}
    {motive : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) → Prop}
    (mk : ∀ m : LooseHom a b, motive ((LooseArrow.looseHomToFiber a b).obj m))
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)) :
    motive X := by
  rcases X with ⟨⟨sx, tx, mx⟩, hx⟩
  obtain ⟨hsx, htx⟩ := Prod.mk.inj hx
  dsimp at hsx htx
  subst sx tx
  exact mk mx

omit [IsEquipment D] in
private theorem heq_eqToHom_comp_eqToHom {C : Type*} [Category C]
    {X X' Y Y' : C} (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) :
    f ≍ eqToHom hx.symm ≫ f ≫ eqToHom hy := by
  subst hx hy
  simp

omit [IsEquipment D] in
private theorem fiberToLooseHom_looseHomToFiber_obj {a b : D} (m : LooseHom a b) :
    (LooseArrow.fiberToLooseHom a b).obj ((LooseArrow.looseHomToFiber a b).obj m) = m :=
  Functor.congr_obj (LooseArrow.looseHomToFiber_comp_fiberToLooseHom a b) m

omit [IsEquipment D] in
private theorem looseArrow_comp_eqToHom_cell {a b c d : D} {m : Loose a b} {n' : Loose c d}
    {X : LooseArrow D} (α : (⟨a, b, m⟩ : LooseArrow D) ⟶ X)
    (h : X = (⟨c, d, n'⟩ : LooseArrow D)) :
    (α ≫ eqToHom h).cell ≍ α.cell := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

variable (D) in
/-- The cleavage of `PseudoDoubleCategory.srcTgt D` induced by chosen restrictions
`IsEquipment.restrict`. Exposed so its objects and morphisms compute via `looseHomToFiber` and
`restrictCell`. -/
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
`IsEquipment.extend`. Exposed so its objects and morphisms compute via `looseHomToFiber` and
`extendCell`. -/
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

private theorem cleavage_hom_mk_left_right {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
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

private theorem cleavage_obj_loose {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (c, d)) :
    (Functor.Fiber.fiberInclusion.obj ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X)).loose =
      restrict f ((LooseArrow.fiberToLooseHom c d).obj X) g :=
  rfl

private theorem cleavage_obj_mk_loose {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : LooseHom c d) :
    (Functor.Fiber.fiberInclusion.obj ((cleavage D).obj (CategoryTheory.Prod.mkHom f g)
        ((LooseArrow.looseHomToFiber c d).obj m))).loose =
      restrict f m g :=
  (cleavage_obj_loose f g _).trans
    (congrArg (fun x ↦ restrict f x g) (fiberToLooseHom_looseHomToFiber_obj m))

private theorem cleavage_hom_mk_cell_heq {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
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
    looseArrow_comp_eqToHom_cell _
      (congrArg Functor.Fiber.fiberInclusion.obj
        (Functor.congr_obj (LooseArrow.fiberToLooseHom_comp_looseHomToFiber c d)
          ((LooseArrow.looseHomToFiber c d).obj n)))
  have h2 := fiberToLooseHom_looseHomToFiber_obj n
  exact h1.trans (by rw [h2])

omit [IsEquipment D] in
private theorem fiberToLooseHom_map_eq_of_heq {a b : D}
    {mx my : LooseHom a b}
    {X Y : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)}
    (φ : X ⟶ Y) (hx : (LooseArrow.fiberToLooseHom a b).obj X = mx)
    (hy : (LooseArrow.fiberToLooseHom a b).obj Y = my)
    {α : mx ⟶ my} (hα : φ.val.cell ≍ α) :
    (LooseArrow.fiberToLooseHom a b).map φ = eqToHom hx ≫ α ≫ eqToHom hy.symm :=
  eq_of_heq ((LooseArrow.fiberToLooseHom_map_heq φ).trans
    (hα.trans (heq_eqToHom_comp_eqToHom hx.symm hy.symm α)))

private theorem cleavage_pullback_obj_mk {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : LooseHom c d) :
    (LooseArrow.fiberToLooseHom a b).obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj
          ((LooseArrow.looseHomToFiber c d).obj n)) =
      restrict f n g := by
  dsimp only [Functor.Cleavage.pullback_obj, cleavage]
  rw [fiberToLooseHom_looseHomToFiber_obj, fiberToLooseHom_looseHomToFiber_obj]

private theorem cleavage_pullback_obj_mk_func {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (n : LooseHom c d) :
    (LooseArrow.fiberToLooseHom a b).obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj
          ((LooseArrow.looseHomToFiber c d).obj n)) =
      (restrictFunctor f g).obj n :=
  cleavage_pullback_obj_mk f g n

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
    change (Functor.Fiber.fiberInclusion.map ψ ≫
        (cleavage D).hom (CategoryTheory.Prod.mkHom f g)
          ((LooseArrow.looseHomToFiber c d).obj my)).cell ≍
      ((cleavage D).hom (CategoryTheory.Prod.mkHom f g)
          ((LooseArrow.looseHomToFiber c d).obj mx) ≫
        Functor.Fiber.fiberInclusion.map φ).cell
    rw [(cleavage D).pullback_map_fac (CategoryTheory.Prod.mkHom f g) φ]
  exact eq_of_heq (hl.symm.trans (hmid.trans hr))

private theorem cleavage_pullback_map_canonical {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {mx my : LooseHom c d} (φ : (LooseArrow.looseHomToFiber c d).obj mx ⟶
      (LooseArrow.looseHomToFiber c d).obj my) :
    (LooseArrow.fiberToLooseHom a b).map
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).map φ) =
      eqToHom (cleavage_pullback_obj_mk_func f g mx) ≫
        (restrictFunctor f g).map (eqToHom (fiberToLooseHom_looseHomToFiber_obj mx).symm ≫
          (LooseArrow.fiberToLooseHom c d).map φ ≫
          eqToHom (fiberToLooseHom_looseHomToFiber_obj my)) ≫
        eqToHom (cleavage_pullback_obj_mk_func f g my).symm := by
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
      (heq_eqToHom_comp_eqToHom (cleavage_pullback_obj_mk f g mx)
        (cleavage_pullback_obj_mk f g my) ((LooseArrow.fiberToLooseHom a b).map ψ))
  rw [fiberToLooseHom_map_eq_of_heq φ (fiberToLooseHom_looseHomToFiber_obj mx)
      (fiberToLooseHom_looseHomToFiber_obj my) hα]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  have hβeq : β = restrictMap f g α := by
    refine IsCartesianCell.vcomp_ext (restrictCell f (my : Loose c d) g)
      (Category.id_comp f) (Category.id_comp g) ?_
    rw [cleavage_pullback_map_vcomp_restrictCell f g φ hα hβ, restrictMap_vcomp_restrictCell]
  dsimp only [β] at hβeq
  rw [restrictFunctor_map, ← hβeq]
  change (LooseArrow.fiberToLooseHom a b).map ψ =
    eqToHom (cleavage_pullback_obj_mk f g mx) ≫
      (eqToHom (cleavage_pullback_obj_mk f g mx).symm ≫
        (LooseArrow.fiberToLooseHom a b).map ψ ≫ eqToHom (cleavage_pullback_obj_mk f g my)) ≫
      eqToHom (cleavage_pullback_obj_mk f g my).symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem restrictFunctor_map_eqToHom_comp {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m n p q : LooseHom c d} (hm : m = n) (hn : p = q) (α : n ⟶ p) :
    (restrictFunctor f g).map (eqToHom hm ≫ α ≫ eqToHom hn) =
      eqToHom (congrArg (restrictFunctor f g).obj hm) ≫ (restrictFunctor f g).map α ≫
        eqToHom (congrArg (restrictFunctor f g).obj hn) := by
  subst hm hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Pulling back along `(f, g)` via `IsEquipment.cleavage` and mapping to `LooseHom` agrees
strictly with mapping to `LooseHom` and applying `IsEquipment.restrictFunctor f g`. -/
theorem cleavage_pullback_comp_fiberToLooseHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    (cleavage D).pullback (CategoryTheory.Prod.mkHom f g) ⋙ LooseArrow.fiberToLooseHom a b =
      LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g := by
  refine Functor.hext ?_ ?_
  · intro X
    induction X using fiber_ind with | mk mx =>
    exact ((cleavage_pullback_obj_mk_func f g mx).trans (congrArg (restrictFunctor f g).obj
      (fiberToLooseHom_looseHomToFiber_obj mx)).symm)
  · intro X Y φ
    induction X using fiber_ind with | mk mx =>
    induction Y using fiber_ind with | mk my =>
    have h1 := cleavage_pullback_map_canonical f g φ
    refine (conj_eqToHom_iff_heq'
      (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g) ⋙
        LooseArrow.fiberToLooseHom a b).map φ)
      ((LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g).map φ)
      ((cleavage_pullback_obj_mk_func f g mx).trans (congrArg (restrictFunctor f g).obj
        (fiberToLooseHom_looseHomToFiber_obj mx)).symm)
      ((cleavage_pullback_obj_mk_func f g my).trans (congrArg (restrictFunctor f g).obj
        (fiberToLooseHom_looseHomToFiber_obj my)).symm).symm).mp ?_
    rw [Functor.comp_map, Functor.comp_map, h1, restrictFunctor_map_eqToHom_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- For any cleavage `L` of `srcTgt D`, pullback along `(f, g)` is naturally isomorphic to
`restrictFunctor f g` under `LooseArrow.fiberToLooseHom`. -/
noncomputable def fiberPullbackIso (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    L.pullback (CategoryTheory.Prod.mkHom f g) ⋙ LooseArrow.fiberToLooseHom a b ≅
      LooseArrow.fiberToLooseHom c d ⋙ restrictFunctor f g :=
  Functor.isoWhiskerRight (L.pullbackIso (cleavage D) (CategoryTheory.Prod.mkHom f g))
      (LooseArrow.fiberToLooseHom a b) ≪≫
    eqToIso (cleavage_pullback_comp_fiberToLooseHom f g)

theorem fiberPullbackIso_hom_app_id
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage) (a b : D)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b)) :
    (fiberPullbackIso L (𝟙 a) (𝟙 b)).hom.app X ≫
        (restrictIdIso a b).hom.app ((LooseArrow.fiberToLooseHom a b).obj X) =
      (LooseArrow.fiberToLooseHom a b).map ((L.pullbackId (a, b)).hom.app X) := by
  induction X using fiber_ind with | mk mx =>
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (a, b) :=
    (LooseArrow.looseHomToFiber a b).obj mx
  have hcleav : (LooseArrow.fiberToLooseHom a b).map
        (((cleavage D).pullbackId (a, b)).hom.app X₀) =
      eqToHom ((cleavage_pullback_obj_mk (𝟙 a) (𝟙 b) mx).trans
          (congrArg (fun x ↦ restrict (𝟙 a) x (𝟙 b))
            (fiberToLooseHom_looseHomToFiber_obj mx).symm)) ≫
        (restrictIdIso a b).hom.app ((LooseArrow.fiberToLooseHom a b).obj X₀) := by
    have hcell : (((cleavage D).pullbackId (a, b)).hom.app X₀).val.cell ≍
        restrictCell (𝟙 a) ((LooseArrow.fiberToLooseHom a b).obj X₀) (𝟙 b) := by
      have hinc := (cleavage D).fiberInclusion_map_pullbackId_hom_app (a, b) X₀
      have h1 : (((cleavage D).pullbackId (a, b)).hom.app X₀).val.cell ≍
          ((cleavage D).hom (𝟙 (a, b)) X₀).cell := by
        change (Functor.Fiber.fiberInclusion.map
          (((cleavage D).pullbackId (a, b)).hom.app X₀)).cell ≍ _
        rw [hinc]
      exact h1.trans ((cleavage_hom_mk_cell_heq (𝟙 a) (𝟙 b) mx).trans
        (by rw [fiberToLooseHom_looseHomToFiber_obj]))
    rw [fiberToLooseHom_map_eq_of_heq (((cleavage D).pullbackId (a, b)).hom.app X₀)
        ((cleavage_pullback_obj_mk (𝟙 a) (𝟙 b) mx).trans
          (congrArg (fun x ↦ restrict (𝟙 a) x (𝟙 b)) (fiberToLooseHom_looseHomToFiber_obj mx).symm))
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
    dsimp only [cleavage, X₀]
    exact congrArg (LooseArrow.looseHomToFiber a b).obj
      (congrArg (fun x ↦ restrict f x g) (fiberToLooseHom_looseHomToFiber_obj mx))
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
    dsimp only [cleavage, X₀]
    rw [fiberToLooseHom_looseHomToFiber_obj, fiberToLooseHom_looseHomToFiber_obj]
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
    change (Functor.Fiber.fiberInclusion.map ψ ≫
        (cleavage D).hom (CategoryTheory.Prod.mkHom h k)
          ((cleavage D).obj (CategoryTheory.Prod.mkHom f g) X₀) ≫
        (cleavage D).hom (CategoryTheory.Prod.mkHom f g) X₀).cell ≍
      restrictCell hf' mx kg'
    rw [hfac]
    exact cleavage_hom_mk_cell_heq hf' kg' mx
  exact eq_of_heq (hl.symm.trans hmid)

private theorem pullback_comp_obj_eq {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (mx : LooseHom c d) :
    (restrictFunctor f g ⋙ restrictFunctor h k).obj mx =
      (LooseArrow.fiberToLooseHom a' b').obj
        (((cleavage D).pullback (CategoryTheory.Prod.mkHom h k)).obj
          (((cleavage D).pullback (CategoryTheory.Prod.mkHom f g)).obj
            ((LooseArrow.looseHomToFiber c d).obj mx))) := by
  dsimp only [Functor.comp_obj, restrictFunctor_obj, Functor.Cleavage.pullback_obj, cleavage]
  rw [fiberToLooseHom_looseHomToFiber_obj, fiberToLooseHom_looseHomToFiber_obj,
    fiberToLooseHom_looseHomToFiber_obj]
  rfl

private theorem cleavage_pullbackComp'_hom_app_map
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (mx : LooseHom c d) :
    (LooseArrow.fiberToLooseHom a' b').map
        (((cleavage D).pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
          (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app
            ((LooseArrow.looseHomToFiber c d).obj mx)) =
      eqToHom (cleavage_pullback_obj_mk_func hf' kg' mx) ≫
        (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app mx ≫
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
    dsimp only [Functor.Cleavage.pullback_obj, cleavage, X₀]
    rw [fiberToLooseHom_looseHomToFiber_obj, fiberToLooseHom_looseHomToFiber_obj,
      fiberToLooseHom_looseHomToFiber_obj]
  let β : Globular (restrict hf' mx kg') (restrict h (restrict f mx g) k) :=
    eqToHom hobj1.symm ≫ (LooseArrow.fiberToLooseHom a' b').map ψ ≫ eqToHom hobj2
  have hβ : ψ.val.cell ≍ β :=
    (LooseArrow.fiberToLooseHom_map_heq ψ).symm.trans
      (heq_eqToHom_comp_eqToHom hobj1 hobj2 ((LooseArrow.fiberToLooseHom a' b').map ψ))
  have : IsCartesianCell
      (vcomp (restrictCell h (restrict f (mx : Loose c d) g) k)
        (restrictCell f (mx : Loose c d) g) hf kg) := by
    subst hf kg
    exact isCartesianCell_vcomp _ _
  have hβeq : β = (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app mx :=
    IsCartesianCell.vcomp_ext _ (Category.id_comp hf') (Category.id_comp kg')
      ((cleavage_pullbackComp'_vcomp_restrictCell h f hf' hf k g kg' kg mx hβ).trans
        (restrictCompNatIso'_hom_app_vcomp h f hf' hf k g kg' kg mx).symm)
  rw [← hβeq]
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
        eqToHom (cleavage_pullback_obj_mk_func hf' kg' mx) ≫
        (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app mx ≫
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

theorem fiberPullbackIso_hom_app_comp
    (L : (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).Cleavage)
    {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg')
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d)) :
    (fiberPullbackIso L hf' kg').hom.app X ≫
        (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app
          ((LooseArrow.fiberToLooseHom c d).obj X) =
      (LooseArrow.fiberToLooseHom a' b').map
          ((L.pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
            (CategoryTheory.Prod.mkHom hf' kg') (Prod.ext hf kg)).hom.app X) ≫
        (fiberPullbackIso L h k).hom.app ((L.pullback (CategoryTheory.Prod.mkHom f g)).obj X) ≫
          (restrictFunctor h k).map ((fiberPullbackIso L f g).hom.app X) := by
  induction X using fiber_ind with | mk mx =>
  let X₀ : Functor.Fiber (PseudoDoubleCategory.srcTgt D) (c, d) :=
    (LooseArrow.looseHomToFiber c d).obj mx
  have hnat_comp := (restrictCompNatIso' h f hf' hf k g kg' kg).hom.naturality
    (eqToHom (fiberToLooseHom_looseHomToFiber_obj mx))
  have hend : (LooseArrow.fiberToLooseHom a' b').obj (((cleavage D).pullback
        (CategoryTheory.Prod.mkHom h k)).obj (((cleavage D).pullback
        (CategoryTheory.Prod.mkHom f g)).obj X₀)) =
      (restrictFunctor h k).obj ((restrictFunctor f g).obj
        ((LooseArrow.fiberToLooseHom c d).obj X₀)) := by
    conv_lhs =>
      dsimp only [Functor.Cleavage.pullback_obj, cleavage, X₀]
      rw [fiberToLooseHom_looseHomToFiber_obj, fiberToLooseHom_looseHomToFiber_obj]
    rfl
  have hmid : (eqToIso (cleavage_pullback_comp_fiberToLooseHom hf' kg')).hom.app X₀ ≫
        (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app
          ((LooseArrow.fiberToLooseHom c d).obj X₀) =
      eqToHom (cleavage_pullback_obj_mk_func hf' kg' mx) ≫
        (restrictCompNatIso' h f hf' hf k g kg' kg).hom.app mx ≫
        eqToHom ((pullback_comp_obj_eq h f k g mx).trans hend) := by
    rw [← cancel_mono ((restrictFunctor f g ⋙ restrictFunctor h k).map
      (eqToHom (fiberToLooseHom_looseHomToFiber_obj mx)))]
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

/-- For any cleavage `L` of `srcTgt D`, the canonical strong transformation from the
pseudofunctor of fibers `L.pseudofunctor` to `restrictPseudofunctor D`. -/
@[expose]
noncomputable def fiberPseudofunctorStrongTrans
    {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, max u w, max v x} D] [IsEquipment D]
    (L : (PseudoDoubleCategory.srcTgt.{u, v, max u w, max v x} D).Cleavage) :
    L.pseudofunctor ⟶ restrictPseudofunctor.{u, v, max u w, max v x} D where
  app S := (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).toCatHom
  naturality f := Cat.Hom.isoMk (fiberPullbackIso L f.as.unop.1 f.as.unop.2)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor
      (restrictPseudofunctor D)
      (fun S ↦ (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (fiberPullbackIso L f.as.unop.1 f.as.unop.2)) η
  naturality_id S := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ ?_))
    change (fiberPullbackIso L (𝟙 S.as.unop.1) (𝟙 S.as.unop.2)).hom.app X ≫
        (restrictIdIso S.as.unop.1 S.as.unop.2).hom.app
          ((LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).obj X) =
      (LooseArrow.fiberToLooseHom S.as.unop.1 S.as.unop.2).map
        ((L.pullbackId S.as.unop).hom.app X) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact fiberPullbackIso_hom_app_id L S.as.unop.1 S.as.unop.2 X
  naturality_comp f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ ?_))
    change (fiberPullbackIso L (f ≫ g).as.unop.1 (f ≫ g).as.unop.2).hom.app X ≫
        (restrictCompNatIso' g.as.unop.1 f.as.unop.1 (f ≫ g).as.unop.1
            (congrArg (fun k ↦ k.as.unop.1) (rfl : f ≫ g = f ≫ g))
            g.as.unop.2 f.as.unop.2 (f ≫ g).as.unop.2
            (congrArg (fun k ↦ k.as.unop.2) (rfl : f ≫ g = f ≫ g))).hom.app
          ((LooseArrow.fiberToLooseHom _ _).obj X) =
      (LooseArrow.fiberToLooseHom _ _).map
          ((L.pullbackComp' g.as.unop f.as.unop _
            (rfl : g.as.unop ≫ f.as.unop = (f ≫ g).as.unop)).hom.app X) ≫
        𝟙 _ ≫
          (fiberPullbackIso L g.as.unop.1 g.as.unop.2).hom.app
            ((L.pullback f.as.unop).obj X) ≫
            𝟙 _ ≫
              (restrictFunctor g.as.unop.1 g.as.unop.2).map
                ((fiberPullbackIso L f.as.unop.1 f.as.unop.2).hom.app X) ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact fiberPullbackIso_hom_app_comp L g.as.unop.1 f.as.unop.1 (f ≫ g).as.unop.1
      (congrArg (fun k ↦ k.as.unop.1) (rfl : f ≫ g = f ≫ g))
      g.as.unop.2 f.as.unop.2 (f ≫ g).as.unop.2
      (congrArg (fun k ↦ k.as.unop.2) (rfl : f ≫ g = f ≫ g)) X

/-- The pseudofunctor of fibers of `PseudoDoubleCategory.srcTgt D` is equivalent in `Cat`-valued
pseudofunctors to `IsEquipment.restrictPseudofunctor D`. -/
noncomputable def fiberPseudofunctorEquivalence
    {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, max u w, max v x} D] [IsEquipment D]
    (L : (PseudoDoubleCategory.srcTgt.{u, v, max u w, max v x} D).Cleavage) :
    Bicategory.Equivalence L.pseudofunctor (restrictPseudofunctor.{u, v, max u w, max v x} D) :=
  have : ∀ S, ((fiberPseudofunctorStrongTrans L).app S).toFunctor.IsEquivalence := fun S ↦ by
    dsimp only [fiberPseudofunctorStrongTrans, Functor.toCatHom_toFunctor]
    rw [← LooseArrow.fiberEquivLooseHom_functor]
    exact (LooseArrow.fiberEquivLooseHom S.as.unop.1 S.as.unop.2).isEquivalence_functor
  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (fiberPseudofunctorStrongTrans L)

end Fibers

end IsEquipment

end TauCeti
