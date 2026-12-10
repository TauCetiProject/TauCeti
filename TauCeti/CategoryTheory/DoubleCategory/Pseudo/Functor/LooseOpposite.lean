/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite

/-!
# Loose-opposite action on double functors

Passing to the loose opposite `LooseOp D` (`Dˡᵒᵖ`) reverses loose composition and exchanges left
and right tight frames of cells. Consequently, any prelax, lax, or oplax double functor `F` from
`D` to `E` induces a double functor `F.looseOp` of the same variance from `LooseOp D` to
`LooseOp E`, with `mapComp` arguments reversed and `mapUnit_left`/`mapUnit_right` interchanged.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseOp`: induced prelax double functor on loose opposites.
* `TauCeti.LaxDoubleFunctor.looseOp`: induced lax double functor on loose opposites.
* `TauCeti.OplaxDoubleFunctor.looseOp`: induced oplax double functor on loose opposites.
* `TauCeti.LooseOp.unlop_toGlobularIso_inv`: compatibility of `IsIsoCell.toGlobularIso` inverses
  with `LooseOp.Cell.unlop`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §§2, 6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Compatibility of `IsIsoCell.toGlobularIso` inverses with `LooseOp.Cell.unlop`. -/
theorem LooseOp.unlop_toGlobularIso_inv {a b : LooseOp D}
    {m n : PseudoDoubleCategoryStruct.Loose a b}
    (α : Globular m n) [IsIsoCell α] [IsIsoCell α.unlop] :
    ((IsIsoCell.toGlobularIso α).inv).unlop = (IsIsoCell.toGlobularIso α.unlop).inv := by
  have h : vcomp (IsIsoCell.toGlobularIso α.unlop).hom ((IsIsoCell.toGlobularIso α).inv).unlop
      (Category.id_comp _) (Category.id_comp _) = cellId m.unlop := by
    have h0 := congrArg LooseOp.Cell.unlop (IsIsoCell.toGlobularIso α).hom_inv_id
    rw [LooseOp.unlop_vcomp, IsIsoCell.toGlobularIso_hom, LooseOp.unlop_cellId] at h0
    rw [IsIsoCell.toGlobularIso_hom]
    exact h0
  exact ((IsIsoCell.toGlobularIso α.unlop).inv_eq_of_vcomp_eq_id _ h).symm

namespace PrelaxDoubleFunctor

/-- The prelax double functor `LooseOp D → LooseOp E` induced by `F : PrelaxDoubleFunctor D E`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent comparison types.
@[expose] def looseOp (F : PrelaxDoubleFunctor D E) :
    PrelaxDoubleFunctor (LooseOp D) (LooseOp E) where
  obj a := LooseOp.lop (F.obj a.unlop)
  map f := LooseOp.lopHom (F.map f.hom)
  map_id a := congrArg LooseOp.lopHom (F.map_id a.unlop)
  map_comp f g := congrArg LooseOp.lopHom (F.map_comp f.hom g.hom)
  mapLoose m := LooseOp.lopLoose (F.mapLoose m.unlop)
  mapCell α := LooseOp.Cell.lop (F.mapCell α.unlop)
  mapCell_id m := LooseOp.cell_ext (by rw [LooseOp.unlop_cast]; exact F.mapCell_id m.unlop)
  mapCell_vcomp α β hf hg := by
    subst hf hg
    exact LooseOp.cell_ext (F.mapCell_vcomp α.unlop β.unlop rfl rfl)

@[simp]
theorem looseOp_obj (F : PrelaxDoubleFunctor D E) (a : LooseOp D) :
    F.looseOp.obj a = LooseOp.lop (F.obj a.unlop) := (rfl)

@[simp]
theorem looseOp_map (F : PrelaxDoubleFunctor D E) {a b : LooseOp D} (f : a ⟶ b) :
    F.looseOp.map f = LooseOp.lopHom (F.map f.hom) := (rfl)

@[simp]
theorem looseOp_mapLoose (F : PrelaxDoubleFunctor D E) {a b : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) :
    F.looseOp.mapLoose m = LooseOp.lopLoose (F.mapLoose m.unlop) := (rfl)

@[simp]
theorem looseOp_mapCell (F : PrelaxDoubleFunctor D E) {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    F.looseOp.mapCell α = LooseOp.Cell.lop (F.mapCell α.unlop) := (rfl)

@[simp]
theorem looseOp_mapGlobular (F : PrelaxDoubleFunctor D E) {a b : LooseOp D}
    {m n : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m n) :
    (F.looseOp.mapGlobular α).unlop = F.mapGlobular α.unlop := by
  rw [mapGlobular_def, LooseOp.unlop_cast, F.mapGlobular_def]
  rfl

@[simp]
theorem looseOp_id : (id D).looseOp = id (LooseOp D) :=
  hext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem looseOp_comp (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).looseOp = F.looseOp.comp G.looseOp :=
  hext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end PrelaxDoubleFunctor

namespace LaxDoubleFunctor

/-- The lax double functor `LooseOp D → LooseOp E` induced by `F : LaxDoubleFunctor D E`,
reversing the order of `mapComp` arguments. -/
-- Exposed so `toPrelaxDoubleFunctor`, `mapUnit`, and `mapComp` compute definitionally.
@[expose] def looseOp (F : LaxDoubleFunctor D E) :
    LaxDoubleFunctor (LooseOp D) (LooseOp E) where
  toPrelaxDoubleFunctor := F.toPrelaxDoubleFunctor.looseOp
  mapUnit a := LooseOp.Cell.lop (F.mapUnit a.unlop)
  mapComp m n := LooseOp.Cell.lop (F.mapComp n.unlop m.unlop)
  mapUnit_naturality f := LooseOp.cell_ext (F.mapUnit_naturality f.hom)
  mapComp_naturality α β := LooseOp.cell_ext (F.mapComp_naturality β.unlop α.unlop)
  mapComp_assoc m n p := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerRight, PrelaxDoubleFunctor.looseOp_mapGlobular,
      LooseOp.unlop_associator, LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_associator]
    dsimp only [PrelaxDoubleFunctor.looseOp, LooseOp.lopLoose, LooseOp.lopCell]
    change Globular.comp (Globular.whiskerLeft (F.mapLoose p.unlop) (F.mapComp n.unlop m.unlop))
        (Globular.comp (F.mapComp p.unlop (n.unlop ⊙ m.unlop))
          (F.mapGlobular (associatorInv p.unlop n.unlop m.unlop))) =
      Globular.comp (associatorInv (F.mapLoose p.unlop) (F.mapLoose n.unlop) (F.mapLoose m.unlop))
        (Globular.comp (Globular.whiskerRight (F.mapComp p.unlop n.unlop) (F.mapLoose m.unlop))
          (F.mapComp (p.unlop ⊙ n.unlop) m.unlop))
    rw [eq_comm, Globular.comp_def (associatorInv _ _ _), ← associatorIso_inv,
      CellIso.inv_vcomp_eq_iff]
    rw [← Globular.comp_def]
    simp only [← Globular.comp_assoc]
    rw [Globular.comp_def _ (F.mapGlobular _), ← associatorIso_inv p.unlop n.unlop m.unlop,
      ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
    simpa only [associatorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
      Globular.comp_assoc] using F.mapComp_assoc p.unlop n.unlop m.unlop)
  mapUnit_left m := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerRight, PrelaxDoubleFunctor.looseOp_mapGlobular,
      LooseOp.unlop_leftUnitor]
    exact F.mapUnit_right m.unlop)
  mapUnit_right m := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerLeft, PrelaxDoubleFunctor.looseOp_mapGlobular,
      LooseOp.unlop_rightUnitor]
    exact F.mapUnit_left m.unlop)

@[simp]
theorem looseOp_toPrelaxDoubleFunctor (F : LaxDoubleFunctor D E) :
    F.looseOp.toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.looseOp := (rfl)

@[simp]
theorem looseOp_mapUnit (F : LaxDoubleFunctor D E) (a : LooseOp D) :
    F.looseOp.mapUnit a = LooseOp.Cell.lop (F.mapUnit a.unlop) := (rfl)

@[simp]
theorem looseOp_mapComp (F : LaxDoubleFunctor D E) {a b c : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    F.looseOp.mapComp m n = LooseOp.Cell.lop (F.mapComp n.unlop m.unlop) := (rfl)

@[simp]
theorem looseOp_id : (id D).looseOp = id (LooseOp D) :=
  hext PrelaxDoubleFunctor.looseOp_id (fun _ => HEq.rfl) (fun _ _ => HEq.rfl)

@[simp]
theorem looseOp_comp (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    (F.comp G).looseOp = F.looseOp.comp G.looseOp :=
  hext (PrelaxDoubleFunctor.looseOp_comp _ _)
    (fun x => heq_of_eq (LooseOp.cell_ext (by
      rw [looseOp_mapUnit, comp_mapUnit, comp_mapUnit, LooseOp.unlop_globular_comp,
        looseOp_mapUnit, looseOp_mapUnit]
      change Globular.comp (G.mapUnit (F.obj x.unlop)) (G.mapGlobular (F.mapUnit x.unlop)) =
        Globular.comp (G.mapUnit (F.obj x.unlop))
          (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapUnit x)).unlop
      rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl)))
    (fun m n => heq_of_eq (LooseOp.cell_ext (by
      rw [looseOp_mapComp, comp_mapComp, comp_mapComp, LooseOp.unlop_globular_comp,
        looseOp_mapComp, looseOp_mapComp]
      change Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
          (G.mapGlobular (F.mapComp n.unlop m.unlop)) =
        Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
          (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapComp m n)).unlop
      rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl)))

instance isIsoCell_looseOp_mapUnit (F : LaxDoubleFunctor D E) (a : LooseOp D)
    [IsIsoCell (F.mapUnit a.unlop)] : IsIsoCell (F.looseOp.mapUnit a) :=
  (LooseOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unlop)))

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

/-- The oplax double functor `LooseOp D → LooseOp E` induced by `F : OplaxDoubleFunctor D E`,
reversing the order of `mapComp` arguments. -/
-- Exposed so `toPrelaxDoubleFunctor`, `mapUnit`, and `mapComp` compute definitionally.
@[expose] def looseOp (F : OplaxDoubleFunctor D E) :
    OplaxDoubleFunctor (LooseOp D) (LooseOp E) where
  toPrelaxDoubleFunctor := F.toPrelaxDoubleFunctor.looseOp
  mapUnit a := LooseOp.Cell.lop (F.mapUnit a.unlop)
  mapComp m n := LooseOp.Cell.lop (F.mapComp n.unlop m.unlop)
  mapUnit_naturality f := LooseOp.cell_ext (F.mapUnit_naturality f.hom)
  mapComp_naturality α β := LooseOp.cell_ext (F.mapComp_naturality β.unlop α.unlop)
  mapComp_assoc m n p := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      PrelaxDoubleFunctor.looseOp_mapGlobular, LooseOp.unlop_associator,
      LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerRight,
      LooseOp.unlop_associator]
    dsimp only [PrelaxDoubleFunctor.looseOp, LooseOp.lopLoose, LooseOp.lopCell]
    change Globular.comp (F.mapGlobular (associatorInv p.unlop n.unlop m.unlop))
        (Globular.comp (F.mapComp (p.unlop ⊙ n.unlop) m.unlop)
          (Globular.whiskerRight (F.mapComp p.unlop n.unlop) (F.mapLoose m.unlop))) =
      Globular.comp (F.mapComp p.unlop (n.unlop ⊙ m.unlop))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose p.unlop) (F.mapComp n.unlop m.unlop))
          (associatorInv (F.mapLoose p.unlop) (F.mapLoose n.unlop) (F.mapLoose m.unlop)))
    rw [Globular.comp_def (F.mapGlobular _), ← associatorIso_inv p.unlop n.unlop m.unlop,
      ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.inv_vcomp_eq_iff]
    rw [← Globular.comp_def]
    simp only [← Globular.comp_assoc]
    rw [Globular.comp_def _ (associatorInv _ _ _), ← associatorIso_inv,
      CellIso.eq_vcomp_inv_iff]
    simpa only [associatorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
      Globular.comp_assoc] using (F.mapComp_assoc p.unlop n.unlop m.unlop).symm)
  mapUnit_left m := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerRight, LooseOp.unlop_leftUnitor,
      PrelaxDoubleFunctor.looseOp_mapGlobular]
    exact F.mapUnit_right m.unlop)
  mapUnit_right m := LooseOp.cell_ext (by
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_rightUnitor,
      PrelaxDoubleFunctor.looseOp_mapGlobular]
    exact F.mapUnit_left m.unlop)

@[simp]
theorem looseOp_toPrelaxDoubleFunctor (F : OplaxDoubleFunctor D E) :
    F.looseOp.toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.looseOp := (rfl)

@[simp]
theorem looseOp_mapUnit (F : OplaxDoubleFunctor D E) (a : LooseOp D) :
    F.looseOp.mapUnit a = LooseOp.Cell.lop (F.mapUnit a.unlop) := (rfl)

@[simp]
theorem looseOp_mapComp (F : OplaxDoubleFunctor D E) {a b c : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    F.looseOp.mapComp m n = LooseOp.Cell.lop (F.mapComp n.unlop m.unlop) := (rfl)

@[simp]
theorem looseOp_id : (id D).looseOp = id (LooseOp D) :=
  hext PrelaxDoubleFunctor.looseOp_id (fun _ => HEq.rfl) (fun _ _ => HEq.rfl)

@[simp]
theorem looseOp_comp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    (F.comp G).looseOp = F.looseOp.comp G.looseOp :=
  hext (PrelaxDoubleFunctor.looseOp_comp _ _)
    (fun x => heq_of_eq (LooseOp.cell_ext (by
      rw [looseOp_mapUnit, comp_mapUnit, comp_mapUnit, LooseOp.unlop_globular_comp,
        looseOp_mapUnit, looseOp_mapUnit]
      change Globular.comp (G.mapGlobular (F.mapUnit x.unlop)) (G.mapUnit (F.obj x.unlop)) =
        Globular.comp (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapUnit x)).unlop
          (G.mapUnit (F.obj x.unlop))
      rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl)))
    (fun m n => heq_of_eq (LooseOp.cell_ext (by
      rw [looseOp_mapComp, comp_mapComp, comp_mapComp, LooseOp.unlop_globular_comp,
        looseOp_mapComp, looseOp_mapComp]
      change Globular.comp (G.mapGlobular (F.mapComp n.unlop m.unlop))
          (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop)) =
        Globular.comp (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapComp m n)).unlop
          (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
      rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl)))

instance isIsoCell_looseOp_mapUnit (F : OplaxDoubleFunctor D E) (a : LooseOp D)
    [IsIsoCell (F.mapUnit a.unlop)] : IsIsoCell (F.looseOp.mapUnit a) :=
  (LooseOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unlop)))

end OplaxDoubleFunctor

end TauCeti
