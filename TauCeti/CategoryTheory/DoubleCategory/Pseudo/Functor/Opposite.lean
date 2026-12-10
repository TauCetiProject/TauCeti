/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Loose- and tight-opposite actions on double functors

Passing to the loose opposite `LooseOp D` (`Dˡᵒᵖ`) reverses loose composition and exchanges left
and right tight frames of cells, while keeping tight composition intact; any prelax or lax double
functor `F : D → E` induces `F.looseOp` of the same variance from `LooseOp D` to `LooseOp E`.
Passing to the tight opposite `Dᵒᵖ` reverses tight arrows and tight composition of cells,
interchanging lax and oplax comparison directions; any prelax or oplax double functor `F : D → E`
induces a prelax double functor `F.tightOp` and a lax double functor `F.tightOp : Dᵒᵖ → Eᵒᵖ`.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseOp`: induced prelax double functor on loose opposites.
* `TauCeti.LaxDoubleFunctor.looseOp`: induced lax double functor on loose opposites.
* `TauCeti.PrelaxDoubleFunctor.tightOp`: induced prelax double functor on tight opposites.
* `TauCeti.OplaxDoubleFunctor.tightOp`: induced lax double functor on tight opposites.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §§2, 6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-! ### Loose opposite -/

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
theorem unlop_looseOp_mapGlobular (F : PrelaxDoubleFunctor D E) {a b : LooseOp D}
    {m n : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m n) :
    (F.looseOp.mapGlobular α).unlop = F.mapGlobular α.unlop := by
  rw [mapGlobular_def, LooseOp.unlop_cast, F.mapGlobular_def]
  -- `F.looseOp.mapCell α` unlops definitionally to `F.mapCell α.unlop` with matching cast.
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
    simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerRight,
      LooseOp.unlop_globular_whiskerLeft, PrelaxDoubleFunctor.unlop_looseOp_mapGlobular,
      LooseOp.unlop_associator]
    -- Opposite comparison fields and object maps reduce by their exposed definitions.
    exact F.mapComp_assoc_inv p.unlop n.unlop m.unlop)
  mapUnit_left m := LooseOp.cell_ext (by
    simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerRight,
      PrelaxDoubleFunctor.unlop_looseOp_mapGlobular, LooseOp.unlop_leftUnitor]
    exact F.mapUnit_right m.unlop)
  mapUnit_right m := LooseOp.cell_ext (by
    simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerLeft,
      PrelaxDoubleFunctor.unlop_looseOp_mapGlobular, LooseOp.unlop_rightUnitor]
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
      have h : Globular.comp (G.mapUnit (F.obj x.unlop)) (G.mapGlobular (F.mapUnit x.unlop)) =
          Globular.comp (G.mapUnit (F.obj x.unlop))
            (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapUnit x)).unlop := by
        rw [PrelaxDoubleFunctor.unlop_looseOp_mapGlobular]; rfl
      rw [looseOp_mapUnit, comp_mapUnit, comp_mapUnit, LooseOp.unlop_globular_comp,
        looseOp_mapUnit, looseOp_mapUnit]
      -- `h` matches modulo definitional reduction of `F.looseOp.obj x` and `LooseOp.Cell.unlop`.
      exact h)))
    (fun m n => heq_of_eq (LooseOp.cell_ext (by
      have h : Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
            (G.mapGlobular (F.mapComp n.unlop m.unlop)) =
          Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
            (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapComp m n)).unlop := by
        rw [PrelaxDoubleFunctor.unlop_looseOp_mapGlobular]; rfl
      rw [looseOp_mapComp, comp_mapComp, comp_mapComp, LooseOp.unlop_globular_comp,
        looseOp_mapComp, looseOp_mapComp]
      -- `h` matches modulo definitional reduction of `F.looseOp.mapLoose` and `LooseOp.Cell.unlop`.
      exact h)))

instance isIsoCell_looseOp_mapUnit (F : LaxDoubleFunctor D E) (a : LooseOp D)
    [IsIsoCell (F.mapUnit a.unlop)] : IsIsoCell (F.looseOp.mapUnit a) :=
  (LooseOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unlop)))

/-- Passing to the loose opposite preserves and reflects normality. -/
@[simp]
theorem isNormal_looseOp_iff (F : LaxDoubleFunctor D E) : F.looseOp.IsNormal ↔ F.IsNormal := by
  constructor
  · intro h
    exact ⟨fun a => (LooseOp.isIsoCell_iff (F.looseOp.mapUnit (LooseOp.lop a))).mp
      (h.isIsoCell_mapUnit (LooseOp.lop a))⟩
  · intro h
    exact ⟨fun a => inferInstance⟩

instance isNormal_looseOp (F : LaxDoubleFunctor D E) [F.IsNormal] : F.looseOp.IsNormal :=
  (isNormal_looseOp_iff F).mpr inferInstance

end LaxDoubleFunctor

/-! ### Tight opposite -/

namespace PrelaxDoubleFunctor

/-- The prelax double functor `Dᵒᵖ → Eᵒᵖ` induced by `F : PrelaxDoubleFunctor D E`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent comparison types.
@[expose] def tightOp (F : PrelaxDoubleFunctor D E) :
    PrelaxDoubleFunctor Dᵒᵖ Eᵒᵖ where
  obj a := op (F.obj a.unop)
  map f := (F.map f.unop).op
  map_id a := congrArg Quiver.Hom.op (F.map_id a.unop)
  map_comp f g := congrArg Quiver.Hom.op (F.map_comp g.unop f.unop)
  mapLoose m := TightOp.opLoose (F.mapLoose m.unop)
  mapCell α := TightOp.Cell.op (F.mapCell α.unop)
  mapCell_id m := TightOp.cell_ext (by rw [TightOp.unop_cast]; exact F.mapCell_id m.unop)
  mapCell_vcomp α β hf hg := by
    subst hf hg
    exact TightOp.cell_ext (F.mapCell_vcomp β.unop α.unop rfl rfl)

@[simp]
theorem tightOp_obj (F : PrelaxDoubleFunctor D E) (a : Dᵒᵖ) :
    F.tightOp.obj a = op (F.obj a.unop) := (rfl)

@[simp]
theorem tightOp_map (F : PrelaxDoubleFunctor D E) {a b : Dᵒᵖ} (f : a ⟶ b) :
    F.tightOp.map f = (F.map f.unop).op := (rfl)

@[simp]
theorem tightOp_mapLoose (F : PrelaxDoubleFunctor D E) {a b : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) :
    F.tightOp.mapLoose m = TightOp.opLoose (F.mapLoose m.unop) := (rfl)

@[simp]
theorem tightOp_mapCell (F : PrelaxDoubleFunctor D E) {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    F.tightOp.mapCell α = TightOp.Cell.op (F.mapCell α.unop) := (rfl)

@[simp]
theorem unop_tightOp_mapGlobular (F : PrelaxDoubleFunctor D E) {a b : Dᵒᵖ}
    {m n : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m n) :
    (F.tightOp.mapGlobular α).unop = F.mapGlobular α.unop := by
  rw [mapGlobular_def, TightOp.unop_cast, F.mapGlobular_def]
  -- `F.tightOp.mapCell α` unops definitionally to `F.mapCell α.unop` with matching cast.
  rfl

@[simp]
theorem tightOp_id : (id D).tightOp = id Dᵒᵖ :=
  hext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem tightOp_comp (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).tightOp = F.tightOp.comp G.tightOp :=
  hext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end PrelaxDoubleFunctor

namespace OplaxDoubleFunctor

/-- The lax double functor `Dᵒᵖ → Eᵒᵖ` induced by `F : OplaxDoubleFunctor D E` via tight
duality. -/
-- Exposed so `toPrelaxDoubleFunctor`, `mapUnit`, and `mapComp` compute definitionally.
@[expose] def tightOp (F : OplaxDoubleFunctor D E) : LaxDoubleFunctor Dᵒᵖ Eᵒᵖ where
  toPrelaxDoubleFunctor := F.toPrelaxDoubleFunctor.tightOp
  mapUnit a := TightOp.Cell.op (F.mapUnit a.unop)
  mapComp m n := TightOp.Cell.op (F.mapComp m.unop n.unop)
  mapUnit_naturality f := TightOp.cell_ext (F.mapUnit_naturality f.unop).symm
  mapComp_naturality α β := TightOp.cell_ext (F.mapComp_naturality α.unop β.unop).symm
  mapComp_assoc m n p := TightOp.cell_ext (by
    simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
      TightOp.unop_globular_whiskerLeft, PrelaxDoubleFunctor.unop_tightOp_mapGlobular,
      TightOp.unop_associator]
    -- Opposite comparison fields and object maps reduce by their exposed definitions.
    exact F.mapComp_assoc_inv m.unop n.unop p.unop)
  mapUnit_left m := TightOp.cell_ext (by
    simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
      PrelaxDoubleFunctor.unop_tightOp_mapGlobular, TightOp.unop_leftUnitor]
    -- Opposite comparison fields and object maps reduce by their exposed definitions.
    exact F.mapUnit_left_inv m.unop)
  mapUnit_right m := TightOp.cell_ext (by
    simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerLeft,
      PrelaxDoubleFunctor.unop_tightOp_mapGlobular, TightOp.unop_rightUnitor]
    -- Opposite comparison fields and object maps reduce by their exposed definitions.
    exact F.mapUnit_right_inv m.unop)

@[simp]
theorem tightOp_toPrelaxDoubleFunctor (F : OplaxDoubleFunctor D E) :
    F.tightOp.toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.tightOp := (rfl)

@[simp]
theorem tightOp_mapUnit (F : OplaxDoubleFunctor D E) (a : Dᵒᵖ) :
    F.tightOp.mapUnit a = TightOp.Cell.op (F.mapUnit a.unop) := (rfl)

@[simp]
theorem tightOp_mapComp (F : OplaxDoubleFunctor D E) {a b c : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    F.tightOp.mapComp m n = TightOp.Cell.op (F.mapComp m.unop n.unop) := (rfl)

@[simp]
theorem tightOp_id : (id D).tightOp = LaxDoubleFunctor.id Dᵒᵖ :=
  LaxDoubleFunctor.hext PrelaxDoubleFunctor.tightOp_id (fun _ => HEq.rfl) (fun _ _ => HEq.rfl)

@[simp]
theorem tightOp_comp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    (F.comp G).tightOp = F.tightOp.comp G.tightOp :=
  LaxDoubleFunctor.hext (PrelaxDoubleFunctor.tightOp_comp _ _)
    (fun x => heq_of_eq (TightOp.cell_ext (by
      have h : Globular.comp (G.mapGlobular (F.mapUnit x.unop)) (G.mapUnit (F.obj x.unop)) =
          Globular.comp (G.toPrelaxDoubleFunctor.tightOp.mapGlobular (F.tightOp.mapUnit x)).unop
            (G.mapUnit (F.obj x.unop)) := by
        rw [PrelaxDoubleFunctor.unop_tightOp_mapGlobular]; rfl
      rw [tightOp_mapUnit, comp_mapUnit, LaxDoubleFunctor.comp_mapUnit,
        TightOp.unop_globular_comp, tightOp_mapUnit, tightOp_mapUnit]
      -- `h` matches modulo definitional reduction of `F.tightOp.obj x` and `TightOp.Cell.unop`.
      exact h)))
    (fun m n => heq_of_eq (TightOp.cell_ext (by
      have h : Globular.comp (G.mapGlobular (F.mapComp m.unop n.unop))
            (G.mapComp (F.mapLoose m.unop) (F.mapLoose n.unop)) =
          Globular.comp (G.toPrelaxDoubleFunctor.tightOp.mapGlobular (F.tightOp.mapComp m n)).unop
            (G.mapComp (F.mapLoose m.unop) (F.mapLoose n.unop)) := by
        rw [PrelaxDoubleFunctor.unop_tightOp_mapGlobular]; rfl
      rw [tightOp_mapComp, comp_mapComp, LaxDoubleFunctor.comp_mapComp,
        TightOp.unop_globular_comp, tightOp_mapComp, tightOp_mapComp]
      -- `h` matches modulo definitional reduction of `F.tightOp.mapLoose` and `TightOp.Cell.unop`.
      exact h)))

instance isIsoCell_tightOp_mapUnit (F : OplaxDoubleFunctor D E) (a : Dᵒᵖ)
    [IsIsoCell (F.mapUnit a.unop)] : IsIsoCell (F.tightOp.mapUnit a) :=
  (TightOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unop)))

/-- Passing to the tight opposite preserves and reflects normality. -/
@[simp]
theorem isNormal_tightOp_iff (F : OplaxDoubleFunctor D E) : F.tightOp.IsNormal ↔ F.IsNormal := by
  constructor
  · intro h
    exact ⟨fun a => (TightOp.isIsoCell_iff (F.tightOp.mapUnit (op a))).mp
      (h.isIsoCell_mapUnit (op a))⟩
  · intro h
    exact ⟨fun a => inferInstance⟩

instance isNormal_tightOp (F : OplaxDoubleFunctor D E) [F.IsNormal] : F.tightOp.IsNormal :=
  (isNormal_tightOp_iff F).mpr inferInstance

end OplaxDoubleFunctor

end TauCeti
