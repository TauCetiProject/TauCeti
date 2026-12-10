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
theorem looseOp_mapGlobular (F : PrelaxDoubleFunctor D E) {a b : LooseOp D}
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
    have h : Globular.comp (Globular.whiskerLeft (F.mapLoose p.unlop) (F.mapComp n.unlop m.unlop))
        (Globular.comp (F.mapComp p.unlop (n.unlop ⊙ m.unlop))
          (F.mapGlobular (associatorInv p.unlop n.unlop m.unlop))) =
      Globular.comp (associatorInv (F.mapLoose p.unlop) (F.mapLoose n.unlop) (F.mapLoose m.unlop))
        (Globular.comp (Globular.whiskerRight (F.mapComp p.unlop n.unlop) (F.mapLoose m.unlop))
          (F.mapComp (p.unlop ⊙ n.unlop) m.unlop)) := by
      rw [eq_comm, Globular.comp_def (associatorInv _ _ _), ← associatorIso_inv,
        CellIso.inv_vcomp_eq_iff, ← Globular.comp_def]
      simp only [← Globular.comp_assoc]
      rw [Globular.comp_def _ (F.mapGlobular _), ← associatorIso_inv p.unlop n.unlop m.unlop,
        ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
      simpa only [associatorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
        Globular.comp_assoc] using F.mapComp_assoc p.unlop n.unlop m.unlop
    rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerRight, PrelaxDoubleFunctor.looseOp_mapGlobular,
      LooseOp.unlop_associator, LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp,
      LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_associator]
    -- `h` matches the goal modulo definitional reduction of `looseOp` and `LooseOp` operations.
    exact h)
  mapUnit_left m := LooseOp.cell_ext (by
    simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerRight,
      PrelaxDoubleFunctor.looseOp_mapGlobular, LooseOp.unlop_leftUnitor]
    exact F.mapUnit_right m.unlop)
  mapUnit_right m := LooseOp.cell_ext (by
    simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerLeft,
      PrelaxDoubleFunctor.looseOp_mapGlobular, LooseOp.unlop_rightUnitor]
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
        rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl
      rw [looseOp_mapUnit, comp_mapUnit, comp_mapUnit, LooseOp.unlop_globular_comp,
        looseOp_mapUnit, looseOp_mapUnit]
      -- `h` matches modulo definitional reduction of `F.looseOp.obj x` and `LooseOp.Cell.unlop`.
      exact h)))
    (fun m n => heq_of_eq (LooseOp.cell_ext (by
      have h : Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
            (G.mapGlobular (F.mapComp n.unlop m.unlop)) =
          Globular.comp (G.mapComp (F.mapLoose n.unlop) (F.mapLoose m.unlop))
            (G.toPrelaxDoubleFunctor.looseOp.mapGlobular (F.looseOp.mapComp m n)).unlop := by
        rw [PrelaxDoubleFunctor.looseOp_mapGlobular]; rfl
      rw [looseOp_mapComp, comp_mapComp, comp_mapComp, LooseOp.unlop_globular_comp,
        looseOp_mapComp, looseOp_mapComp]
      -- `h` matches modulo definitional reduction of `F.looseOp.mapLoose` and `LooseOp.Cell.unlop`.
      exact h)))

instance isIsoCell_looseOp_mapUnit (F : LaxDoubleFunctor D E) (a : LooseOp D)
    [IsIsoCell (F.mapUnit a.unlop)] : IsIsoCell (F.looseOp.mapUnit a) :=
  (LooseOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unlop)))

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
theorem tightOp_mapGlobular (F : PrelaxDoubleFunctor D E) {a b : Dᵒᵖ}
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
    have h : Globular.comp
        (Globular.comp (F.mapGlobular (associatorInv m.unop n.unop p.unop))
          (F.mapComp (m.unop ⊙ n.unop) p.unop))
        (Globular.whiskerRight (F.mapComp m.unop n.unop) (F.mapLoose p.unop)) =
      Globular.comp
        (Globular.comp (F.mapComp m.unop (n.unop ⊙ p.unop))
          (Globular.whiskerLeft (F.mapLoose m.unop) (F.mapComp n.unop p.unop)))
        (associatorInv (F.mapLoose m.unop) (F.mapLoose n.unop) (F.mapLoose p.unop)) := by
      rw [Globular.comp_assoc, Globular.comp_def (F.mapGlobular _) _,
        ← associatorIso_inv m.unop n.unop p.unop, ← PrelaxDoubleFunctor.mapGlobularIso_inv,
        CellIso.inv_vcomp_eq_iff (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hf' := Category.id_comp _) (hg' := Category.id_comp _), ← Globular.comp_def]
      simp only [← Globular.comp_assoc]
      rw [Globular.comp_def _ (associatorInv _ _ _), ← associatorIso_inv,
        CellIso.eq_vcomp_inv_iff (hf := Category.comp_id _) (hg := Category.comp_id _)
          (hf' := Category.comp_id _) (hg' := Category.comp_id _)]
      simpa only [associatorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
        Globular.comp_assoc] using (F.mapComp_assoc m.unop n.unop p.unop).symm
    rw [TightOp.unop_globular_comp, TightOp.unop_globular_comp,
      TightOp.unop_globular_whiskerRight, PrelaxDoubleFunctor.tightOp_mapGlobular,
      TightOp.unop_associator, TightOp.unop_globular_comp, TightOp.unop_globular_comp,
      TightOp.unop_globular_whiskerLeft, TightOp.unop_associator]
    -- `h` matches the goal modulo definitional reduction of `tightOp` and `TightOp` operations.
    exact h)
  mapUnit_left m := TightOp.cell_ext (by
    have h : Globular.comp
        (Globular.comp (F.mapGlobular (leftUnitorInv m.unop)) (F.mapComp (looseId _) m.unop))
        (Globular.whiskerRight (F.mapUnit _) (F.mapLoose m.unop)) =
      leftUnitorInv (F.mapLoose m.unop) := by
      rw [Globular.comp_assoc, Globular.comp_def (F.mapGlobular _) _, ← leftUnitorIso_inv m.unop,
        ← PrelaxDoubleFunctor.mapGlobularIso_inv,
        CellIso.inv_vcomp_eq_iff (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hf' := Category.id_comp _) (hg' := Category.id_comp _),
        ← Globular.comp_def, Globular.comp_def _ (leftUnitorInv _), ← leftUnitorIso_inv,
        CellIso.eq_vcomp_inv_iff (hf := Category.comp_id _) (hg := Category.comp_id _)
          (hf' := Category.comp_id _) (hg' := Category.comp_id _)]
      simpa only [leftUnitorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
        Globular.comp_assoc] using F.mapUnit_left m.unop
    rw [TightOp.unop_globular_comp, TightOp.unop_globular_comp,
      TightOp.unop_globular_whiskerRight, PrelaxDoubleFunctor.tightOp_mapGlobular,
      TightOp.unop_leftUnitor]
    -- `h` matches the goal modulo definitional reduction of `tightOp` and `TightOp` operations.
    exact h)
  mapUnit_right m := TightOp.cell_ext (by
    have h : Globular.comp
        (Globular.comp (F.mapGlobular (rightUnitorInv m.unop)) (F.mapComp m.unop (looseId _)))
        (Globular.whiskerLeft (F.mapLoose m.unop) (F.mapUnit _)) =
      rightUnitorInv (F.mapLoose m.unop) := by
      rw [Globular.comp_assoc, Globular.comp_def (F.mapGlobular _) _, ← rightUnitorIso_inv m.unop,
        ← PrelaxDoubleFunctor.mapGlobularIso_inv,
        CellIso.inv_vcomp_eq_iff (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hf' := Category.id_comp _) (hg' := Category.id_comp _),
        ← Globular.comp_def, Globular.comp_def _ (rightUnitorInv _), ← rightUnitorIso_inv,
        CellIso.eq_vcomp_inv_iff (hf := Category.comp_id _) (hg := Category.comp_id _)
          (hf' := Category.comp_id _) (hg' := Category.comp_id _)]
      simpa only [rightUnitorIso_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def,
        Globular.comp_assoc] using F.mapUnit_right m.unop
    rw [TightOp.unop_globular_comp, TightOp.unop_globular_comp,
      TightOp.unop_globular_whiskerLeft, PrelaxDoubleFunctor.tightOp_mapGlobular,
      TightOp.unop_rightUnitor]
    -- `h` matches the goal modulo definitional reduction of `tightOp` and `TightOp` operations.
    exact h)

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
        rw [PrelaxDoubleFunctor.tightOp_mapGlobular]; rfl
      rw [tightOp_mapUnit, comp_mapUnit, LaxDoubleFunctor.comp_mapUnit,
        TightOp.unop_globular_comp, tightOp_mapUnit, tightOp_mapUnit]
      -- `h` matches modulo definitional reduction of `F.tightOp.obj x` and `TightOp.Cell.unop`.
      exact h)))
    (fun m n => heq_of_eq (TightOp.cell_ext (by
      have h : Globular.comp (G.mapGlobular (F.mapComp m.unop n.unop))
            (G.mapComp (F.mapLoose m.unop) (F.mapLoose n.unop)) =
          Globular.comp (G.toPrelaxDoubleFunctor.tightOp.mapGlobular (F.tightOp.mapComp m n)).unop
            (G.mapComp (F.mapLoose m.unop) (F.mapLoose n.unop)) := by
        rw [PrelaxDoubleFunctor.tightOp_mapGlobular]; rfl
      rw [tightOp_mapComp, comp_mapComp, LaxDoubleFunctor.comp_mapComp,
        TightOp.unop_globular_comp, tightOp_mapComp, tightOp_mapComp]
      -- `h` matches modulo definitional reduction of `F.tightOp.mapLoose` and `TightOp.Cell.unop`.
      exact h)))

instance isIsoCell_tightOp_mapUnit (F : OplaxDoubleFunctor D E) (a : Dᵒᵖ)
    [IsIsoCell (F.mapUnit a.unop)] : IsIsoCell (F.tightOp.mapUnit a) :=
  (TightOp.isIsoCell_iff _).mpr (by simpa using inferInstanceAs (IsIsoCell (F.mapUnit a.unop)))

end OplaxDoubleFunctor

end TauCeti
