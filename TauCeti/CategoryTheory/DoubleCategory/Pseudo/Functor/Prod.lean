/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Prod

/-!
# Double functors into products and the diagonal

Given pseudo double categories `D` and `E`, the product `D × E` admits strict projection double
functors `StrictPseudoDoubleFunctor.fst` and `StrictPseudoDoubleFunctor.snd`, and pairing
operations `PrelaxDoubleFunctor.prod'`, `PseudoDoubleFunctor.prod'`, and
`StrictPseudoDoubleFunctor.prod'` into `D × E`. Pairing satisfies the projection, uniqueness,
and precomposition laws, yielding the diagonal `StrictPseudoDoubleFunctor.diag` as
`(id D).prod' (id D)`.

Whenever `PseudoDoubleFunctor (D × D) D` is a subsingleton, the diagonal is a strict isomorphism
of pseudo double categories (`StrictPseudoDoubleFunctor.diagIsoOfSubsingleton`), with inverse
`fst`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Proposition 6.8
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.17).
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-! ### Pairing of prelax double functors -/

namespace PrelaxDoubleFunctor

/-- Pairing of two prelax double functors with a common domain into a product pseudo double
category. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent types.
@[expose] def prod' (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E) :
    PrelaxDoubleFunctor K (D × E) where
  __ := F.toFunctor.prod' G.toFunctor
  mapLoose m := (F.mapLoose m, G.mapLoose m)
  mapCell α := (F.mapCell α, G.mapCell α)
  mapCell_id m := by
    apply PseudoDoubleCategory.Prod.cell_ext
    · simp [PrelaxDoubleFunctor.mapCell_id]
    · simp [PrelaxDoubleFunctor.mapCell_id]
  mapCell_vcomp α β hf hg := by
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp [PrelaxDoubleFunctor.mapCell_vcomp]

@[simp]
theorem prod'_toFunctor (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E) :
    (F.prod' G).toFunctor = F.toFunctor.prod' G.toFunctor := (rfl)

theorem prod'_obj (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E) (a : K) :
    (F.prod' G).obj a = (F.obj a, G.obj a) := (rfl)

@[simp]
theorem prod'_map (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E)
    {a b : K} (f : a ⟶ b) :
    (F.prod' G).map f = (F.map f, G.map f) := (rfl)

@[simp]
theorem prod'_mapLoose (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E)
    {a b : K} (m : Loose a b) :
    (F.prod' G).mapLoose m = (F.mapLoose m, G.mapLoose m) := (rfl)

@[simp]
theorem prod'_mapCell (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E)
    {a b c d : K} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) :
    (F.prod' G).mapCell α = (F.mapCell α, G.mapCell α) := (rfl)

@[simp]
theorem prod'_mapGlobular (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E)
    {a b : K} {m n : Loose a b} (α : Globular m n) :
    (F.prod' G).mapGlobular α = (F.mapGlobular α, G.mapGlobular α) := by
  simp only [PrelaxDoubleFunctor.mapGlobular_def]
  apply PseudoDoubleCategory.Prod.cell_ext
  · rw [PseudoDoubleCategory.Prod.cast_fst]
    exact (Cell.cast_eq_iff_heq _ _ _ _).mpr
      (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm
  · rw [PseudoDoubleCategory.Prod.cast_snd]
    exact (Cell.cast_eq_iff_heq _ _ _ _).mpr
      (Cell.cast_heq (G.mapCell α) (G.map_id a) (G.map_id b)).symm

@[simp]
theorem comp_prod' (H : PrelaxDoubleFunctor L K) (F : PrelaxDoubleFunctor K D)
    (G : PrelaxDoubleFunctor K E) :
    H.comp (F.prod' G) = (H.comp F).prod' (H.comp G) :=
  PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end PrelaxDoubleFunctor

/-! ### Projection strict double functors -/

namespace StrictPseudoDoubleFunctor

variable (D E) in
/-- First projection strict pseudo double functor from `D × E`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent types.
@[expose] def fst : StrictPseudoDoubleFunctor (D × E) D where
  toFunctor := CategoryTheory.Prod.fst D E
  mapLoose m := m.1
  mapCell α := α.1
  mapCell_id _ := (Cell.cast_rfl _).symm
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := by simp
  mapComp_naturality _ _ := by simp
  mapComp_assoc _ _ _ := by
    simp [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left _ := by
    simp [Globular.comp_def, Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right _ := by
    simp [Globular.comp_def, Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

variable (D E) in
/-- Second projection strict pseudo double functor from `D × E`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent types.
@[expose] def snd : StrictPseudoDoubleFunctor (D × E) E where
  toFunctor := CategoryTheory.Prod.snd D E
  mapLoose m := m.2
  mapCell α := α.2
  mapCell_id _ := (Cell.cast_rfl _).symm
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := by simp
  mapComp_naturality _ _ := by simp
  mapComp_assoc _ _ _ := by
    simp [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left _ := by
    simp [Globular.comp_def, Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right _ := by
    simp [Globular.comp_def, Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem fst_toFunctor :
    (fst D E).toFunctor = CategoryTheory.Prod.fst D E := (rfl)

theorem fst_obj (a : D × E) : (fst D E).obj a = a.1 := (rfl)

@[simp]
theorem fst_map {a b : D × E} (f : a ⟶ b) : (fst D E).map f = f.1 := (rfl)

@[simp]
theorem fst_mapLoose {a b : D × E} (m : Loose a b) : (fst D E).mapLoose m = m.1 := (rfl)

@[simp]
theorem fst_mapCell {a b c d : D × E} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (fst D E).mapCell α = α.1 := (rfl)

@[simp]
theorem fst_mapGlobular {a b : D × E} {m n : Loose a b} (α : Globular m n) :
    (fst D E).mapGlobular α = α.1 := by
  rw [PrelaxDoubleFunctor.mapGlobular_def, fst_mapCell]
  exact (Cell.cast_eq_iff_heq _ _ _ _).mpr HEq.rfl

@[simp]
theorem fst_mapUnit (a : D × E) : (fst D E).mapUnit a = CellIso.refl (looseId a.1) := (rfl)

@[simp]
theorem fst_mapComp {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (fst D E).mapComp m n = CellIso.refl (m.1 ⊙ n.1) := (rfl)

@[simp]
theorem snd_toFunctor :
    (snd D E).toFunctor = CategoryTheory.Prod.snd D E := (rfl)

theorem snd_obj (a : D × E) : (snd D E).obj a = a.2 := (rfl)

@[simp]
theorem snd_map {a b : D × E} (f : a ⟶ b) : (snd D E).map f = f.2 := (rfl)

@[simp]
theorem snd_mapLoose {a b : D × E} (m : Loose a b) : (snd D E).mapLoose m = m.2 := (rfl)

@[simp]
theorem snd_mapCell {a b c d : D × E} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (snd D E).mapCell α = α.2 := (rfl)

@[simp]
theorem snd_mapGlobular {a b : D × E} {m n : Loose a b} (α : Globular m n) :
    (snd D E).mapGlobular α = α.2 := by
  rw [PrelaxDoubleFunctor.mapGlobular_def, snd_mapCell]
  exact (Cell.cast_eq_iff_heq _ _ _ _).mpr HEq.rfl

@[simp]
theorem snd_mapUnit (a : D × E) : (snd D E).mapUnit a = CellIso.refl (looseId a.2) := (rfl)

@[simp]
theorem snd_mapComp {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (snd D E).mapComp m n = CellIso.refl (m.2 ⊙ n.2) := (rfl)

end StrictPseudoDoubleFunctor

/-! ### Pairing of pseudo double functors -/

namespace PseudoDoubleFunctor

/-- Pairing of two pseudo double functors with a common domain into a product pseudo double
category. -/
-- Exposed so `toPrelaxDoubleFunctor` and the comparison components reduce in dependent types.
@[expose] def prod' (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) :
    PseudoDoubleFunctor K (D × E) where
  __ := F.toPrelaxDoubleFunctor.prod' G.toPrelaxDoubleFunctor
  mapUnit a :=
    { hom := ((F.mapUnit a).hom, (G.mapUnit a).hom)
      inv := ((F.mapUnit a).inv, (G.mapUnit a).inv)
      hom_inv_id := Prod.ext (F.mapUnit a).hom_inv_id (G.mapUnit a).hom_inv_id
      inv_hom_id := Prod.ext (F.mapUnit a).inv_hom_id (G.mapUnit a).inv_hom_id }
  mapComp m n :=
    { hom := ((F.mapComp m n).hom, (G.mapComp m n).hom)
      inv := ((F.mapComp m n).inv, (G.mapComp m n).inv)
      hom_inv_id := Prod.ext (F.mapComp m n).hom_inv_id (G.mapComp m n).hom_inv_id
      inv_hom_id := Prod.ext (F.mapComp m n).inv_hom_id (G.mapComp m n).inv_hom_id }
  mapUnit_naturality f :=
    PseudoDoubleCategory.Prod.cell_ext (F.mapUnit_naturality f) (G.mapUnit_naturality f)
  mapComp_naturality α β :=
    PseudoDoubleCategory.Prod.cell_ext (F.mapComp_naturality α β) (G.mapComp_naturality α β)
  -- Reduce the already-defined prelax pairing only to identify dependent cell boundaries;
  -- the coherence equations themselves come from the component pseudo double functors.
  mapComp_assoc m n p := by
    simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def]
    apply PseudoDoubleCategory.Prod.cell_ext
    · simp only [PseudoDoubleCategory.Prod.vcomp_fst, PseudoDoubleCategory.Prod.hcomp_fst,
        PseudoDoubleCategory.Prod.cellId_fst, PseudoDoubleCategory.Prod.associator_fst]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def] using
        F.mapComp_assoc m n p
    · simp only [PseudoDoubleCategory.Prod.vcomp_snd, PseudoDoubleCategory.Prod.hcomp_snd,
        PseudoDoubleCategory.Prod.cellId_snd, PseudoDoubleCategory.Prod.associator_snd]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def] using
        G.mapComp_assoc m n p
  mapUnit_left m := by
    simp only [Globular.comp_def, Globular.whiskerRight_def]
    apply PseudoDoubleCategory.Prod.cell_ext
    · simp only [PseudoDoubleCategory.Prod.vcomp_fst, PseudoDoubleCategory.Prod.hcomp_fst,
        PseudoDoubleCategory.Prod.cellId_fst, PseudoDoubleCategory.Prod.leftUnitor_fst]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerRight_def] using F.mapUnit_left m
    · simp only [PseudoDoubleCategory.Prod.vcomp_snd, PseudoDoubleCategory.Prod.hcomp_snd,
        PseudoDoubleCategory.Prod.cellId_snd, PseudoDoubleCategory.Prod.leftUnitor_snd]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerRight_def] using G.mapUnit_left m
  mapUnit_right m := by
    simp only [Globular.comp_def, Globular.whiskerLeft_def]
    apply PseudoDoubleCategory.Prod.cell_ext
    · simp only [PseudoDoubleCategory.Prod.vcomp_fst, PseudoDoubleCategory.Prod.hcomp_fst,
        PseudoDoubleCategory.Prod.cellId_fst, PseudoDoubleCategory.Prod.rightUnitor_fst]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerLeft_def] using F.mapUnit_right m
    · simp only [PseudoDoubleCategory.Prod.vcomp_snd, PseudoDoubleCategory.Prod.hcomp_snd,
        PseudoDoubleCategory.Prod.cellId_snd, PseudoDoubleCategory.Prod.rightUnitor_snd]
      rw [PrelaxDoubleFunctor.prod'_mapGlobular]
      dsimp only [PrelaxDoubleFunctor.prod']
      simpa only [Globular.comp_def, Globular.whiskerLeft_def] using G.mapUnit_right m

@[simp]
theorem prod'_toPrelaxDoubleFunctor (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) :
    (F.prod' G).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.prod' G.toPrelaxDoubleFunctor :=
  (rfl)

theorem prod'_obj (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) (a : K) :
    (F.prod' G).obj a = (F.obj a, G.obj a) := (rfl)

@[simp]
theorem prod'_map (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E)
    {a b : K} (f : a ⟶ b) :
    (F.prod' G).map f = (F.map f, G.map f) := (rfl)

@[simp]
theorem prod'_mapLoose (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E)
    {a b : K} (m : Loose a b) :
    (F.prod' G).mapLoose m = (F.mapLoose m, G.mapLoose m) := (rfl)

@[simp]
theorem prod'_mapCell (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E)
    {a b c d : K} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) :
    (F.prod' G).mapCell α = (F.mapCell α, G.mapCell α) := (rfl)

@[simp]
theorem prod'_mapUnit_hom (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) (a : K) :
    ((F.prod' G).mapUnit a).hom = ((F.mapUnit a).hom, (G.mapUnit a).hom) := (rfl)

@[simp]
theorem prod'_mapUnit_inv (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) (a : K) :
    ((F.prod' G).mapUnit a).inv = ((F.mapUnit a).inv, (G.mapUnit a).inv) := (rfl)

@[simp]
theorem prod'_mapComp_hom (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E)
    {a b c : K} (m : Loose a b) (n : Loose b c) :
    ((F.prod' G).mapComp m n).hom = ((F.mapComp m n).hom, (G.mapComp m n).hom) := (rfl)

@[simp]
theorem prod'_mapComp_inv (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E)
    {a b c : K} (m : Loose a b) (n : Loose b c) :
    ((F.prod' G).mapComp m n).inv = ((F.mapComp m n).inv, (G.mapComp m n).inv) := (rfl)

/-- The forward unit comparison of a composite with `fst` is the
first component. -/
@[simp↓]
theorem comp_fst_mapUnit_hom (H : PseudoDoubleFunctor K (D × E))
    (a : K) :
    ((H.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor).mapUnit a).hom =
      (H.mapUnit a).hom.1 := by
  rw [comp_mapUnit, CellIso.trans_hom, StrictPseudoDoubleFunctor.fst_mapUnit,
    CellIso.refl_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
    StrictPseudoDoubleFunctor.fst_mapGlobular]
  exact PseudoDoubleCategory.id_vcomp _

/-- The forward composition comparison of a composite with `fst` is the
first component. -/
@[simp↓]
theorem comp_fst_mapComp_hom (H : PseudoDoubleFunctor K (D × E))
    {a b c : K} (m : Loose a b) (n : Loose b c) :
    ((H.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor).mapComp m n).hom =
      (H.mapComp m n).hom.1 := by
  rw [comp_mapComp, CellIso.trans_hom, StrictPseudoDoubleFunctor.fst_mapComp,
    CellIso.refl_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
    StrictPseudoDoubleFunctor.fst_mapGlobular]
  exact PseudoDoubleCategory.id_vcomp _

/-- The forward unit comparison of a composite with `snd` is the
second component. -/
@[simp↓]
theorem comp_snd_mapUnit_hom (H : PseudoDoubleFunctor K (D × E))
    (a : K) :
    ((H.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor).mapUnit a).hom =
      (H.mapUnit a).hom.2 := by
  rw [comp_mapUnit, CellIso.trans_hom, StrictPseudoDoubleFunctor.snd_mapUnit,
    CellIso.refl_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
    StrictPseudoDoubleFunctor.snd_mapGlobular]
  exact PseudoDoubleCategory.id_vcomp _

/-- The forward composition comparison of a composite with `snd` is the
second component. -/
@[simp↓]
theorem comp_snd_mapComp_hom (H : PseudoDoubleFunctor K (D × E))
    {a b c : K} (m : Loose a b) (n : Loose b c) :
    ((H.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor).mapComp m n).hom =
      (H.mapComp m n).hom.2 := by
  rw [comp_mapComp, CellIso.trans_hom, StrictPseudoDoubleFunctor.snd_mapComp,
    CellIso.refl_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
    StrictPseudoDoubleFunctor.snd_mapGlobular]
  exact PseudoDoubleCategory.id_vcomp _

@[simp]
theorem prod'_comp_fst (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) :
    (F.prod' G).comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor = F := by
  refine PseudoDoubleFunctor.hext rfl (fun a ↦ heq_of_eq ?_) (fun m n ↦ heq_of_eq ?_)
  · apply CellIso.ext_hom
    rw [comp_fst_mapUnit_hom, prod'_mapUnit_hom]
  · apply CellIso.ext_hom
    rw [comp_fst_mapComp_hom, prod'_mapComp_hom]

@[simp]
theorem prod'_comp_snd (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) :
    (F.prod' G).comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor = G := by
  refine PseudoDoubleFunctor.hext rfl (fun a ↦ heq_of_eq ?_) (fun m n ↦ heq_of_eq ?_)
  · apply CellIso.ext_hom
    rw [comp_snd_mapUnit_hom, prod'_mapUnit_hom]
  · apply CellIso.ext_hom
    rw [comp_snd_mapComp_hom, prod'_mapComp_hom]

@[simp]
theorem prod'_comp_fst_snd (H : PseudoDoubleFunctor K (D × E)) :
    (H.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor).prod'
        (H.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) = H := by
  refine PseudoDoubleFunctor.hext
    (PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun a ↦ heq_of_eq ?_) (fun m n ↦ heq_of_eq ?_)
  · apply CellIso.ext_hom
    rw [prod'_mapUnit_hom]
    exact Prod.ext (comp_fst_mapUnit_hom H a) (comp_snd_mapUnit_hom H a)
  · apply CellIso.ext_hom
    rw [prod'_mapComp_hom]
    exact Prod.ext (comp_fst_mapComp_hom H m n) (comp_snd_mapComp_hom H m n)

@[simp]
theorem comp_prod' (H : PseudoDoubleFunctor L K) (F : PseudoDoubleFunctor K D)
    (G : PseudoDoubleFunctor K E) :
    H.comp (F.prod' G) = (H.comp F).prod' (H.comp G) := by
  refine PseudoDoubleFunctor.hext (PrelaxDoubleFunctor.comp_prod' _ _ _)
    (fun a ↦ heq_of_eq ?_) (fun m n ↦ heq_of_eq ?_)
  · apply CellIso.ext_hom
    rw [comp_mapUnit, CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
    have hg : (F.prod' G).mapGlobular (H.mapUnit a).hom =
        (F.mapGlobular (H.mapUnit a).hom, G.mapGlobular (H.mapUnit a).hom) :=
      PrelaxDoubleFunctor.prod'_mapGlobular F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor _
    apply PseudoDoubleCategory.Prod.cell_ext
    · rw [PseudoDoubleCategory.Prod.vcomp_fst, congrArg Prod.fst hg, prod'_mapUnit_hom,
        prod'_mapUnit_hom, comp_mapUnit H F, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      -- Both sides now differ only by projecting a pair of comparison cells.
      rfl
    · rw [PseudoDoubleCategory.Prod.vcomp_snd, congrArg Prod.snd hg, prod'_mapUnit_hom,
        prod'_mapUnit_hom, comp_mapUnit H G, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      -- Both sides now differ only by projecting a pair of comparison cells.
      rfl
  · apply CellIso.ext_hom
    rw [comp_mapComp, CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
    have hg : (F.prod' G).mapGlobular (H.mapComp m n).hom =
        (F.mapGlobular (H.mapComp m n).hom, G.mapGlobular (H.mapComp m n).hom) :=
      PrelaxDoubleFunctor.prod'_mapGlobular F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor _
    apply PseudoDoubleCategory.Prod.cell_ext
    · rw [PseudoDoubleCategory.Prod.vcomp_fst, congrArg Prod.fst hg, prod'_mapComp_hom,
        prod'_mapComp_hom, comp_mapComp H F, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      -- Both sides now differ only by projecting a pair of comparison cells.
      rfl
    · rw [PseudoDoubleCategory.Prod.vcomp_snd, congrArg Prod.snd hg, prod'_mapComp_hom,
        prod'_mapComp_hom, comp_mapComp H G, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      -- Both sides now differ only by projecting a pair of comparison cells.
      rfl

/-- Two pseudo double functors into `D × E` agree if their composites with `fst` and `snd`
agree. -/
theorem prod_ext {H₁ H₂ : PseudoDoubleFunctor K (D × E)}
    (h₁ : H₁.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor =
      H₂.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor)
    (h₂ : H₁.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor =
      H₂.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) :
    H₁ = H₂ := by
  calc
    H₁ = (H₁.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor).prod'
          (H₁.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) :=
        (prod'_comp_fst_snd H₁).symm
    _ = (H₂.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor).prod'
          (H₂.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) := by
        rw [h₁, h₂]
    _ = H₂ := prod'_comp_fst_snd H₂

end PseudoDoubleFunctor

/-! ### Pairing and diagonal for strict double functors -/

namespace StrictPseudoDoubleFunctor

/-- Pairing of two strict pseudo double functors with a common domain into a product pseudo
double category. -/
-- Exposed so `toPseudoDoubleFunctor` reduces in dependent types.
@[expose] def prod' (F : StrictPseudoDoubleFunctor K D) (G : StrictPseudoDoubleFunctor K E) :
    StrictPseudoDoubleFunctor K (D × E) where
  __ := F.toPseudoDoubleFunctor.prod' G.toPseudoDoubleFunctor
  mapLoose_id a := Prod.ext (F.mapLoose_id a) (G.mapLoose_id a)
  mapLoose_comp m n := Prod.ext (F.mapLoose_comp m n) (G.mapLoose_comp m n)
  mapUnit_eq_eqToIso a := by
    apply CellIso.ext_hom
    have h₁ : (F.mapUnit a).hom = (GlobularIso.eqToIso (F.mapLoose_id a).symm).hom :=
      congrArg CellIso.hom (F.mapUnit_eq_eqToIso a)
    have h₂ : (G.mapUnit a).hom = (GlobularIso.eqToIso (G.mapLoose_id a).symm).hom :=
      congrArg CellIso.hom (G.mapUnit_eq_eqToIso a)
    rw [PseudoDoubleFunctor.prod'_mapUnit_hom, h₁, h₂]
    exact (PseudoDoubleCategory.Prod.eqToIso_prod_hom
      (a := (F.obj a, G.obj a)) (b := (F.obj a, G.obj a))
      (F.mapLoose_id a).symm (G.mapLoose_id a).symm).symm
  mapComp_eq_eqToIso {a _ c} m n := by
    apply CellIso.ext_hom
    have h₁ : (F.mapComp m n).hom = (GlobularIso.eqToIso (F.mapLoose_comp m n).symm).hom :=
      congrArg CellIso.hom (F.mapComp_eq_eqToIso m n)
    have h₂ : (G.mapComp m n).hom = (GlobularIso.eqToIso (G.mapLoose_comp m n).symm).hom :=
      congrArg CellIso.hom (G.mapComp_eq_eqToIso m n)
    rw [PseudoDoubleFunctor.prod'_mapComp_hom, h₁, h₂]
    exact (PseudoDoubleCategory.Prod.eqToIso_prod_hom
      (a := (F.obj a, G.obj a)) (b := (F.obj c, G.obj c))
      (F.mapLoose_comp m n).symm (G.mapLoose_comp m n).symm).symm

@[simp]
theorem prod'_toPseudoDoubleFunctor (F : StrictPseudoDoubleFunctor K D)
    (G : StrictPseudoDoubleFunctor K E) :
    (F.prod' G).toPseudoDoubleFunctor = F.toPseudoDoubleFunctor.prod' G.toPseudoDoubleFunctor :=
  (rfl)

@[simp]
theorem prod'_comp_fst (F : StrictPseudoDoubleFunctor K D) (G : StrictPseudoDoubleFunctor K E) :
    (F.prod' G).comp (fst D E) = F :=
  ext_toPseudo (by simp)

@[simp]
theorem prod'_comp_snd (F : StrictPseudoDoubleFunctor K D) (G : StrictPseudoDoubleFunctor K E) :
    (F.prod' G).comp (snd D E) = G :=
  ext_toPseudo (by simp)

@[simp]
theorem prod'_comp_fst_snd (H : StrictPseudoDoubleFunctor K (D × E)) :
    (H.comp (fst D E)).prod' (H.comp (snd D E)) = H :=
  ext_toPseudo (by simp)

@[simp]
theorem comp_prod' (H : StrictPseudoDoubleFunctor L K) (F : StrictPseudoDoubleFunctor K D)
    (G : StrictPseudoDoubleFunctor K E) :
    H.comp (F.prod' G) = (H.comp F).prod' (H.comp G) :=
  ext_toPseudo (by simp)

/-- Two strict pseudo double functors into `D × E` agree if their composites with `fst` and `snd`
agree. -/
theorem prod_ext {H₁ H₂ : StrictPseudoDoubleFunctor K (D × E)}
    (h₁ : H₁.comp (fst D E) = H₂.comp (fst D E))
    (h₂ : H₁.comp (snd D E) = H₂.comp (snd D E)) :
    H₁ = H₂ :=
  ext_toPseudo (PseudoDoubleFunctor.prod_ext
    (by simpa using congrArg toPseudoDoubleFunctor h₁)
    (by simpa using congrArg toPseudoDoubleFunctor h₂))

variable (D) in
/-- The diagonal strict pseudo double functor `D ⥤ D × D`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in dependent types.
@[expose] def diag : StrictPseudoDoubleFunctor D (D × D) where
  toFunctor := Functor.diag D
  mapLoose m := (m, m)
  mapCell α := (α, α)
  mapCell_id _ := by
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := by
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp
  mapComp_naturality _ _ := by
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp
  mapComp_assoc _ _ _ := by
    simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp [PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left _ := by
    simp only [Globular.comp_def, Globular.whiskerRight_def]
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp [PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right _ := by
    simp only [Globular.comp_def, Globular.whiskerLeft_def]
    apply PseudoDoubleCategory.Prod.cell_ext <;> simp [PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem diag_comp_fst : (diag D).comp (fst D D) = id D :=
  comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem diag_comp_snd : (diag D).comp (snd D D) = id D :=
  comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

theorem diag_eq_prod' : diag D = (id D).prod' (id D) :=
  prod_ext (by simp) (by simp)

@[simp]
theorem diag_toPseudoDoubleFunctor :
    (diag D).toPseudoDoubleFunctor =
      (PseudoDoubleFunctor.id D).prod' (PseudoDoubleFunctor.id D) := by
  rw [diag_eq_prod', prod'_toPseudoDoubleFunctor, id_toPseudoDoubleFunctor]

theorem diag_toFunctor : (diag D).toFunctor = Functor.diag D := (rfl)

theorem diag_obj (a : D) : (diag D).obj a = (a, a) := (rfl)

@[simp]
theorem diag_map {a b : D} (f : a ⟶ b) : (diag D).map f = (f, f) := (rfl)

@[simp]
theorem diag_mapLoose {a b : D} (m : Loose a b) : (diag D).mapLoose m = (m, m) := (rfl)

@[simp]
theorem diag_mapCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) :
    (diag D).mapCell α = (α, α) := (rfl)

@[simp]
theorem comp_diag (F : StrictPseudoDoubleFunctor K D) :
    F.comp (diag D) = F.prod' F := by
  rw [diag_eq_prod', comp_prod', comp_id]

end StrictPseudoDoubleFunctor

theorem PseudoDoubleFunctor.comp_diag (F : PseudoDoubleFunctor K D) :
    F.comp (StrictPseudoDoubleFunctor.diag D).toPseudoDoubleFunctor = F.prod' F := by
  rw [StrictPseudoDoubleFunctor.diag_toPseudoDoubleFunctor, comp_prod', comp_id]

/-! ### The diagonal of a subsingleton-hom pseudo double category -/

namespace StrictPseudoDoubleFunctor

variable (D) in
/-- If `PseudoDoubleFunctor (D × D) D` is a subsingleton (for example when `D` is terminal),
the diagonal `D ⥤ D × D` is a strict pseudo double isomorphism with inverse `fst`. -/
-- Exposed so `hom` and `inv` reduce definitionally in equivalence and adjunction types.
@[expose] def diagIsoOfSubsingleton [Subsingleton (PseudoDoubleFunctor (D × D) D)] :
    PseudoDoubleIso D (D × D) where
  hom := diag D
  inv := fst D D
  hom_inv_id := diag_comp_fst
  inv_hom_id := by
    apply prod_ext
    · rw [comp_assoc, diag_comp_fst, comp_id, id_comp]
    · apply ext_toPseudo
      exact Subsingleton.elim _ _

@[simp]
theorem diagIsoOfSubsingleton_hom [Subsingleton (PseudoDoubleFunctor (D × D) D)] :
    (diagIsoOfSubsingleton D).hom = diag D := (rfl)

@[simp]
theorem diagIsoOfSubsingleton_inv [Subsingleton (PseudoDoubleFunctor (D × D) D)] :
    (diagIsoOfSubsingleton D).inv = fst D D := (rfl)

end StrictPseudoDoubleFunctor

end

end TauCeti
