/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by normal double functors

Normal lax and normal oplax double functors preserve companions and conjoints of tight arrows:
given a companion `C` of `f : a ⟶ b` and a normal lax double functor `F`, the loose arrow
`F.mapLoose C.loose` carries a companion `F.mapCompanion C` of `F.map f` whose unit and counit
are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with `F.mapUnit` and
`(F.mapUnitIso b).inv`. Dually, a normal oplax double functor produces `F.mapCompanion C` using
`(F.mapUnitIso a).inv` and `F.mapUnit b`, and similarly for conjoints.

On a pseudo double functor, both constructions agree, and in all cases preservation commutes with
canonical comparisons `uniqueUpToIso`, tight frame casts, identities, and composition of functors.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`: preservation
  of companions and conjoints by normal lax double functors, compatible with `uniqueUpToIso`,
  identity, composition, and `cast`.
* `TauCeti.OplaxDoubleFunctor.mapCompanion` and `TauCeti.OplaxDoubleFunctor.mapConjoint`: dual
  preservation by normal oplax double functors.
* `TauCeti.PseudoDoubleFunctor.toLax_mapCompanion_eq_toOplax` and
  `TauCeti.PseudoDoubleFunctor.toLax_mapConjoint_eq_toOplax`: agreement of the lax and oplax
  constructions on pseudo double functors.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (discussion following Example 6.4).
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section SharedHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem hcomp_vcomp_vcomp_three {a b c a'' b'' c'' : D}
    {m : Loose a b} {m' : Loose b c} {p : Loose a b} {p' : Loose b'' c''}
    {n : Loose a'' b''} {n' : Loose b'' c''}
    {f f₀ : a ⟶ a''} {g : b ⟶ b''} {h h₀ : c ⟶ c''}
    (u : Globular m p) (α : Cell p n f₀ g) (β : Cell m' p' g h₀) (v : Globular p' n')
    (hf : 𝟙 a ≫ f₀ = f) (hh : h₀ ≫ 𝟙 c'' = h) :
    hcomp (vcomp u α hf (Category.id_comp g))
        (vcomp β v (Category.comp_id g) hh) =
      vcomp (Globular.whiskerRight u m')
        (vcomp (hcomp α β) (Globular.whiskerLeft n v)
          (Category.comp_id f₀) hh)
        hf (Category.id_comp h) := by
  have hcalc :
      hcomp (vcomp u α hf (Category.id_comp g)) (vcomp β v (Category.comp_id g) hh) =
        vcomp (hcomp u (cellId m'))
          (vcomp (hcomp α β) (hcomp (cellId n) v) (Category.comp_id f₀) hh)
          hf (Category.id_comp h) := by
    calc
      hcomp (vcomp u α hf (Category.id_comp g)) (vcomp β v (Category.comp_id g) hh)
        = hcomp (vcomp u α hf (Category.id_comp g))
            (vcomp (cellId m') (vcomp β v (Category.comp_id g) hh)
              (Category.id_comp g) (Category.id_comp h)) := by
            rw [PseudoDoubleCategory.id_vcomp]
      _ = vcomp (hcomp u (cellId m'))
            (hcomp α (vcomp β v (Category.comp_id g) hh)) hf (Category.id_comp h) :=
            PseudoDoubleCategory.interchange u α (cellId m') (vcomp β v (Category.comp_id g) hh)
              hf (Category.id_comp g) (Category.id_comp h)
      _ = vcomp (hcomp u (cellId m'))
            (vcomp (hcomp α β) (hcomp (cellId n) v) (Category.comp_id f₀) hh)
            hf (Category.id_comp h) := by
            rw [← PseudoDoubleCategory.interchange α (cellId n) β v
              (Category.comp_id f₀) (Category.comp_id g) hh, PseudoDoubleCategory.vcomp_id]
  simpa only [← Globular.whiskerLeft_def, ← Globular.whiskerRight_def] using hcalc
private theorem hcomp_vcomp_vcomp_three_symm {a b c a'' b'' c'' : D}
    {m : Loose a b} {m' : Loose b c} {p : Loose a'' b''} {p' : Loose b c}
    {n : Loose a'' b''} {n' : Loose b'' c''}
    {f f₀ : a ⟶ a''} {g : b ⟶ b''} {h h₀ : c ⟶ c''}
    (α : Cell m p f₀ g) (u : Globular p n) (v : Globular m' p') (β : Cell p' n' g h₀)
    (hf : f₀ ≫ 𝟙 a'' = f) (hh : 𝟙 c ≫ h₀ = h) :
    hcomp (vcomp α u hf (Category.comp_id g))
        (vcomp v β (Category.id_comp g) hh) =
      vcomp (Globular.whiskerLeft m v)
        (vcomp (hcomp α β) (Globular.whiskerRight u n')
          hf (Category.comp_id h₀))
        (Category.id_comp f) hh := by
  have hcalc :
      hcomp (vcomp α u hf (Category.comp_id g)) (vcomp v β (Category.id_comp g) hh) =
        vcomp (hcomp (cellId m) v)
          (vcomp (hcomp α β) (hcomp u (cellId n')) hf (Category.comp_id h₀))
          (Category.id_comp f) hh := by
    calc
      hcomp (vcomp α u hf (Category.comp_id g)) (vcomp v β (Category.id_comp g) hh)
        = hcomp (vcomp (cellId m) (vcomp α u hf (Category.comp_id g))
              (Category.id_comp f) (Category.id_comp g))
            (vcomp v β (Category.id_comp g) hh) := by
            rw [PseudoDoubleCategory.id_vcomp]
      _ = vcomp (hcomp (cellId m) v)
            (hcomp (vcomp α u hf (Category.comp_id g)) β) (Category.id_comp f) hh :=
            PseudoDoubleCategory.interchange (cellId m) (vcomp α u hf (Category.comp_id g)) v β
              (Category.id_comp f) (Category.id_comp g) hh
      _ = vcomp (hcomp (cellId m) v)
            (vcomp (hcomp α β) (hcomp u (cellId n')) hf (Category.comp_id h₀))
            (Category.id_comp f) hh := by
            rw [← PseudoDoubleCategory.interchange α u β (cellId n')
              hf (Category.comp_id g) (Category.comp_id h₀), PseudoDoubleCategory.vcomp_id]
  simpa only [← Globular.whiskerRight_def, ← Globular.whiskerLeft_def] using hcalc
end SharedHelpers

namespace LaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapUnit_left_rearranged (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
          (F.mapComp (looseId a) m)) =
      F.mapGlobular (leftUnitorInv m) := by
  have h := congrArg (fun x => Globular.comp (leftUnitorInv (F.mapLoose m))
      (Globular.comp x (F.mapGlobular (leftUnitorInv m)))) (F.mapUnit_left m)
  have hlinv : Globular.comp (leftUnitorInv (F.mapLoose m)) (leftUnitor (F.mapLoose m)) =
      Globular.id (F.mapLoose m) := by rw [Globular.comp_def, leftUnitorInv_vcomp, Globular.id_def]
  have hminv : Globular.comp (F.mapGlobular (leftUnitor m)) (F.mapGlobular (leftUnitorInv m)) =
      Globular.id (F.mapLoose (looseId a ⊙ m)) := by
    rw [← F.mapGlobular_comp, Globular.comp_def, leftUnitor_vcomp_inv,
      PrelaxDoubleFunctor.mapGlobular_cellId, Globular.id_def]
  conv_rhs at h => rw [← Globular.comp_assoc, hlinv, Globular.id_comp]
  simpa only [Globular.comp_assoc, hminv, Globular.comp_id] using h

private theorem mapUnit_right_rearranged (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv)
        (rightUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp m (looseId b)) (F.mapGlobular (rightUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv))
    (F.mapUnit_right m)
  have hinv : Globular.comp (F.mapUnitIso b).inv (F.mapUnit b) = Globular.id _ := by
    rw [← F.mapUnitIso_hom b, Globular.comp_def, (F.mapUnitIso b).inv_hom_id, Globular.id_def]
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.whiskerLeft_comp,
    hinv, Globular.whiskerLeft_id, Globular.id_comp] at h
  exact h.symm

private theorem mapUnit_right_rearranged' (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (F.mapComp m (looseId b))) =
      F.mapGlobular (rightUnitorInv m) := by
  have h := congrArg (fun x => Globular.comp (rightUnitorInv (F.mapLoose m))
      (Globular.comp x (F.mapGlobular (rightUnitorInv m)))) (F.mapUnit_right m)
  have hrinv : Globular.comp (rightUnitorInv (F.mapLoose m)) (rightUnitor (F.mapLoose m)) =
      Globular.id (F.mapLoose m) := by rw [Globular.comp_def, rightUnitorInv_vcomp, Globular.id_def]
  have hminv : Globular.comp (F.mapGlobular (rightUnitor m)) (F.mapGlobular (rightUnitorInv m)) =
      Globular.id (F.mapLoose (m ⊙ looseId b)) := by
    rw [← F.mapGlobular_comp, Globular.comp_def, rightUnitor_vcomp_inv,
      PrelaxDoubleFunctor.mapGlobular_cellId, Globular.id_def]
  conv_rhs at h => rw [← Globular.comp_assoc, hrinv, Globular.id_comp]
  simpa only [Globular.comp_assoc, hminv, Globular.comp_id] using h

private theorem mapUnit_left_rearranged' (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m))
        (leftUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp (looseId a) m) (F.mapGlobular (leftUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)))
    (F.mapUnit_left m)
  have hinv : Globular.comp (F.mapUnitIso a).inv (F.mapUnit a) = Globular.id _ := by
    rw [← F.mapUnitIso_hom a, Globular.comp_def, (F.mapUnitIso a).inv_hom_id, Globular.id_def]
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.comp_whiskerRight,
    hinv, Globular.id_whiskerRight, Globular.id_comp] at h
  exact h.symm

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit)
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv _ _)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg₂₃ := Category.comp_id (F.map f)) (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnitIso b).inv
      (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (F.map_id b))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg' := Category.comp_id _),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _) (hf₂₃ := Category.comp_id _)
      (hg₂₃ := Category.comp_id _) (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b) (F.mapUnitIso b).inv
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    ← F.mapUnitIso_hom b, CellIso.hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapCompanion_hcomp_unit_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have hrmap :
      vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso b).inv)
        (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
        Globular.comp (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose)) :=
    (Globular.comp_def _ _).symm.trans (mapUnit_right_rearranged F C.loose)
  rw [hcomp_vcomp_vcomp_three]
  conv_lhs =>
    pattern vcomp (vcomp _ _) (rightUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _)]
  conv_lhs =>
    pattern vcomp (vcomp _ _) (rightUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.comp_id _)
        (hg₂₃ := Category.id_comp _)]
  conv_lhs =>
    pattern vcomp (vcomp (hcomp _ _) _) (rightUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _),
      hrmap, Globular.comp_def,
      ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.comp_id _)
        (hg₁₂ := Category.comp_id _)]
  rw [F.mapComp_naturality C.unit C.counit, F.mapCell_globular (hcomp C.unit C.counit),
    PseudoDoubleCategory.vcomp_cast_right]
  conv_lhs =>
    pattern vcomp (vcomp (F.mapComp (looseId a) C.loose) _) (F.mapGlobular (rightUnitor _)) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _),
      ← Globular.comp_def (F.mapGlobular (hcomp C.unit C.counit)), ← F.mapGlobular_comp]
  rw [← PseudoDoubleCategory.vcomp_assoc ((F.mapUnit a).whiskerRight (F.mapLoose C.loose))
      (F.mapComp (looseId a) C.loose) _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose C.loose)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← Globular.comp_def (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose)),
    ← Globular.comp_def (leftUnitorInv (F.mapLoose C.loose)),
    mapUnit_left_rearranged F C.loose, ← Globular.comp_def (F.mapGlobular (leftUnitorInv C.loose)),
    ← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal lax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp] theorem mapCompanion_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnit a) (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapCompanion_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

@[simp] theorem mapCompanion_id_eq {a b : D} {f : a ⟶ b} (C : Companion f) :
    (LaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl ?_
  rw [mapCompanion_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp C.unit)

theorem mapCompanion_comp_eq (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl ?_
  rw [mapCompanion_unit, mapCompanion_unit, mapCompanion_unit]
  have h1 := PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
    (heq_of_eq (comp_mapUnit F G a)) HEq.rfl ((Category.id_comp _).trans ((F.comp G).map_id a))
    (Category.id_comp _)
    ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))))
    (Category.id_comp _) (α₁ := (F.comp G).mapUnit a) (β₁ := (F.comp G).mapCell C.unit)
    (α₂ := Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
    (β₂ := G.mapCell (F.mapCell C.unit))
  have h2 : vcomp (Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
      (G.mapCell (F.mapCell C.unit))
      ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))))
      (Category.id_comp _) ≍
      vcomp (G.mapUnit (F.obj a))
        (G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)))
        ((Category.id_comp _).trans (G.map_id (F.obj a))) (Category.id_comp _) := by
    rw [Globular.comp_def, PseudoDoubleCategory.globular_vcomp_vcomp]
    have hm : vcomp (G.mapGlobular (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
        (Category.id_comp _) (Category.id_comp _) =
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) (Category.id_comp _)) :=
      PrelaxDoubleFunctor.mapGlobular_vcomp G.toPrelaxDoubleFunctor (F.mapUnit a) (F.mapCell C.unit)
    have hm' :
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) (Category.id_comp _)) ≍
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)) := by
      rw [← PseudoDoubleCategory.cast_vcomp (F.mapUnit a) (F.mapCell C.unit)
          ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) (F.map_id a).symm rfl,
        PrelaxDoubleFunctor.mapCell_cast]
      exact Cell.cast_heq _ _ _
    exact PseudoDoubleCategory.vcomp_heq_of_heq (D := K) rfl rfl rfl rfl rfl
      (G.map_id (F.obj a)).symm rfl HEq.rfl
      ((PseudoDoubleCategory.vcomp_heq_vcomp _ _
        ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))))
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans
        ((heq_of_eq hm).trans hm'))
      (Category.id_comp _) (Category.id_comp _)
      ((Category.id_comp _).trans (G.map_id (F.obj a))) (Category.id_comp _)
      (α₁ := G.mapUnit (F.obj a))
  exact h1.trans h2

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G.unit)
      (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := Category.comp_id _)
      (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit) (F.mapUnitIso b).inv
      (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
      (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hf₂₃ := (Category.comp_id _).trans (F.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _) (hf' := Category.comp_id _)
      (hg' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f))),
    ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _) (hf₂₃ := Category.comp_id _)
      (hg₂₃ := Category.comp_id _) (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b) (F.mapUnitIso b).inv
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    ← F.mapUnitIso_hom b, CellIso.hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapConjoint_counit_hcomp_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp
          (vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell G.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose G.loose) := by
  have hlmap :
      vcomp (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose G.loose))
        (leftUnitor (F.mapLoose G.loose)) (Category.id_comp _) (Category.id_comp _) =
        Globular.comp (F.mapComp (looseId b) G.loose) (F.mapGlobular (leftUnitor G.loose)) :=
    (Globular.comp_def _ _).symm.trans (mapUnit_left_rearranged' F G.loose)
  rw [hcomp_vcomp_vcomp_three_symm]
  conv_lhs =>
    pattern vcomp (vcomp _ _) (leftUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _)]
  conv_lhs =>
    pattern vcomp (vcomp _ _) (leftUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.comp_id _)]
  conv_lhs =>
    pattern vcomp (vcomp (hcomp _ _) _) (leftUnitor _) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _),
      hlmap, Globular.comp_def,
      ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.comp_id _)
        (hg₁₂ := Category.comp_id _)]
  rw [F.mapComp_naturality G.counit G.unit, F.mapCell_globular (hcomp G.counit G.unit),
    PseudoDoubleCategory.vcomp_cast_right]
  conv_lhs =>
    pattern vcomp (vcomp (F.mapComp G.loose (looseId a)) _) (F.mapGlobular (leftUnitor _)) _ _
    rw [PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _),
      ← Globular.comp_def (F.mapGlobular (hcomp G.counit G.unit)), ← F.mapGlobular_comp]
  rw [← PseudoDoubleCategory.vcomp_assoc (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
      (F.mapComp G.loose (looseId a)) _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose G.loose)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← Globular.comp_def (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a)),
    ← Globular.comp_def (rightUnitorInv (F.mapLoose G.loose)),
    mapUnit_right_rearranged' F G.loose,
    ← Globular.comp_def (F.mapGlobular (rightUnitorInv G.loose)),
    ← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal lax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp] theorem mapConjoint_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnit a) (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnitIso b).inv
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapConjoint_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapConjoint_id_eq {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (LaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [mapConjoint_unit]
  dsimp only [LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.id_vcomp G.unit)

theorem mapConjoint_comp_eq (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [mapConjoint_unit, mapConjoint_unit, mapConjoint_unit]
  have h1 := PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
    (heq_of_eq (comp_mapUnit F G a)) HEq.rfl
    (Category.id_comp _) ((Category.id_comp _).trans ((F.comp G).map_id a))
    (Category.id_comp _)
    ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))))
    (α₁ := (F.comp G).mapUnit a) (β₁ := (F.comp G).mapCell C.unit)
    (α₂ := Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
    (β₂ := G.mapCell (F.mapCell C.unit))
  have h2 : vcomp (Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
      (G.mapCell (F.mapCell C.unit)) (Category.id_comp _)
      ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a)))) ≍
      vcomp (G.mapUnit (F.obj a))
        (G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) ((Category.id_comp _).trans (G.map_id (F.obj a))) := by
    rw [Globular.comp_def, PseudoDoubleCategory.globular_vcomp_vcomp]
    have hm : vcomp (G.mapGlobular (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
        (Category.id_comp _) (Category.id_comp _) =
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) (Category.id_comp _)) :=
      PrelaxDoubleFunctor.mapGlobular_vcomp G.toPrelaxDoubleFunctor (F.mapUnit a) (F.mapCell C.unit)
    have hm' :
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) (Category.id_comp _)) ≍
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))) := by
      rw [← PseudoDoubleCategory.cast_vcomp (F.mapUnit a) (F.mapCell C.unit)
          (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) rfl (F.map_id a).symm,
        PrelaxDoubleFunctor.mapCell_cast]
      exact Cell.cast_heq _ _ _
    exact PseudoDoubleCategory.vcomp_heq_of_heq (D := K) rfl rfl rfl rfl rfl rfl
      (G.map_id (F.obj a)).symm HEq.rfl
      ((PseudoDoubleCategory.vcomp_heq_vcomp _ _ (Category.id_comp _)
        ((Category.id_comp _).trans ((congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))))
        (Category.id_comp _) (Category.id_comp _)).trans ((heq_of_eq hm).trans hm'))
      (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id (F.obj a)))
      (α₁ := G.mapUnit (F.obj a))
  exact h1.trans h2

end

end LaxDoubleFunctor

namespace OplaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapUnit_left_rearranged (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)) =
      Globular.comp (F.mapGlobular (leftUnitorInv m)) (F.mapComp (looseId a) m) := by
  have h := congrArg (Globular.comp (F.mapGlobular (leftUnitorInv m))) (F.mapUnit_left m).symm
  rw [← F.mapGlobular_comp, Globular.comp_def, leftUnitorInv_vcomp,
    PrelaxDoubleFunctor.mapGlobular_cellId] at h
  have h1 := congrArg (Globular.comp · (leftUnitorInv (F.mapLoose m))) h
  have hlinv : Globular.comp (leftUnitor (F.mapLoose m)) (leftUnitorInv (F.mapLoose m)) =
      Globular.id _ := by rw [Globular.comp_def, leftUnitor_vcomp_inv, Globular.id_def]
  have huinv : Globular.comp (F.mapUnit a) (F.mapUnitIso a).inv = Globular.id _ := by
    rw [← F.mapUnitIso_hom a, Globular.comp_def, (F.mapUnitIso a).hom_inv_id, Globular.id_def]
  rw [← Globular.id_def, Globular.id_comp] at h1
  simp only [Globular.comp_assoc, hlinv, Globular.comp_id] at h1
  have h2 := congrArg
    (Globular.comp · (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m))) h1
  rw [← Globular.comp_assoc, Globular.comp_assoc _ (Globular.whiskerRight (F.mapUnit a) _),
    ← Globular.comp_whiskerRight, huinv, Globular.id_whiskerRight, Globular.comp_id] at h2
  exact h2

private theorem mapUnit_right_rearranged (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv) =
      Globular.comp (F.mapGlobular (rightUnitorInv m)) (F.mapComp m (looseId b)) := by
  have h := congrArg (Globular.comp (F.mapGlobular (rightUnitorInv m))) (F.mapUnit_right m).symm
  rw [← F.mapGlobular_comp, Globular.comp_def, rightUnitorInv_vcomp,
    PrelaxDoubleFunctor.mapGlobular_cellId] at h
  have h1 := congrArg (Globular.comp · (rightUnitorInv (F.mapLoose m))) h
  have hrinv : Globular.comp (rightUnitor (F.mapLoose m)) (rightUnitorInv (F.mapLoose m)) =
      Globular.id _ := by rw [Globular.comp_def, rightUnitor_vcomp_inv, Globular.id_def]
  have huinv : Globular.comp (F.mapUnit b) (F.mapUnitIso b).inv = Globular.id _ := by
    rw [← F.mapUnitIso_hom b, Globular.comp_def, (F.mapUnitIso b).hom_inv_id, Globular.id_def]
  rw [← Globular.id_def, Globular.id_comp] at h1
  simp only [Globular.comp_assoc, hrinv, Globular.comp_id] at h1
  have h2 := congrArg
    (Globular.comp · (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv)) h1
  rw [← Globular.comp_assoc, Globular.comp_assoc _ (Globular.whiskerLeft _ (F.mapUnit b)),
    ← Globular.whiskerLeft_comp, huinv, Globular.whiskerLeft_id, Globular.comp_id] at h2
  exact h2

private theorem mapCompanion_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit)
      (vcomp (F.mapCell C.counit) (F.mapUnit b) _ _)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg₂₃ := Category.comp_id _) (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
      (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (F.map_id b))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hg' := Category.comp_id _),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit,
    F.mapUnit_naturality f,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← F.mapUnitIso_hom a, CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapCompanion_hcomp_unit_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have hlmap :
      vcomp (leftUnitorInv (F.mapLoose C.loose))
        (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose))
        (Category.id_comp _) (Category.id_comp _) =
        Globular.comp (F.mapGlobular (leftUnitorInv C.loose)) (F.mapComp (looseId a) C.loose) :=
    (Globular.comp_def _ _).symm.trans (mapUnit_left_rearranged F C.loose)
  rw [hcomp_vcomp_vcomp_three]
  conv_lhs =>
    pattern vcomp (leftUnitorInv _) (vcomp (Globular.whiskerRight _ _) _) _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _)
        (hg₁₂ := Category.id_comp _),
      hlmap, Globular.comp_def, PseudoDoubleCategory.vcomp_assoc
        (hf₂₃ := (Category.id_comp _).trans (F.map_id a)) (hg₂₃ := Category.id_comp _)]
  conv_lhs =>
    pattern vcomp (F.mapComp (looseId a) C.loose) (vcomp (hcomp _ _) _) _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _)
        (hg₁₂ := Category.id_comp _),
      ← F.mapComp_naturality C.unit C.counit,
      F.mapCell_globular (hcomp C.unit C.counit), PseudoDoubleCategory.vcomp_cast_left,
      PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _)]
  rw [← Globular.comp_def (F.mapComp C.loose (looseId b)),
    ← Globular.comp_def (F.mapGlobular (hcomp C.unit C.counit)),
    ← Globular.comp_def (F.mapGlobular (leftUnitorInv C.loose)),
    ← Globular.comp_def _ (rightUnitor (F.mapLoose C.loose)),
    Globular.comp_assoc (F.mapGlobular (leftUnitorInv C.loose)),
    Globular.comp_assoc (F.mapGlobular (hcomp C.unit C.counit)),
    Globular.comp_assoc (F.mapComp C.loose (looseId b)),
    F.mapUnit_right C.loose, ← F.mapGlobular_comp, ← F.mapGlobular_comp,
    Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal oplax double functor sends a companion of `f` to a companion of `F.map f`.
Exposed so `loose` computes to `F.mapLoose C.loose` in downstream signatures. -/
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp] theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := rfl

@[simp] theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit = vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) := rfl

@[simp] theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit = vcomp (F.mapCell C.counit) (F.mapUnit b)
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) := rfl

@[simp] theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by subst h; simp

/-- Preserving companions commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapCompanion_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, C₁.unit_vcomp_uniqueUpToIso_hom]

@[simp] theorem mapCompanion_id_eq {a b : D} {f : a ⟶ b} (C : Companion f) :
    (OplaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_counit rfl ?_
  rw [mapCompanion_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id C.counit)

theorem mapCompanion_comp_eq (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl ?_
  rw [mapCompanion_counit, mapCompanion_counit, mapCompanion_counit]
  have h1 := PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
    HEq.rfl (heq_of_eq (comp_mapUnit F G b))
    (Category.comp_id _) ((Category.comp_id _).trans ((F.comp G).map_id b))
    (Category.comp_id _)
    ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b))))
    (α₁ := (F.comp G).mapCell C.counit) (β₁ := (F.comp G).mapUnit b)
    (α₂ := G.mapCell (F.mapCell C.counit))
    (β₂ := Globular.comp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b)))
  have h2 : vcomp (G.mapCell (F.mapCell C.counit))
      (Globular.comp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b))) (Category.comp_id _)
      ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b)))) ≍
      vcomp (G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (G.mapUnit (F.obj b)) (Category.comp_id _)
        ((Category.comp_id _).trans (G.map_id (F.obj b))) := by
    rw [Globular.comp_def, ← PseudoDoubleCategory.vcomp_vcomp_globular]
    have hm : vcomp (G.mapCell (F.mapCell C.counit)) (G.mapGlobular (F.mapUnit b))
        (Category.comp_id _) (Category.comp_id _) =
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) (Category.comp_id _)) :=
      PrelaxDoubleFunctor.vcomp_mapGlobular G.toPrelaxDoubleFunctor (F.mapCell C.counit)
        (F.mapUnit b)
    have hm' :
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) (Category.comp_id _)) ≍
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))) := by
      rw [← PseudoDoubleCategory.cast_vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) rfl (F.map_id b).symm,
        PrelaxDoubleFunctor.mapCell_cast]
      exact Cell.cast_heq _ _ _
    exact PseudoDoubleCategory.vcomp_heq_of_heq (D := K) rfl rfl rfl rfl
      (G.map_id (F.obj b)).symm rfl rfl
      ((PseudoDoubleCategory.vcomp_heq_vcomp _ _ (Category.comp_id _)
        ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b))))
        (Category.comp_id _) (Category.comp_id _)).trans ((heq_of_eq hm).trans hm'))
      HEq.rfl (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) ((Category.comp_id _).trans (G.map_id (F.obj b)))
      (β₁ := G.mapUnit (F.obj b))
  exact h1.trans h2

private theorem mapConjoint_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell G.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell G.unit)
      (vcomp (F.mapCell G.counit) (F.mapUnit b) _ _)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := Category.comp_id _)
      (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit) (F.mapUnit b)
      (hf₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.comp_id f)))
      (hg₁₂ := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f)))
      (hf₂₃ := (Category.comp_id _).trans (F.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _) (hf' := Category.comp_id _)
      (hg' := (F.map_comp _ _).symm.trans (congrArg F.map (Category.id_comp f))),
    ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit,
    F.mapUnit_naturality f,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← F.mapUnitIso_hom a, CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapConjoint_counit_hcomp_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    vcomp
      (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp
          (vcomp (F.mapCell G.counit) (F.mapUnit b)
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose G.loose) := by
  have hrmap :
      vcomp (rightUnitorInv (F.mapLoose G.loose))
        (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnitIso a).inv)
        (Category.id_comp _) (Category.id_comp _) =
        Globular.comp (F.mapGlobular (rightUnitorInv G.loose)) (F.mapComp G.loose (looseId a)) :=
    (Globular.comp_def _ _).symm.trans (mapUnit_right_rearranged F G.loose)
  rw [hcomp_vcomp_vcomp_three_symm]
  conv_lhs =>
    pattern vcomp (rightUnitorInv _) (vcomp (Globular.whiskerLeft _ _) _) _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _)
        (hg₁₂ := Category.id_comp _),
      hrmap, Globular.comp_def, PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := (Category.id_comp _).trans (F.map_id a))]
  conv_lhs =>
    pattern vcomp (F.mapComp G.loose (looseId a)) (vcomp (hcomp _ _) _) _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _)
        (hg₁₂ := Category.id_comp _),
      ← F.mapComp_naturality G.counit G.unit,
      F.mapCell_globular (hcomp G.counit G.unit), PseudoDoubleCategory.vcomp_cast_left,
      PseudoDoubleCategory.vcomp_assoc (hf₂₃ := Category.id_comp _)
        (hg₂₃ := Category.id_comp _)]
  rw [← Globular.comp_def (F.mapComp (looseId b) G.loose),
    ← Globular.comp_def (F.mapGlobular (hcomp G.counit G.unit)),
    ← Globular.comp_def (F.mapGlobular (rightUnitorInv G.loose)),
    ← Globular.comp_def _ (leftUnitor (F.mapLoose G.loose)),
    Globular.comp_assoc (F.mapGlobular (rightUnitorInv G.loose)),
    Globular.comp_assoc (F.mapGlobular (hcomp G.counit G.unit)),
    Globular.comp_assoc (F.mapComp (looseId b) G.loose),
    F.mapUnit_left G.loose, ← F.mapGlobular_comp, ← F.mapGlobular_comp,
    Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor,
    PrelaxDoubleFunctor.mapGlobular_cellId]

/-- A normal oplax double functor sends a conjoint of `f` to a conjoint of `F.map f`.
Exposed so `loose` computes to `F.mapLoose G.loose` in downstream signatures. -/
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp] theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := rfl

@[simp] theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit = vcomp (F.mapUnitIso a).inv (F.mapCell G.unit)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) := rfl

@[simp] theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit = vcomp (F.mapCell G.counit) (F.mapUnit b)
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) := rfl

@[simp] theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by subst h; simp

/-- Preserving conjoints commutes with their canonical comparisons `uniqueUpToIso`. -/
theorem mapConjoint_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (Category.comp_id _) (Category.comp_id _),
    PrelaxDoubleFunctor.vcomp_mapGlobular, G₁.unit_vcomp_uniqueUpToIso_hom]

@[simp] theorem mapConjoint_id_eq {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (OplaxDoubleFunctor.id D).mapConjoint G = G := by
  refine Conjoint.ext_of_counit rfl ?_
  rw [mapConjoint_counit]
  dsimp only [OplaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id, id_mapUnit,
    PrelaxDoubleFunctor.id_mapCell]
  exact heq_of_eq (PseudoDoubleCategory.vcomp_id G.counit)

theorem mapConjoint_comp_eq (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl ?_
  rw [mapConjoint_counit, mapConjoint_counit, mapConjoint_counit]
  have h1 := PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
    HEq.rfl (heq_of_eq (comp_mapUnit F G b))
    ((Category.comp_id _).trans ((F.comp G).map_id b)) (Category.comp_id _)
    ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b))))
    (Category.comp_id _) (α₁ := (F.comp G).mapCell C.counit) (β₁ := (F.comp G).mapUnit b)
    (α₂ := G.mapCell (F.mapCell C.counit))
    (β₂ := Globular.comp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b)))
  have h2 : vcomp (G.mapCell (F.mapCell C.counit))
      (Globular.comp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b)))
      ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b))))
      (Category.comp_id _) ≍
      vcomp (G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)))
        (G.mapUnit (F.obj b))
        ((Category.comp_id _).trans (G.map_id (F.obj b))) (Category.comp_id _) := by
    rw [Globular.comp_def, ← PseudoDoubleCategory.vcomp_vcomp_globular]
    have hm : vcomp (G.mapCell (F.mapCell C.counit)) (G.mapGlobular (F.mapUnit b))
        (Category.comp_id _) (Category.comp_id _) =
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) (Category.comp_id _)) :=
      PrelaxDoubleFunctor.vcomp_mapGlobular G.toPrelaxDoubleFunctor (F.mapCell C.counit)
        (F.mapUnit b)
    have hm' :
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          (Category.comp_id _) (Category.comp_id _)) ≍
        G.mapCell (vcomp (F.mapCell C.counit) (F.mapUnit b)
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)) := by
      rw [← PseudoDoubleCategory.cast_vcomp (F.mapCell C.counit) (F.mapUnit b)
          ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) (F.map_id b).symm rfl,
        PrelaxDoubleFunctor.mapCell_cast]
      exact Cell.cast_heq _ _ _
    exact PseudoDoubleCategory.vcomp_heq_of_heq (D := K) rfl rfl rfl
      (G.map_id (F.obj b)).symm rfl rfl rfl
      ((PseudoDoubleCategory.vcomp_heq_vcomp _ _
        ((Category.comp_id _).trans ((congrArg G.map (F.map_id b)).trans (G.map_id (F.obj b))))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)).trans
        ((heq_of_eq hm).trans hm'))
      HEq.rfl (Category.comp_id _) (Category.comp_id _)
      ((Category.comp_id _).trans (G.map_id (F.obj b))) (Category.comp_id _)
      (β₁ := G.mapUnit (F.obj b))
  exact h1.trans h2

end

end OplaxDoubleFunctor

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

@[simp] theorem toLax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toLax.mapUnitIso a = F.mapUnit a := CellIso.ext_hom (F.toLax.mapUnitIso_hom a)

@[simp] theorem toOplax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toOplax.mapUnitIso a = (F.mapUnit a).symm :=
  CellIso.ext_hom (by rw [F.toOplax.mapUnitIso_hom a, toOplax_mapUnit, CellIso.symm_hom])

theorem toOplax_mapUnitIso_inv (F : PseudoDoubleFunctor D E) (a : D) :
    (F.toOplax.mapUnitIso a).inv = (F.mapUnit a).hom := by rw [toOplax_mapUnitIso, CellIso.symm_inv]

/-- For a pseudo double functor, the lax and oplax preserved companions coincide. -/
theorem toLax_mapCompanion_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  rw [LaxDoubleFunctor.mapCompanion_unit, OplaxDoubleFunctor.mapCompanion_unit,
    toLax_mapUnit, toOplax_mapUnitIso_inv]
  rfl

/-- For a pseudo double functor, the lax and oplax preserved conjoints coincide. -/
theorem toLax_mapConjoint_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.toOplax.mapConjoint G := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  rw [LaxDoubleFunctor.mapConjoint_unit, OplaxDoubleFunctor.mapConjoint_unit,
    toLax_mapUnit, toOplax_mapUnitIso_inv]
  rfl

end PseudoDoubleFunctor

end TauCeti
