/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.ProarrowEquipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightBicat
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Proarrow equipments from pseudo double categories

Given a pseudo double category `D` with chosen companions, this module constructs a pseudofunctor
`TauCeti.TightBicat.toLooseBicat D : TightBicat D ⥤ᵖ LooseBicat D` that is the identity on
objects, locally full and faithful, and sends every tight arrow `f` to its companion `f_!`. When `D`
is an equipment (`TauCeti.IsEquipment D`), every companion has a right adjoint given by its
conjoint, so `TightBicat.toLooseBicat D` is a proarrow equipment
(`CategoryTheory.Pseudofunctor.IsProarrowEquipment`).

## Main declarations

* `TauCeti.TightBicat.companionMap₂Equiv`: bijection between `2`-cells `f ⟶ g` in `TightBicat D`
  and globular cells `F.loose ⟶ G.loose` for companions `F` of `f` and `G` of `g`.
* `TauCeti.TightBicat.toLooseBicatOf` and `TauCeti.TightBicat.toLooseBicat`: the locally full
  and faithful pseudofunctor `TightBicat D ⥤ᵖ LooseBicat D`, and its `IsProarrowEquipment`
  instance when `D` is an equipment.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition C.1 and Proposition C.2.
* R. J. Wood, *Abstract proarrows I*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **23** (1982), no. 3, 279–290, Axioms 2–4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct _root_.CategoryTheory.Bicategory

namespace TightBicat

section Map₂Equiv

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Bijection between cells `Cell (looseId a) (looseId b) g f` (i.e. `2`-cells `f ⟶ g` in
`TightBicat D`) and globular cells `F.loose ⟶ G.loose` for companions `F` of `f` and `G` of `g`,
obtained by sliding along `G` and `F` and absorbing loose identities via unitors. -/
def companionMap₂Equiv {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g) :
    Cell (looseId a) (looseId b) g f ≃ Globular F.loose G.loose where
  toFun α :=
    Globular.comp (leftUnitorInv F.loose)
      (Globular.comp (slideCompanionEquiv G F α) (rightUnitor G.loose))
  invFun φ :=
    (slideCompanionEquiv G F).symm
      (Globular.comp (leftUnitor F.loose) (Globular.comp φ (rightUnitorInv G.loose)))
  left_inv α := by
    dsimp only
    rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
      PseudoDoubleCategory.globular_vcomp_vcomp,
      ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitor F.loose) (leftUnitorInv F.loose),
      PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.vcomp_vcomp_globular,
      PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.vcomp_id,
      Equiv.symm_apply_apply]
  right_inv φ := by
    dsimp only
    rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
      Equiv.apply_symm_apply,
      PseudoDoubleCategory.globular_vcomp_vcomp,
      ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitorInv F.loose) (leftUnitor F.loose),
      PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.vcomp_vcomp_globular,
      PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

theorem companionMap₂Equiv_apply {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g)
    (α : Cell (looseId a) (looseId b) g f) :
    companionMap₂Equiv F G α =
      Globular.comp (leftUnitorInv F.loose)
        (Globular.comp (slideCompanionEquiv G F α) (rightUnitor G.loose)) :=
  (rfl)

theorem companionMap₂Equiv_symm_apply {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g)
    (φ : Globular F.loose G.loose) :
    (companionMap₂Equiv F G).symm φ =
      (slideCompanionEquiv G F).symm
        (Globular.comp (leftUnitor F.loose) (Globular.comp φ (rightUnitorInv G.loose))) :=
  (rfl)

private theorem ofCompanionLeft_looseId_cell {a b : D} {g : a ⟶ b} (G : Companion g) :
    (Restriction.ofCompanionLeft G (looseId b)).cell =
      vcomp (rightUnitor G.loose) G.counit (Category.id_comp g) (Category.id_comp (𝟙 b)) := by
  rw [Restriction.ofCompanionLeft_cell,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality G.counit]

private theorem vcomp_leftUnitorInv_eq_iff {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α β : Cell (looseId a ⊙ m) n f g) :
    vcomp (leftUnitorInv m) α (Category.id_comp f) (Category.id_comp g) =
        vcomp (leftUnitorInv m) β (Category.id_comp f) (Category.id_comp g) ↔
      α = β := by
  refine ⟨fun h => ?_, fun h => congrArg (vcomp (leftUnitorInv m) · _ _) h⟩
  have h' := congrArg (vcomp (leftUnitor m) · (Category.id_comp f) (Category.id_comp g)) h
  rw [PseudoDoubleCategory.vcomp_assoc_globular_left (leftUnitor m) (leftUnitorInv m) α
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc_globular_left (leftUnitor m) (leftUnitorInv m) β
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.id_vcomp] at h'
  exact h'

/-- Characterize `companionMap₂Equiv F G α = φ` by pasting `φ` with `G.counit`. -/
theorem companionMap₂Equiv_eq_iff {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g)
    (α : Cell (looseId a) (looseId b) g f) (φ : Globular F.loose G.loose) :
    companionMap₂Equiv F G α = φ ↔
      vcomp φ G.counit (Category.id_comp g) (Category.id_comp (𝟙 b)) =
        vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
            (Category.id_comp g) (Category.id_comp (𝟙 b)))
          (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b)) := by
  rw [(companionMap₂Equiv F G).eq_symm_apply.symm, companionMap₂Equiv_symm_apply,
    (slideCompanionEquiv G F).eq_symm_apply, slideCompanionEquiv_eq_iff G F α _,
    ofCompanionLeft_looseId_cell G, Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle,
    PseudoDoubleCategory.vcomp_assoc_globular_left (rightUnitorInv G.loose) (rightUnitor G.loose)
      G.counit (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    ← vcomp_leftUnitorInv_eq_iff (m := F.loose),
    PseudoDoubleCategory.vcomp_assoc_globular_left (leftUnitorInv F.loose) (leftUnitor F.loose) _
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv F.loose) (hcomp α F.counit)
      (leftUnitor (looseId b)) (Category.id_comp _) (Category.id_comp _)]

/-- Pasting `companionMap₂Equiv F G α` with `G.counit` equals `hcomp α F.counit` sandwiched
between `leftUnitorInv F.loose` and `leftUnitor (looseId b)`. -/
@[simp↓]
theorem companionMap₂Equiv_vcomp_counit {a b : D} {f g : a ⟶ b}
    (F : Companion f) (G : Companion g) (α : Cell (looseId a) (looseId b) g f) :
    vcomp (companionMap₂Equiv F G α) G.counit (Category.id_comp g) (Category.id_comp (𝟙 b)) =
      vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
          (Category.id_comp g) (Category.id_comp (𝟙 b)))
        (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b)) :=
  (companionMap₂Equiv_eq_iff F G α _).mp rfl

/-- `companionMap₂Equiv` sends the unit cell of `f` to `cellId F.loose`. -/
@[simp]
theorem companionMap₂Equiv_unitCell {a b : D} {f : a ⟶ b} (F : Companion f) :
    companionMap₂Equiv F F (unitCell f) = cellId F.loose := by
  refine (companionMap₂Equiv_eq_iff F F (unitCell f) (cellId F.loose)).mpr ?_
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem companionMap₂Equiv_comp₂_aux {a b : D} {f g h : a ⟶ b}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g) :
    vcomp (Globular.comp (companionMap₂Equiv F G α) (companionMap₂Equiv G H β)) H.counit
        (Category.id_comp h) (Category.id_comp (𝟙 b)) =
      vcomp (vcomp (leftUnitorInv F.loose)
          (hcomp β (vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
              (Category.id_comp g) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b))))
          (Category.id_comp h) (Category.id_comp (𝟙 b)))
        (leftUnitor (looseId b)) (Category.comp_id h) (Category.comp_id (𝟙 b)) := by
  rw [Globular.comp_def, PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    companionMap₂Equiv_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (companionMap₂Equiv F G α)
      (vcomp (leftUnitorInv G.loose) (hcomp β G.counit) _ _) (leftUnitor (looseId b))
      (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (companionMap₂Equiv F G α) (leftUnitorInv G.loose)
      (hcomp β G.counit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitorInv_naturality (companionMap₂Equiv F G α),
    PseudoDoubleCategory.unitCell_id a,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv F.loose)
      (hcomp (cellId (looseId a)) (companionMap₂Equiv F G α)) (hcomp β G.counit)
      (f₂₃ := h) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp h) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp, companionMap₂Equiv_vcomp_counit]

private theorem leftUnitorInv_vcomp_hcomp_leftUnitorInv_vcomp_associatorInv
    {a b : D} (m : Loose a b) :
    vcomp
        (vcomp (leftUnitorInv m) (hcomp (cellId (looseId a)) (leftUnitorInv m))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv (looseId a) (looseId a) m)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitorInv m) (hcomp (leftUnitorInv (looseId a)) (cellId m))
        (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let m' : a' ⟶ b' := m
  have h :
      ((λ_ m').inv ≫ (𝟙 a' ◁ (λ_ m').inv)) ≫ (α_ (𝟙 a') (𝟙 a') m').inv =
        (λ_ m').inv ≫ ((λ_ (𝟙 a')).inv ▷ m') := by
    bicategory
  dsimp only [Quiver.Hom, CategoryStruct.id, CategoryStruct.comp,
    Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, Globular.comp_def, a', b', m'] using h

private theorem associator_vcomp_hcomp_leftUnitor_vcomp_leftUnitor (b : D) :
    vcomp (associator (looseId b) (looseId b) (looseId b))
        (vcomp (hcomp (cellId (looseId b)) (leftUnitor (looseId b))) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (leftUnitor (looseId b)) (cellId (looseId b))) (leftUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _) := by
  let b' : LooseBicat D := ⟨b⟩
  have h :
      (α_ (𝟙 b') (𝟙 b') (𝟙 b')).hom ≫ ((𝟙 b' ◁ (λ_ (𝟙 b')).hom) ≫ (λ_ (𝟙 b')).hom) =
        ((λ_ (𝟙 b')).hom ▷ 𝟙 b') ≫ (λ_ (𝟙 b')).hom := by
    bicategory
  dsimp only [Quiver.Hom, CategoryStruct.id, CategoryStruct.comp,
    Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, Globular.comp_def, b'] using h

private theorem hcomp_comp₂_counit {a b : D} {f g h : a ⟶ b} (F : Companion f)
    (α : Cell (looseId a) (looseId b) g f) (β : Cell (looseId a) (looseId b) h g) :
    vcomp (vcomp (leftUnitorInv F.loose)
        (hcomp β (vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
            (Category.id_comp g) (Category.id_comp (𝟙 b)))
          (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b))))
        (Category.id_comp h) (Category.id_comp (𝟙 b)))
      (leftUnitor (looseId b)) (Category.comp_id h) (Category.comp_id (𝟙 b)) =
    vcomp (vcomp (leftUnitorInv F.loose)
        (hcomp (vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp β α)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _)) F.counit)
        (Category.id_comp h) (Category.id_comp (𝟙 b)))
      (leftUnitor (looseId b)) (Category.comp_id h) (Category.comp_id (𝟙 b)) := by
  have h1 : hcomp β (vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
        (Category.id_comp g) (Category.id_comp (𝟙 b)))
      (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b))) =
      vcomp (vcomp (hcomp (cellId (looseId a)) (leftUnitorInv F.loose))
          (hcomp β (hcomp α F.counit)) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) (leftUnitor (looseId b)))
        (Category.comp_id h) (Category.comp_id (𝟙 b)) := by
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp β,
      ← PseudoDoubleCategory.vcomp_id (vcomp (cellId (looseId a)) β _ _)]
    simp only [PseudoDoubleCategory.interchange]
  have h2 : hcomp (vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp β α)
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _)) F.counit =
      vcomp (vcomp (hcomp (leftUnitorInv (looseId a)) (cellId F.loose))
          (hcomp (hcomp β α) F.counit) (Category.id_comp _) (Category.id_comp _))
        (hcomp (leftUnitor (looseId b)) (cellId (looseId b)))
        (Category.comp_id h) (Category.comp_id (𝟙 b)) := by
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit,
      ← PseudoDoubleCategory.vcomp_id (vcomp (cellId F.loose) F.counit _ _)]
    simp only [PseudoDoubleCategory.interchange]
  rw [h1, h2,
    ← PseudoDoubleCategory.vcomp_vcomp_globular (leftUnitorInv F.loose) _
      (hcomp (cellId (looseId b)) (leftUnitor (looseId b))),
    ← PseudoDoubleCategory.vcomp_vcomp_globular (leftUnitorInv F.loose) _
      (hcomp (leftUnitor (looseId b)) (cellId (looseId b))),
    ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitorInv F.loose) _
      (hcomp β (hcomp α F.counit)),
    ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitorInv F.loose) _
      (hcomp (hcomp β α) F.counit),
    PseudoDoubleCategory.vcomp_vcomp_globular _
      (hcomp (cellId (looseId b)) (leftUnitor (looseId b))) (leftUnitor (looseId b)),
    PseudoDoubleCategory.vcomp_vcomp_globular _
      (hcomp (leftUnitor (looseId b)) (cellId (looseId b))) (leftUnitor (looseId b)),
    hcomp_hcomp_eq_associatorInv_vcomp β α F.counit,
    ← PseudoDoubleCategory.vcomp_vcomp_globular (vcomp (leftUnitorInv F.loose) _ _ _)
      (vcomp (associatorInv (looseId a) (looseId a) F.loose) _ _ _)
      (associator (looseId b) (looseId b) (looseId b)),
    ← PseudoDoubleCategory.globular_vcomp_vcomp (vcomp (leftUnitorInv F.loose) _ _ _)
      (associatorInv (looseId a) (looseId a) F.loose) (hcomp (hcomp β α) F.counit),
    leftUnitorInv_vcomp_hcomp_leftUnitorInv_vcomp_associatorInv,
    PseudoDoubleCategory.vcomp_vcomp_globular _ (associator (looseId b) (looseId b) (looseId b)),
    associator_vcomp_hcomp_leftUnitor_vcomp_leftUnitor]

/-- `companionMap₂Equiv` sends vertical composition in `TightBicat D` to `Globular.comp`. -/
theorem companionMap₂Equiv_comp₂ {a b : TightBicat D} {f g h : a ⟶ b}
    (F : Companion f.hom) (G : Companion g.hom) (H : Companion h.hom)
    (α : f ⟶ g) (β : g ⟶ h) :
    companionMap₂Equiv F H (α ≫ β) =
      Globular.comp (companionMap₂Equiv F G α) (companionMap₂Equiv G H β) := by
  refine (companionMap₂Equiv_eq_iff F H (α ≫ β) _).mpr ?_
  rw [TightBicat.comp₂_def]
  exact (companionMap₂Equiv_comp₂_aux F G H α β).trans (hcomp_comp₂_counit F α β)

private theorem leftUnitorInv_whiskerRight_vcomp_associator_vcomp_whiskerLeft_leftUnitor
    {b c : D} (m : Loose b c) :
    vcomp
        (vcomp (hcomp (leftUnitorInv (looseId b)) (cellId m))
          (associator (looseId b) (looseId b) m) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) (leftUnitor m)) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseId b ⊙ m) := by
  let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩; let m' : b' ⟶ c' := m
  have hb :
      ((λ_ (𝟙 b')).inv ▷ m') ≫ (α_ (𝟙 b') (𝟙 b') m').hom ≫ (𝟙 b' ◁ (λ_ m').hom) =
        𝟙 (𝟙 b' ≫ m') := by
    bicategory
  dsimp only [Quiver.Hom, CategoryStruct.id, CategoryStruct.comp,
    Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
  simp only [LooseBicat.leftUnitor_inv, LooseBicat.leftUnitor_hom, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, Globular.comp_def, Globular.id_def, b', c', m'] at hb
  exact (PseudoDoubleCategory.globular_vcomp_vcomp _ _ _).trans hb

private theorem companionMap₂Equiv_whiskerLeft_comp_lhs {a b c : D} {p : a ⟶ b} {f g : b ⟶ c}
    (P : Companion p) (F : Companion f) (G : Companion g)
    (α : Cell (looseId b) (looseId c) g f) :
    vcomp (Globular.whiskerLeft P.loose (companionMap₂Equiv F G α)) (P.comp G).counit
        (Category.id_comp (p ≫ g)) (Category.id_comp (𝟙 c)) =
      vcomp (vcomp (hcomp P.counit (cellId F.loose)) (hcomp α F.counit)
          rfl (Category.id_comp (𝟙 c)))
        (leftUnitor (looseId c)) (Category.comp_id (p ≫ g)) (Category.comp_id (𝟙 c)) := by
  rw [Globular.whiskerLeft_def, Companion.comp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId P.loose) (companionMap₂Equiv F G α))
      (vcomp (hcomp P.counit (cellId G.loose)) (leftUnitor G.loose) _ _) G.counit
      (f₁₂ := p) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_vcomp_globular
      (hcomp (cellId P.loose) (companionMap₂Equiv F G α))
      (hcomp P.counit (cellId G.loose)) (leftUnitor G.loose),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp p) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp (𝟙 c)),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  have hL :
      hcomp P.counit (companionMap₂Equiv F G α) =
        vcomp (hcomp P.counit (cellId F.loose))
          (hcomp (cellId (looseId b)) (companionMap₂Equiv F G α))
          (Category.comp_id p) (Category.id_comp (𝟙 c)) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
        (hh := Category.id_comp _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [hL, PseudoDoubleCategory.vcomp_assoc (hcomp P.counit (cellId F.loose))
      (hcomp (cellId (looseId b)) (companionMap₂Equiv F G α)) (leftUnitor G.loose)
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.leftUnitor_naturality (companionMap₂Equiv F G α),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp P.counit (cellId F.loose))
      (leftUnitor F.loose) (companionMap₂Equiv F G α) (f₁₂ := p) (g₁₂ := 𝟙 c),
    PseudoDoubleCategory.vcomp_assoc _ (companionMap₂Equiv F G α) G.counit
      (f₂₃ := g) (g₂₃ := 𝟙 c),
    companionMap₂Equiv_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc _
      (vcomp (leftUnitorInv F.loose) (hcomp α F.counit) _ _) (leftUnitor (looseId c))
      (f₁₂ := p ≫ g) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp P.counit (cellId F.loose))
        (leftUnitor F.loose) _ _) (leftUnitorInv F.loose) (hcomp α F.counit)
      (f₁₂ := p) (g₁₂ := 𝟙 c),
    PseudoDoubleCategory.vcomp_assoc (hcomp P.counit (cellId F.loose))
      (leftUnitor F.loose) (leftUnitorInv F.loose) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.vcomp_id]

private theorem companionMap₂Equiv_whiskerLeft_comp_top {a b c : D} {p : a ⟶ b} {f : b ⟶ c}
    (P : Companion p) (F : Companion f) :
    vcomp (leftUnitorInv (P.loose ⊙ F.loose))
        (hcomp (unitCell p) (hcomp P.counit (cellId F.loose)))
        (Category.id_comp p) (Category.id_comp (𝟙 c)) =
      vcomp (hcomp P.counit (cellId F.loose))
        (vcomp (hcomp (leftUnitorInv (looseId b)) (cellId F.loose))
          (associator (looseId b) (looseId b) F.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id p) (Category.id_comp (𝟙 c)) := by
  rw [← PseudoDoubleCategory.id_vcomp (hcomp (unitCell p) (hcomp P.counit (cellId F.loose))),
    ← PseudoDoubleCategory.associatorInv_vcomp (looseId a) P.loose F.loose,
    PseudoDoubleCategory.globular_vcomp_vcomp (associatorInv (looseId a) P.loose F.loose)
      (associator (looseId a) P.loose F.loose) _,
    ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitorInv (P.loose ⊙ F.loose))
      (associatorInv (looseId a) P.loose F.loose) _,
    PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv,
    ← PseudoDoubleCategory.associator_naturality (unitCell p) P.counit (cellId F.loose),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (leftUnitorInv P.loose) (cellId F.loose))
      (hcomp (hcomp (unitCell p) P.counit) (cellId F.loose))
      (associator (looseId b) (looseId b) F.loose) (f₁₂ := p) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp p) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp (𝟙 c)),
    PseudoDoubleCategory.id_vcomp, ← PseudoDoubleCategory.leftUnitorInv_naturality P.counit]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id (cellId F.loose)]
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id p) (hg := Category.comp_id (𝟙 b))
      (hh := Category.id_comp (𝟙 c))]
  exact PseudoDoubleCategory.vcomp_vcomp_globular _ _ _

private theorem companionMap₂Equiv_whiskerLeft_comp_rhs {a b c : D} {p : a ⟶ b} {f g : b ⟶ c}
    (P : Companion p) (F : Companion f) (α : Cell (looseId b) (looseId c) g f) :
    vcomp (vcomp (leftUnitorInv (P.comp F).loose)
        (hcomp (vcomp (unitCell p) α rfl rfl) (P.comp F).counit)
        (Category.id_comp (p ≫ g)) (Category.id_comp (𝟙 c)))
      (leftUnitor (looseId c)) (Category.comp_id (p ≫ g)) (Category.comp_id (𝟙 c)) =
      vcomp (vcomp (hcomp P.counit (cellId F.loose)) (hcomp α F.counit)
          rfl (Category.id_comp (𝟙 c)))
        (leftUnitor (looseId c)) (Category.comp_id (p ≫ g)) (Category.comp_id (𝟙 c)) := by
  congr 1
  simp only [Companion.comp_counit, Companion.comp_loose]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp P.counit (cellId F.loose)) (leftUnitor F.loose)
      F.counit (f₂₃ := f) (g₂₃ := 𝟙 c)]
  have hinter :
      hcomp (vcomp (unitCell p) α rfl rfl)
          (vcomp (hcomp P.counit (cellId F.loose))
            (vcomp (leftUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c)))
            rfl (Category.id_comp (𝟙 c))) =
        vcomp (hcomp (unitCell p) (hcomp P.counit (cellId F.loose)))
          (hcomp α (vcomp (leftUnitor F.loose) F.counit
            (Category.id_comp f) (Category.id_comp (𝟙 c))))
          rfl (Category.comp_id (𝟙 c)) :=
    PseudoDoubleCategory.interchange (unitCell p) α
      (hcomp P.counit (cellId F.loose))
      (vcomp (leftUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c)))
      rfl rfl (Category.id_comp (𝟙 c))
  have hbot :
      hcomp α (vcomp (leftUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c))) =
        vcomp (hcomp (cellId (looseId b)) (leftUnitor F.loose)) (hcomp α F.counit)
          (Category.id_comp g) (Category.id_comp (𝟙 c)) := by
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp α]
    exact PseudoDoubleCategory.interchange (cellId (looseId b)) α (leftUnitor F.loose) F.counit
      (Category.id_comp g) (Category.id_comp f) (Category.id_comp (𝟙 c))
  rw [hinter, ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (P.loose ⊙ F.loose))
      (hcomp (unitCell p) (hcomp P.counit (cellId F.loose))) _ (f₁₂ := p) (g₁₂ := 𝟙 c),
    companionMap₂Equiv_whiskerLeft_comp_top P F, hbot,
    PseudoDoubleCategory.vcomp_assoc (hcomp P.counit (cellId F.loose)) _ _
      (f₂₃ := g) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (looseId b)) (leftUnitor F.loose))
      (hcomp α F.counit) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 c),
    leftUnitorInv_whiskerRight_vcomp_associator_vcomp_whiskerLeft_leftUnitor,
    PseudoDoubleCategory.id_vcomp]

private theorem companionMap₂Equiv_whiskerLeft_comp {a b c : D} {p : a ⟶ b} {f g : b ⟶ c}
    (P : Companion p) (F : Companion f) (G : Companion g)
    (α : Cell (looseId b) (looseId c) g f) :
    companionMap₂Equiv (P.comp F) (P.comp G) (vcomp (unitCell p) α rfl rfl) =
      Globular.whiskerLeft P.loose (companionMap₂Equiv F G α) :=
  (companionMap₂Equiv_eq_iff (P.comp F) (P.comp G) _ _).mpr
    ((companionMap₂Equiv_whiskerLeft_comp_lhs P F G α).trans
      (companionMap₂Equiv_whiskerLeft_comp_rhs P F α).symm)

/-- Conjugating `companionMap₂Equiv` along canonical companion isomorphisms on both sides. -/
theorem companionMap₂Equiv_congr {a b : D} {f g : a ⟶ b}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g) (α : Cell (looseId a) (looseId b) g f) :
    companionMap₂Equiv F₂ G₂ α =
      Globular.comp (F₂.uniqueUpToIso F₁).hom
        (Globular.comp (companionMap₂Equiv F₁ G₁ α) (G₁.uniqueUpToIso G₂).hom) := by
  refine (companionMap₂Equiv_eq_iff F₂ G₂ α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle,
    Companion.uniqueUpToIso_hom_vcomp_counit,
    companionMap₂Equiv_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F₂.uniqueUpToIso F₁).hom
      (vcomp (leftUnitorInv F₁.loose) (hcomp α F₁.counit) _ _) (leftUnitor (looseId b))
      (f₁₂ := g) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (F₂.uniqueUpToIso F₁).hom (leftUnitorInv F₁.loose)
      (hcomp α F₁.counit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitorInv_naturality (F₂.uniqueUpToIso F₁).hom]
  simp only [Iso.refl_hom, PseudoDoubleCategory.unitCell_id]
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv F₂.loose)
      (hcomp (cellId (looseId a)) (F₂.uniqueUpToIso F₁).hom) (hcomp α F₁.counit)
      (f₂₃ := g) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp g) (hg := Category.id_comp f)
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp, Companion.uniqueUpToIso_hom_vcomp_counit]

/-- Left whiskering in `TightBicat D` corresponds under `companionMap₂Equiv` to left whiskering
in `LooseBicat D`, conjugated by the composition comparisons `Companion.compIso`. -/
theorem companionMap₂Equiv_whiskerLeft {a b c : TightBicat D} (p : a ⟶ b) {f g : b ⟶ c}
    (P : Companion p.hom) (F : Companion f.hom) (G : Companion g.hom)
    (PF : Companion (p ≫ f).hom) (PG : Companion (p ≫ g).hom) (α : f ⟶ g) :
    companionMap₂Equiv PF PG (p ◁ α) =
      Globular.comp (Companion.compIso PF P F).hom
        (Globular.comp (Globular.whiskerLeft P.loose (companionMap₂Equiv F G α))
          (Companion.compIso PG P G).inv) := by
  rw [TightBicat.whiskerLeft_def, companionMap₂Equiv_congr (P.comp F) PF (P.comp G) PG,
    companionMap₂Equiv_whiskerLeft_comp, Companion.compIso_hom, Companion.compIso_inv,
    Companion.uniqueUpToIso_inv]
  rfl

private theorem companionMap₂Equiv_whiskerRight_comp_aux {a b c : D} {f g : a ⟶ b} {q : b ⟶ c}
    (F : Companion f) (Q : Companion q) (α : Cell (looseId a) (looseId b) g f) :
    hcomp (vcomp α (unitCell q) rfl rfl)
        (vcomp (vcomp (hcomp F.counit (cellId Q.loose)) (leftUnitor Q.loose)
            (Category.comp_id f) (Category.comp_id (𝟙 c)))
          Q.counit rfl (Category.comp_id (𝟙 c))) =
      vcomp (vcomp (hcomp α (hcomp F.counit (cellId Q.loose)))
          (hcomp (cellId (looseId b)) (leftUnitor Q.loose))
          (Category.comp_id g) (Category.comp_id (𝟙 c)))
        (hcomp (unitCell q) Q.counit) rfl (Category.comp_id (𝟙 c)) := by
  have hα : vcomp α (cellId (looseId b)) (Category.comp_id g) (Category.comp_id f) = α :=
    PseudoDoubleCategory.vcomp_id α
  have h1a := PseudoDoubleCategory.interchange α (cellId (looseId b))
    (hcomp F.counit (cellId Q.loose)) (leftUnitor Q.loose)
    (Category.comp_id g) (Category.comp_id f) (Category.comp_id (𝟙 c))
  have h1b := PseudoDoubleCategory.interchange
    (vcomp α (cellId (looseId b)) (Category.comp_id g) (Category.comp_id f))
    (unitCell q)
    (vcomp (hcomp F.counit (cellId Q.loose)) (leftUnitor Q.loose)
      (Category.comp_id f) (Category.comp_id (𝟙 c)))
    Q.counit rfl rfl (Category.comp_id (𝟙 c))
  rw [hα] at h1a h1b
  rw [h1a] at h1b
  exact h1b

private theorem companionMap₂Equiv_whiskerRight_comp_rhs {a b c : D} {f g : a ⟶ b} {q : b ⟶ c}
    (F : Companion f) (Q : Companion q) (α : Cell (looseId a) (looseId b) g f) :
    vcomp (vcomp (leftUnitorInv (F.comp Q).loose)
        (hcomp (vcomp α (unitCell q) rfl rfl) (F.comp Q).counit)
        (Category.id_comp (g ≫ q)) (Category.id_comp (𝟙 c)))
      (leftUnitor (looseId c)) (Category.comp_id (g ≫ q)) (Category.comp_id (𝟙 c)) =
      vcomp (vcomp (vcomp (hcomp (leftUnitorInv F.loose) (cellId Q.loose))
          (hcomp (hcomp α F.counit) (cellId Q.loose))
          (Category.id_comp g) (Category.id_comp (𝟙 c)))
        (vcomp (hcomp (leftUnitor (looseId b)) (cellId Q.loose)) (leftUnitor Q.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id g) (Category.comp_id (𝟙 c)))
        Q.counit rfl (Category.comp_id (𝟙 c)) := by
  simp only [Companion.comp_counit, Companion.comp_loose]
  rw [companionMap₂Equiv_whiskerRight_comp_aux F Q α,
    PseudoDoubleCategory.vcomp_assoc_globular_left (leftUnitorInv (F.loose ⊙ Q.loose)) _
      (hcomp (unitCell q) Q.counit) rfl (Category.id_comp (𝟙 c)),
    PseudoDoubleCategory.vcomp_vcomp_globular _ (hcomp (unitCell q) Q.counit)
      (leftUnitor (looseId c)),
    PseudoDoubleCategory.leftUnitor_naturality Q.counit,
    ← PseudoDoubleCategory.vcomp_assoc _ (leftUnitor Q.loose) Q.counit
      (f₁₂ := g) (g₁₂ := 𝟙 c)]
  congr 1
  rw [← PseudoDoubleCategory.id_vcomp (vcomp (hcomp α (hcomp F.counit (cellId Q.loose)))
      (hcomp (cellId (looseId b)) (leftUnitor Q.loose)) _ _),
    ← PseudoDoubleCategory.associatorInv_vcomp (looseId a) F.loose Q.loose,
    PseudoDoubleCategory.globular_vcomp_vcomp (associatorInv (looseId a) F.loose Q.loose)
      (associator (looseId a) F.loose Q.loose) _,
    ← PseudoDoubleCategory.globular_vcomp_vcomp (leftUnitorInv (F.loose ⊙ Q.loose))
      (associatorInv (looseId a) F.loose Q.loose) _,
    PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv,
    ← PseudoDoubleCategory.vcomp_assoc (associator (looseId a) F.loose Q.loose)
      (hcomp α (hcomp F.counit (cellId Q.loose)))
      (hcomp (cellId (looseId b)) (leftUnitor Q.loose)) (f₁₂ := g) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.associator_naturality α F.counit (cellId Q.loose),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp α F.counit) (cellId Q.loose))
      (associator (looseId b) (looseId b) Q.loose)
      (hcomp (cellId (looseId b)) (leftUnitor Q.loose)) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (leftUnitorInv F.loose) (cellId Q.loose))
      (hcomp (hcomp α F.counit) (cellId Q.loose)) _ (f₁₂ := g) (g₁₂ := 𝟙 c),
    PseudoDoubleCategory.vcomp_assoc _
      (vcomp (associator (looseId b) (looseId b) Q.loose)
        (hcomp (cellId (looseId b)) (leftUnitor Q.loose)) _ _)
      (leftUnitor Q.loose) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c),
    PseudoDoubleCategory.vcomp_assoc (associator (looseId b) (looseId b) Q.loose)
      (hcomp (cellId (looseId b)) (leftUnitor Q.loose)) (leftUnitor Q.loose)
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.leftUnitor_naturality (leftUnitor Q.loose),
    ← PseudoDoubleCategory.vcomp_assoc (associator (looseId b) (looseId b) Q.loose)
      (leftUnitor (looseId b ⊙ Q.loose)) (leftUnitor Q.loose) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 c),
    PseudoDoubleCategory.associator_vcomp_leftUnitor]

private theorem companionMap₂Equiv_whiskerRight_comp_lhs {a b c : D} {f g : a ⟶ b} {q : b ⟶ c}
    (F : Companion f) (G : Companion g) (Q : Companion q)
    (α : Cell (looseId a) (looseId b) g f) :
    vcomp (Globular.whiskerRight (companionMap₂Equiv F G α) Q.loose) (G.comp Q).counit
        (Category.id_comp (g ≫ q)) (Category.id_comp (𝟙 c)) =
      vcomp (vcomp (vcomp (hcomp (leftUnitorInv F.loose) (cellId Q.loose))
          (hcomp (hcomp α F.counit) (cellId Q.loose))
          (Category.id_comp g) (Category.id_comp (𝟙 c)))
        (vcomp (hcomp (leftUnitor (looseId b)) (cellId Q.loose)) (leftUnitor Q.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id g) (Category.comp_id (𝟙 c)))
        Q.counit rfl (Category.comp_id (𝟙 c)) := by
  simp only [Globular.whiskerRight_def, Companion.comp_counit]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (companionMap₂Equiv F G α) (cellId Q.loose))
      (vcomp (hcomp G.counit (cellId Q.loose)) (leftUnitor Q.loose) _ _) Q.counit
      (f₁₂ := g) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_vcomp_globular
      (hcomp (companionMap₂Equiv F G α) (cellId Q.loose))
      (hcomp G.counit (cellId Q.loose)) (leftUnitor Q.loose),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp g) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp (𝟙 c)),
    PseudoDoubleCategory.id_vcomp, companionMap₂Equiv_vcomp_counit]
  have hL :
      hcomp (vcomp (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
          (Category.id_comp g) (Category.id_comp (𝟙 b)))
        (leftUnitor (looseId b)) (Category.comp_id g) (Category.comp_id (𝟙 b)))
        (cellId Q.loose) =
      vcomp (vcomp (hcomp (leftUnitorInv F.loose) (cellId Q.loose))
          (hcomp (hcomp α F.counit) (cellId Q.loose))
          (Category.id_comp g) (Category.id_comp (𝟙 c)))
        (hcomp (leftUnitor (looseId b)) (cellId Q.loose))
        (Category.comp_id g) (Category.comp_id (𝟙 c)) := by
    have hi : vcomp (cellId Q.loose) (cellId Q.loose)
        (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c)) = cellId Q.loose :=
      PseudoDoubleCategory.id_vcomp (cellId Q.loose)
    have hA := PseudoDoubleCategory.interchange
      (leftUnitorInv F.loose) (hcomp α F.counit) (cellId Q.loose) (cellId Q.loose)
      (Category.id_comp g) (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c))
    have hB := PseudoDoubleCategory.interchange
      (vcomp (leftUnitorInv F.loose) (hcomp α F.counit)
        (Category.id_comp g) (Category.id_comp (𝟙 b)))
      (leftUnitor (looseId b)) (cellId Q.loose) (cellId Q.loose)
      (Category.comp_id g) (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 c))
    rw [hi] at hA
    rw [PseudoDoubleCategory.vcomp_id] at hB
    rw [hA] at hB
    exact hB
  rw [hL, PseudoDoubleCategory.vcomp_vcomp_globular _
    (hcomp (leftUnitor (looseId b)) (cellId Q.loose)) (leftUnitor Q.loose)]

private theorem companionMap₂Equiv_whiskerRight_comp {a b c : D} {f g : a ⟶ b} {q : b ⟶ c}
    (F : Companion f) (G : Companion g) (Q : Companion q)
    (α : Cell (looseId a) (looseId b) g f) :
    companionMap₂Equiv (F.comp Q) (G.comp Q) (vcomp α (unitCell q) rfl rfl) =
      Globular.whiskerRight (companionMap₂Equiv F G α) Q.loose :=
  (companionMap₂Equiv_eq_iff (F.comp Q) (G.comp Q) _ _).mpr
    ((companionMap₂Equiv_whiskerRight_comp_lhs F G Q α).trans
      (companionMap₂Equiv_whiskerRight_comp_rhs F Q α).symm)

/-- Right whiskering in `TightBicat D` corresponds under `companionMap₂Equiv` to right whiskering
in `LooseBicat D`, conjugated by the composition comparisons `Companion.compIso`. -/
theorem companionMap₂Equiv_whiskerRight {a b c : TightBicat D} {f g : a ⟶ b} (q : b ⟶ c)
    (F : Companion f.hom) (G : Companion g.hom) (Q : Companion q.hom)
    (FQ : Companion (f ≫ q).hom) (GQ : Companion (g ≫ q).hom) (α : f ⟶ g) :
    companionMap₂Equiv FQ GQ (α ▷ q) =
      Globular.comp (Companion.compIso FQ F Q).hom
        (Globular.comp (Globular.whiskerRight (companionMap₂Equiv F G α) Q.loose)
          (Companion.compIso GQ G Q).inv) := by
  rw [TightBicat.whiskerRight_def, companionMap₂Equiv_congr (F.comp Q) FQ (G.comp Q) GQ,
    companionMap₂Equiv_whiskerRight_comp, Companion.compIso_hom, Companion.compIso_inv,
    Companion.uniqueUpToIso_inv]
  rfl

/-- `companionMap₂Equiv` sends `eqToHom` in `TightBicat D` to `eqToHom` in `LooseBicat D`. -/
@[simp]
theorem companionMap₂Equiv_eqToHom (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : TightBicat D} {f g : a ⟶ b} (he : f = g) :
    companionMap₂Equiv (C f.hom) (C g.hom) (eqToHom he) =
      eqToHom (C := LooseHom a.obj b.obj) (congrArg (fun k : a ⟶ b => (C k.hom).loose) he) := by
  subst he
  simp [TightBicat.id₂_def]

end Map₂Equiv

section Pseudofunctor

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The pseudofunctor `TightBicat D ⥤ᵖ LooseBicat D` sending each tight arrow `f` to its chosen
companion `(C f).loose` and each tight `2`-cell to its globular slide under `companionMap₂Equiv`. -/
-- Exposed so `obj`, `map`, and `map₂` reduce in `ProarrowDouble (toLooseBicatOf C)`.
@[expose]
def toLooseBicatOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    TightBicat D ⥤ᵖ LooseBicat D where
  obj a := ⟨a.obj⟩
  map f := (C f.hom).loose
  map₂ {a b f g} α := companionMap₂Equiv (C f.hom) (C g.hom) α
  mapId a := Companion.idIso (C (𝟙 a.obj))
  mapComp f g := Companion.compIso (C (f.hom ≫ g.hom)) (C f.hom) (C g.hom)
  map₂_id f := by
    rw [TightBicat.id₂_def, LooseHom.id_def]
    exact companionMap₂Equiv_unitCell (C f.hom)
  map₂_comp α β := by
    rw [LooseHom.comp_def, ← Globular.comp_def]
    exact companionMap₂Equiv_comp₂ _ _ _ α β
  map₂_whisker_left {a b c} p {f g} α := by
    dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category]
    rw [LooseBicat.whiskerLeft_def]
    exact companionMap₂Equiv_whiskerLeft p (C p.hom) (C f.hom) (C g.hom)
      (C (p ≫ f).hom) (C (p ≫ g).hom) α
  map₂_whisker_right {a b c} {f g} α q := by
    dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category]
    rw [LooseBicat.whiskerRight_def]
    exact companionMap₂Equiv_whiskerRight q (C f.hom) (C g.hom) (C q.hom)
      (C (f ≫ q).hom) (C (g ≫ q).hom) α
  map₂_associator {a b c d} f g h := by
    rw [TightBicat.associator_hom, companionMap₂Equiv_eqToHom C (Bicategory.Strict.assoc f g h)]
    have hcomp := (companionPseudofunctorOf C).map₂_associator
      (⟨f.hom⟩ : LocallyDiscrete.mk a.obj ⟶ LocallyDiscrete.mk b.obj)
      (⟨g.hom⟩ : LocallyDiscrete.mk b.obj ⟶ LocallyDiscrete.mk c.obj)
      (⟨h.hom⟩ : LocallyDiscrete.mk c.obj ⟶ LocallyDiscrete.mk d.obj)
    dsimp only [companionPseudofunctorOf, LocallyDiscrete.mkPseudofunctor,
      pseudofunctorOfIsLocallyDiscrete, LocallyDiscrete.comp_as] at hcomp
    exact hcomp
  map₂_left_unitor {a b} f := by
    rw [TightBicat.leftUnitor_hom, companionMap₂Equiv_eqToHom C (Bicategory.Strict.id_comp f)]
    have hcomp := (companionPseudofunctorOf C).map₂_left_unitor
      (⟨f.hom⟩ : LocallyDiscrete.mk a.obj ⟶ LocallyDiscrete.mk b.obj)
    dsimp only [companionPseudofunctorOf, LocallyDiscrete.mkPseudofunctor,
      pseudofunctorOfIsLocallyDiscrete, LocallyDiscrete.comp_as, LocallyDiscrete.id_as] at hcomp
    exact hcomp
  map₂_right_unitor {a b} f := by
    rw [TightBicat.rightUnitor_hom, companionMap₂Equiv_eqToHom C (Bicategory.Strict.comp_id f)]
    have hcomp := (companionPseudofunctorOf C).map₂_right_unitor
      (⟨f.hom⟩ : LocallyDiscrete.mk a.obj ⟶ LocallyDiscrete.mk b.obj)
    dsimp only [companionPseudofunctorOf, LocallyDiscrete.mkPseudofunctor,
      pseudofunctorOfIsLocallyDiscrete, LocallyDiscrete.comp_as, LocallyDiscrete.id_as] at hcomp
    exact hcomp

@[simp]
theorem toLooseBicatOf_obj (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : TightBicat D) :
    (toLooseBicatOf C).obj a = ⟨a.obj⟩ := (rfl)

@[simp]
theorem toLooseBicatOf_map (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : TightBicat D} (f : a ⟶ b) :
    (toLooseBicatOf C).map f = (C f.hom).loose := (rfl)

@[simp]
theorem toLooseBicatOf_map₂ (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : TightBicat D} {f g : a ⟶ b} (α : f ⟶ g) :
    (toLooseBicatOf C).map₂ α = companionMap₂Equiv (C f.hom) (C g.hom) α := (rfl)

@[simp]
theorem toLooseBicatOf_mapId (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : TightBicat D) :
    (toLooseBicatOf C).mapId a = Companion.idIso (C (𝟙 a.obj)) := (rfl)

@[simp]
theorem toLooseBicatOf_mapComp (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) :
    (toLooseBicatOf C).mapComp f g = Companion.compIso (C (f.hom ≫ g.hom)) (C f.hom) (C g.hom) :=
  (rfl)

theorem toLooseBicatOf_obj_bijective (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    Function.Bijective (toLooseBicatOf C).obj :=
  ⟨fun ⟨a⟩ ⟨b⟩ h => by cases h; rfl, fun ⟨a⟩ => ⟨⟨a⟩, rfl⟩⟩

instance toLooseBicatOf_full_mapFunctor (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    (a b : TightBicat D) :
    ((toLooseBicatOf C).mapFunctor a b).Full :=
  ⟨fun {f g} φ => ⟨(companionMap₂Equiv (C f.hom) (C g.hom)).symm φ,
    (companionMap₂Equiv (C f.hom) (C g.hom)).apply_symm_apply φ⟩⟩

instance toLooseBicatOf_faithful_mapFunctor (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    (a b : TightBicat D) :
    ((toLooseBicatOf C).mapFunctor a b).Faithful :=
  ⟨fun {f g} {_ _} h => (companionMap₂Equiv (C f.hom) (C g.hom)).injective h⟩

instance isProarrowEquipment_toLooseBicatOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    [HasConjoints D] :
    (toLooseBicatOf C).IsProarrowEquipment where
  bijective_obj := toLooseBicatOf_obj_bijective C
  full_mapFunctor := toLooseBicatOf_full_mapFunctor C
  faithful_mapFunctor := toLooseBicatOf_faithful_mapFunctor C
  isLeftAdjoint_map f :=
    Bicategory.IsLeftAdjoint.mk ((C f.hom).adjunction (Conjoint.choose f.hom))

/-- The canonical pseudofunctor `TightBicat D ⥤ᵖ LooseBicat D` sending each tight arrow to its
chosen companion. When `D` is an equipment, this is a proarrow equipment. -/
-- Exposed so `obj`, `map`, and `map₂` reduce in `ProarrowDouble (toLooseBicat D)`.
@[expose]
noncomputable def toLooseBicat (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] [HasCompanions D] :
    TightBicat D ⥤ᵖ LooseBicat D :=
  toLooseBicatOf Companion.choose

@[simp]
theorem toLooseBicat_obj [HasCompanions D] (a : TightBicat D) :
    (toLooseBicat D).obj a = ⟨a.obj⟩ := (rfl)

@[simp]
theorem toLooseBicat_map [HasCompanions D] {a b : TightBicat D} (f : a ⟶ b) :
    (toLooseBicat D).map f = (Companion.choose f.hom).loose := (rfl)

@[simp]
theorem toLooseBicat_map₂ [HasCompanions D] {a b : TightBicat D} {f g : a ⟶ b} (α : f ⟶ g) :
    (toLooseBicat D).map₂ α =
      companionMap₂Equiv (Companion.choose f.hom) (Companion.choose g.hom) α := (rfl)

@[simp]
theorem toLooseBicat_mapId [HasCompanions D] (a : TightBicat D) :
    (toLooseBicat D).mapId a = Companion.idIso (Companion.choose (𝟙 a.obj)) := (rfl)

@[simp]
theorem toLooseBicat_mapComp [HasCompanions D] {a b c : TightBicat D} (f : a ⟶ b) (g : b ⟶ c) :
    (toLooseBicat D).mapComp f g =
      Companion.compIso (Companion.choose (f.hom ≫ g.hom))
        (Companion.choose f.hom) (Companion.choose g.hom) := (rfl)

theorem toLooseBicat_obj_bijective [HasCompanions D] :
    Function.Bijective (toLooseBicat D).obj :=
  toLooseBicatOf_obj_bijective Companion.choose

instance toLooseBicat_full_mapFunctor [HasCompanions D] (a b : TightBicat D) :
    ((toLooseBicat D).mapFunctor a b).Full :=
  toLooseBicatOf_full_mapFunctor Companion.choose a b

instance toLooseBicat_faithful_mapFunctor [HasCompanions D] (a b : TightBicat D) :
    ((toLooseBicat D).mapFunctor a b).Faithful :=
  toLooseBicatOf_faithful_mapFunctor Companion.choose a b

instance isProarrowEquipment_toLooseBicat [IsEquipment D] :
    (toLooseBicat D).IsProarrowEquipment :=
  isProarrowEquipment_toLooseBicatOf Companion.choose

end Pseudofunctor

end TightBicat

end TauCeti
