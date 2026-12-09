/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Conjoint from a right adjoint of a companion

Conversely to `TauCeti.Companion.adjunction`, any right adjoint `r` of a companion
`F : Companion f` in `LooseBicat D` carries the structure of a conjoint of `f`
(`Companion.toConjoint`), and this construction is mutually inverse to `Companion.adjunction`.

## Main declarations

* `TauCeti.Companion.toConjoint`: constructs a conjoint of `f` from a right adjoint to `F.loose`
  in `LooseBicat D`.
* `TauCeti.Companion.toConjoint_adjunction` and `TauCeti.Companion.adjunction_toConjoint`:
  round-trip identities between `Companion.adjunction` and `Companion.toConjoint`.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem hcomp_cellId_vcomp {a b c c' c'' : D} (m : Loose a b)
    {n₁ : Loose b c} {n₂ : Loose b c'} {n₃ : Loose b c''}
    {g₁ : c ⟶ c'} {g₂ : c' ⟶ c''} {g₃ : c ⟶ c''}
    (α : Cell n₁ n₂ (𝟙 b) g₁) (β : Cell n₂ n₃ (𝟙 b) g₂)
    (hg : g₁ ≫ g₂ = g₃ := by cat_disch) :
    hcomp (cellId m) (vcomp α β (Category.id_comp _) hg) =
      vcomp (hcomp (cellId m) α) (hcomp (cellId m) β) (Category.id_comp _) hg := by
  have hi := PseudoDoubleCategory.interchange (cellId m) (cellId m) α β
    (Category.id_comp _) (Category.id_comp _) hg
  rwa [PseudoDoubleCategory.id_vcomp] at hi


private theorem hcomp_eq_vcomp_left {a₁ a₂ b c₁ c₂ : D}
    {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {n₁ : Loose b c₁} {n₂ : Loose b c₂}
    {f : a₁ ⟶ a₂} {h : c₁ ⟶ c₂}
    (α : Cell m₁ m₂ f (𝟙 b)) (β : Cell n₁ n₂ (𝟙 b) h) :
    hcomp α β = vcomp (hcomp (cellId m₁) β) (hcomp α (cellId n₂))
      (Category.id_comp _) (Category.comp_id _) := by
  have hi := PseudoDoubleCategory.interchange (cellId m₁) α β (cellId n₂)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id] at hi
  exact hi

private theorem hcomp_eq_vcomp_right {a₁ a₂ b c₁ c₂ : D}
    {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {n₁ : Loose b c₁} {n₂ : Loose b c₂}
    {f : a₁ ⟶ a₂} {h : c₁ ⟶ c₂}
    (α : Cell m₁ m₂ f (𝟙 b)) (β : Cell n₁ n₂ (𝟙 b) h) :
    hcomp α β = vcomp (hcomp α (cellId n₁)) (hcomp (cellId m₂) β)
      (Category.comp_id _) (Category.id_comp _) := by
  have hi := PseudoDoubleCategory.interchange α (cellId m₂) (cellId n₁) β
    (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  rw [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp] at hi
  exact hi

private theorem vcomp_hcomp_cellId_swap {a₁ a₂ b c₁ c₂ : D}
    {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {n₁ : Loose b c₁} {n₂ : Loose b c₂}
    {f : a₁ ⟶ a₂} {h : c₁ ⟶ c₂}
    (α : Cell m₁ m₂ f (𝟙 b)) (β : Cell n₁ n₂ (𝟙 b) h) :
    vcomp (hcomp (cellId m₁) β) (hcomp α (cellId n₂))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp α (cellId n₁)) (hcomp (cellId m₂) β)
        (Category.comp_id _) (Category.id_comp _) :=
  (hcomp_eq_vcomp_left α β).symm.trans (hcomp_eq_vcomp_right α β)

namespace Companion


/-! ### Conjoint from a right adjoint of a companion -/

private theorem bicat_left_triangle_cancel {a b : LooseBicat D} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (λ_ f).inv ≫ (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit) ≫ (ρ_ f).hom = 𝟙 f := by
  have hzig : Bicategory.leftZigzag adj.unit adj.counit =
      adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit := by
    dsimp [Bicategory.leftZigzag]; bicategory
  rw [← hzig, adj.left_triangle]; bicategory

private theorem bicat_right_triangle_cancel {a b : LooseBicat D} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (ρ_ g).inv ≫ (g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g) ≫ (λ_ g).hom = 𝟙 g := by
  have hzig : Bicategory.rightZigzag adj.unit adj.counit =
      g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g := by
    dsimp [Bicategory.rightZigzag]; bicategory
  rw [← hzig, adj.right_triangle]; bicategory

private theorem bicat_toConjoint_top {a b : D} {r : Loose b a} :
    vcomp (rightUnitorInv (looseId b ⊙ r)) (associator (looseId b) r (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId (looseId b)) (rightUnitorInv r) := by
  let b' : LooseBicat D := ⟨b⟩; let a' : LooseBicat D := ⟨a⟩
  let g' : b' ⟶ a' := r
  have h : (ρ_ (𝟙 b' ≫ g')).inv ≫ (α_ (𝟙 b') g' (𝟙 a')).hom = 𝟙 b' ◁ (ρ_ g').inv := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def] at h
  exact h

private theorem toConjoint_unit_vcomp_counit_bicat {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (leftUnitorInv F.loose)
        (vcomp (hcomp adj.unit (cellId F.loose))
          (vcomp (associator F.loose r F.loose)
            (vcomp (hcomp (cellId F.loose) adj.counit)
              (rightUnitor F.loose) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      cellId F.loose := by
  have h := bicat_left_triangle_cancel adj
  simpa only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] using h

private theorem toConjoint_unit_vcomp_counit_mid_step1 {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
          (Category.id_comp _) (Category.comp_id _))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) =
      let f' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := F.loose
      let r' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := r
      let fr := f' ≫ r'
      let rf := r' ≫ f'
      vcomp (hcomp adj.unit (cellId (looseId a)))
        (vcomp (hcomp (cellId fr) F.unit)
          (vcomp (associator F.loose r F.loose)
            (vcomp (hcomp F.counit (cellId rf))
              (hcomp (cellId (looseId b)) adj.counit) (Category.comp_id _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  let f' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := F.loose
  let r' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := r
  let fr := f' ≫ r'
  let rf := r' ≫ f'
  have ha0 :
      vcomp (vcomp (hcomp adj.unit (cellId (looseId a))) (hcomp (cellId fr) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (associator F.loose r F.loose)
            (vcomp (hcomp F.counit (cellId rf)) (hcomp (cellId (looseId b)) adj.counit)
              (Category.comp_id _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp adj.unit (cellId (looseId a)))
          (vcomp (hcomp (cellId fr) F.unit)
            (vcomp (associator F.loose r F.loose)
              (vcomp (hcomp F.counit (cellId rf)) (hcomp (cellId (looseId b)) adj.counit)
                (Category.comp_id _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [vcomp_hcomp_cellId_swap (m₁ := looseId a) adj.unit F.unit,
    vcomp_hcomp_cellId_swap (n₂ := looseId b) F.counit adj.counit, ha0]

private theorem toConjoint_unit_vcomp_counit_mid_aux {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
          (Category.id_comp _) (Category.comp_id _))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp
        (vcomp (hcomp adj.unit (cellId (looseId a)))
          (vcomp (vcomp (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a)))
              (associator (looseId b) r (looseId a)) (Category.comp_id _) (Category.id_comp _))
            (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) adj.counit) (Category.comp_id _) (Category.comp_id _) := by
  let f' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := F.loose
  let r' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := r
  let fr := f' ≫ r'
  let rf := r' ≫ f'
  have ha1 :
      vcomp (hcomp (cellId fr) F.unit) (vcomp (associator F.loose r F.loose)
          (hcomp F.counit (cellId rf)) (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (vcomp (hcomp (cellId fr) F.unit) (associator F.loose r F.loose)
            (Category.id_comp _) (Category.comp_id _))
          (hcomp F.counit (cellId rf)) (Category.id_comp _) (Category.comp_id _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have hcm1 : cellId (f' ≫ r') = hcomp (cellId F.loose) (cellId r) :=
    (PseudoDoubleCategory.hcomp_cellId F.loose r).symm
  have hswap :
      vcomp (hcomp (cellId F.loose) (hcomp (cellId r) F.unit)) (hcomp F.counit (cellId rf))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp F.counit (cellId (r ⊙ looseId a)))
          (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
          (Category.comp_id _) (Category.id_comp _) :=
    vcomp_hcomp_cellId_swap F.counit (hcomp (cellId r) F.unit)
  have ha2 :
      vcomp (associator F.loose r (looseId a)) (vcomp (hcomp F.counit (cellId (r ⊙ looseId a)))
          (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
          (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (vcomp (associator F.loose r (looseId a)) (hcomp F.counit (cellId (r ⊙ looseId a)))
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
          (Category.comp_id _) (Category.id_comp _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  rw [toConjoint_unit_vcomp_counit_mid_step1]
  dsimp only
  rw [← globular_vcomp_vcomp (α := associator F.loose r F.loose)
      (γ := hcomp (cellId (looseId b)) adj.counit),
    ← vcomp_vcomp_globular (α := hcomp (cellId fr) F.unit)
      (γ := hcomp (cellId (looseId b)) adj.counit), ha1, hcm1,
    PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId r) F.unit,
    PseudoDoubleCategory.vcomp_assoc (associator F.loose r (looseId a))
      (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
      (hcomp F.counit (cellId rf)) _ _ _ _ _ _ _ _,
    hswap, ha2, (PseudoDoubleCategory.hcomp_cellId r (looseId a)).symm,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId r) (cellId (looseId a))]
  · exact (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  all_goals simp

private theorem toConjoint_unit_vcomp_counit_mid {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
          (Category.id_comp _) (Category.comp_id _))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp
        (vcomp (hcomp (vcomp adj.unit (hcomp F.counit (cellId r))
            (Category.id_comp _) (Category.id_comp _)) (cellId (looseId a)))
          (associator (looseId b) r (looseId a)) (Category.comp_id _) (Category.id_comp _))
        (hcomp (cellId (looseId b))
          (vcomp (hcomp (cellId r) F.unit) adj.counit (Category.id_comp _) (Category.comp_id _)))
        (Category.comp_id _) (Category.id_comp _) := by
  let X₁ := hcomp adj.unit (cellId (looseId a))
  let X₂ := hcomp (hcomp F.counit (cellId r)) (cellId (looseId a))
  let X₃ := associator (looseId b) r (looseId a)
  let X₄ := hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit)
  let X₅ := hcomp (cellId (looseId b)) adj.counit
  have ha3 : vcomp X₁ (vcomp (vcomp X₂ X₃ (Category.comp_id _) (Category.id_comp _)) X₄
      (Category.comp_id _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp X₁ (vcomp X₂ X₃ (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _)) X₄ (Category.comp_id _) (Category.id_comp _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have ha4 : vcomp X₁ (vcomp X₂ X₃ (Category.comp_id _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _)) X₃
        (Category.comp_id _) (Category.id_comp _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have ha5 : vcomp (vcomp (vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _)) X₃
        (Category.comp_id _) (Category.id_comp _)) X₄ (Category.comp_id _) (Category.id_comp _))
      X₅ (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _)) X₃
        (Category.comp_id _) (Category.id_comp _))
        (vcomp X₄ X₅ (Category.id_comp _) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [toConjoint_unit_vcomp_counit_mid_aux, ha3, ha4, ha5]
  dsimp [X₁, X₂, X₃, X₄, X₅]
  rw [← PseudoDoubleCategory.interchange adj.unit (hcomp F.counit (cellId r)) (cellId (looseId a))
      (cellId (looseId a)) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← hcomp_cellId_vcomp (looseId b) (hcomp (cellId r) F.unit) adj.counit (Category.comp_id _)]

private theorem toConjoint_unit_vcomp_counit_top_bot {a b : D} {f : a ⟶ b} {r : Loose b a}
    (U : Cell (looseId a) (looseId b ⊙ r) f (𝟙 a))
    (C : Cell (r ⊙ looseId a) (looseId b) (𝟙 b) f) :
    vcomp (leftUnitorInv (looseId a))
        (vcomp
          (vcomp (hcomp U (cellId (looseId a)))
            (associator (looseId b) r (looseId a)) (Category.comp_id _) (Category.id_comp _))
          (vcomp (hcomp (cellId (looseId b)) C) (rightUnitor (looseId b))
            (Category.id_comp _) (Category.comp_id _))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp U (leftUnitor r) (Category.comp_id _) (Category.comp_id _))
        (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hu :
      vcomp U (rightUnitorInv (looseId b ⊙ r)) (Category.comp_id _) (Category.comp_id _) =
        vcomp (rightUnitorInv (looseId a)) (hcomp U (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using PseudoDoubleCategory.rightUnitorInv_naturality U
  have hc :
      vcomp (hcomp (cellId (looseId b)) (vcomp (rightUnitorInv r) C
          (Category.id_comp _) (Category.id_comp _))) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (leftUnitor r) (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.leftUnitor_naturality
        (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
  rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← leftUnitor_looseId_eq_rightUnitor_looseId,
    vcomp_globular_vcomp (α := hcomp U (cellId (looseId a)))
      (β := associator (looseId b) r (looseId a)),
    ← globular_vcomp_vcomp (α := rightUnitorInv (looseId a)) (β := hcomp U (cellId (looseId a))),
    ← hu, vcomp_globular_vcomp (α := U),
    ← globular_vcomp_vcomp (α := rightUnitorInv (looseId b ⊙ r))
      (β := associator (looseId b) r (looseId a)),
    bicat_toConjoint_top,
    ← vcomp_vcomp_globular (α := hcomp (cellId (looseId b)) (rightUnitorInv r))
      (γ := leftUnitor (looseId b)),
    ← hcomp_cellId_vcomp (looseId b) (rightUnitorInv r) C (Category.id_comp _),
    hc, ← vcomp_globular_vcomp (α := U) (β := leftUnitor r)]

private theorem toConjoint_unit_vcomp_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
        (vcomp adj.unit
          (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          adj.counit (Category.comp_id _) (Category.comp_id _))
        (Category.comp_id f) (Category.id_comp f) =
      unitCell f := by
  have hf1 :
      vcomp F.unit (leftUnitorInv F.loose) (Category.id_comp _) (Category.comp_id _) =
        vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
          (Category.id_comp _) (Category.id_comp _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.leftUnitorInv_naturality F.unit
  have hf2 :
      vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp F.counit (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.rightUnitor_naturality F.counit).symm
  let c₁ := hcomp adj.unit (cellId F.loose)
  let c₂ := associator F.loose r F.loose
  let c₃ := hcomp (cellId F.loose) adj.counit
  let mid := vcomp c₁ (vcomp c₂ (vcomp c₃ (rightUnitor F.loose)
    (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _))
    (Category.id_comp _) (Category.id_comp _)
  have hrw :
      vcomp F.unit (vcomp (leftUnitorInv F.loose) mid (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.comp_id _) = F.unit := by
    rw [toConjoint_unit_vcomp_counit_bicat F adj, PseudoDoubleCategory.vcomp_id]
  have ha_step :
      vcomp (vcomp (hcomp (cellId (looseId a)) F.unit) mid (Category.id_comp _)
          (Category.comp_id _)) F.counit (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp (cellId (looseId a)) F.unit) (vcomp mid F.counit
          (Category.id_comp _) (Category.comp_id _)) (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  conv_rhs =>
    rw [← F.unit_vcomp_counit, ← hrw,
      ← vcomp_vcomp_globular (α := F.unit) (β := leftUnitorInv F.loose), hf1,
      globular_vcomp_vcomp (α := leftUnitorInv (looseId a))
        (β := hcomp (cellId (looseId a)) F.unit),
      globular_vcomp_vcomp (α := leftUnitorInv (looseId a)) (γ := F.counit), ha_step,
      globular_vcomp_vcomp (α := c₁) (γ := F.counit),
      globular_vcomp_vcomp (α := c₂) (γ := F.counit),
      globular_vcomp_vcomp (α := c₃) (γ := F.counit), hf2,
      ← globular_vcomp_vcomp (α := c₃) (γ := rightUnitor (looseId b)),
      ← globular_vcomp_vcomp (α := c₂) (γ := rightUnitor (looseId b)),
      ← globular_vcomp_vcomp (α := c₁) (γ := rightUnitor (looseId b)),
      ← vcomp_vcomp_globular (α := hcomp (cellId (looseId a)) F.unit)
        (γ := rightUnitor (looseId b)),
      ← vcomp_globular_vcomp (α := hcomp (cellId (looseId a)) F.unit) (β := c₁)]
    dsimp only [c₁, c₂, c₃]
    rw [toConjoint_unit_vcomp_counit_mid F adj,
      vcomp_vcomp_globular (γ := rightUnitor (looseId b))]
  rw [toConjoint_unit_vcomp_counit_top_bot, ← globular_vcomp_vcomp (α := adj.unit),
    globular_vcomp_vcomp (α := rightUnitorInv r)]

private theorem bicat_toConjoint_hcomp_coh {a b : LooseBicat D} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (ρ_ g).inv ≫
      ((ρ_ g).inv ▷ 𝟙 a ≫ (g ≫ 𝟙 a) ◁ adj.unit) ≫
      ((α_ g (𝟙 a) (f ≫ g)).hom ≫ g ◁ (α_ (𝟙 a) f g).inv) ≫
      (g ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g) ≫
      (g ◁ (α_ f (𝟙 b) g).hom ≫ (α_ g f (𝟙 b ≫ g)).inv) ≫
      (adj.counit ▷ (𝟙 b ≫ g) ≫ 𝟙 b ◁ (λ_ g).hom) ≫ (λ_ g).hom = 𝟙 g := by
  have hpre :
      (ρ_ g).inv ≫
        ((ρ_ g).inv ▷ 𝟙 a ≫ (g ≫ 𝟙 a) ◁ adj.unit) ≫
        ((α_ g (𝟙 a) (f ≫ g)).hom ≫ g ◁ (α_ (𝟙 a) f g).inv) ≫
        (g ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g) ≫
        (g ◁ (α_ f (𝟙 b) g).hom ≫ (α_ g f (𝟙 b ≫ g)).inv) ≫
        (adj.counit ▷ (𝟙 b ≫ g) ≫ 𝟙 b ◁ (λ_ g).hom) ≫ (λ_ g).hom =
      (ρ_ g).inv ≫ (g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g) ≫ (λ_ g).hom := by
    bicategory
  rw [hpre, bicat_right_triangle_cancel adj]

private theorem toConjoint_hcomp_counit_unit_bicat {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (rightUnitorInv r)
        (vcomp (hcomp (rightUnitorInv r) (cellId (looseId a)))
          (vcomp (hcomp (cellId (r ⊙ looseId a)) adj.unit)
            (vcomp (associator r (looseId a) (F.loose ⊙ r))
              (vcomp (hcomp (cellId r) (associatorInv (looseId a) F.loose r))
                (vcomp (hcomp (cellId r) (hcomp (vcomp (leftUnitor F.loose)
                    (rightUnitorInv F.loose) (Category.id_comp _) (Category.id_comp _))
                      (cellId r)))
                  (vcomp (hcomp (cellId r) (associator F.loose (looseId b) r))
                    (vcomp (associatorInv r F.loose (looseId b ⊙ r))
                      (vcomp (hcomp adj.counit (cellId (looseId b ⊙ r)))
                        (vcomp (hcomp (cellId (looseId b)) (leftUnitor r))
                          (leftUnitor r) (Category.id_comp _) (Category.id_comp _))
                        (Category.id_comp _) (Category.id_comp _))
                      (Category.id_comp _) (Category.id_comp _))
                    (Category.id_comp _) (Category.id_comp _))
                  (Category.id_comp _) (Category.id_comp _))
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      cellId r := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let g' : b' ⟶ a' := r
  let ia : a' ⟶ a' := looseId a; let ib : b' ⟶ b' := looseId b
  have h : (ρ_ g').inv ≫
      ((ρ_ g').inv ▷ ia ≫ (g' ⊙ ia) ◁ adj.unit) ≫
      ((α_ g' ia (f' ⊙ g')).hom ≫ g' ◁ (α_ ia f' g').inv) ≫
      (g' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ g') ≫
      (g' ◁ (α_ f' ib g').hom ≫ (α_ g' f' (ib ⊙ g')).inv) ≫
      (adj.counit ▷ (ib ⊙ g') ≫ ib ◁ (λ_ g').hom) ≫ (λ_ g').hom = 𝟙 g' :=
    bicat_toConjoint_hcomp_coh adj
  simp only [a', b', f', g', ia, ib, LooseBicat.hom_id_def, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

private theorem toConjoint_hcomp_counit_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
        (vcomp (rightUnitorInv r)
          (hcomp
            (vcomp
              (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
                (Category.id_comp _) (Category.id_comp _))
              adj.counit (Category.comp_id _) (Category.comp_id _))
            (vcomp adj.unit
              (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
                (Category.comp_id _) (Category.comp_id _))
              (Category.id_comp _) (Category.id_comp _)))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor r) (Category.id_comp _) (Category.id_comp _) =
      cellId r := by
  have ha :
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _)) adj.counit
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (rightUnitorInv r)
          (vcomp (hcomp (cellId r) F.unit) adj.counit (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [ha,
    PseudoDoubleCategory.interchange (rightUnitorInv r) _ adj.unit _
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.interchange (hcomp (cellId r) F.unit) adj.counit
      (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.comp_id _) (Category.comp_id f) (Category.comp_id _)]
  have hmid :
      hcomp (hcomp (cellId r) F.unit) (hcomp F.counit (cellId r)) =
        vcomp
          (vcomp (associator r (looseId a) (F.loose ⊙ r))
            (hcomp (cellId r) (associatorInv (looseId a) F.loose r))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId r) (hcomp (hcomp F.unit F.counit) (cellId r)))
            (vcomp (hcomp (cellId r) (associator F.loose (looseId b) r))
              (associatorInv r F.loose (looseId b ⊙ r))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    rw [hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r)),
      hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
      hcomp_cellId_vcomp, hcomp_cellId_vcomp]
    simp only [← Globular.comp_def, Globular.comp_assoc]
  rw [hmid, F.hcomp_unit_counit,
    hcomp_eq_vcomp_right (m₂ := r ⊙ looseId a) (n₁ := looseId a) (rightUnitorInv r) adj.unit,
    hcomp_eq_vcomp_right (m₂ := looseId b) (n₁ := looseId b ⊙ r) adj.counit (leftUnitor r)]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  simpa only [← Globular.comp_def, Globular.comp_assoc] using
    toConjoint_hcomp_counit_unit_bicat F adj

/-- Construct a conjoint of `f` from a companion `F : Companion f` and a right adjoint `r` of
`F.loose` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `toConjoint_loose = r` definitionally in dependent types.
@[expose] def toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  unit := vcomp adj.unit
    (vcomp (hcomp F.counit (cellId r)) (leftUnitor r) (Category.comp_id _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp
    (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
    adj.counit (Category.comp_id _) (Category.comp_id _)
  unit_vcomp_counit := by exact toConjoint_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact toConjoint_hcomp_counit_unit F adj

@[simp]
theorem toConjoint_loose {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).loose = r := (rfl)

@[simp]
theorem toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).unit = vcomp adj.unit
      (vcomp (hcomp F.counit (cellId r)) (leftUnitor r) (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).counit = vcomp
      (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := (rfl)

/-- Constructing a conjoint from `F.adjunction G` recovers `G`. -/
@[simp]
theorem toConjoint_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.toConjoint (F.adjunction G) = G := by
  refine Conjoint.ext_of_unit (hl := rfl) (heq_of_eq ?_)
  rw [toConjoint_unit, adjunction_unit]
  have ha1 :
      vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (leftUnitorInv (looseId a))
          (vcomp (hcomp F.unit G.unit)
            (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
              (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  have ha2 :
      vcomp (hcomp F.unit G.unit)
          (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (vcomp (hcomp F.unit G.unit) (hcomp F.counit (cellId G.loose))
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.comp_id _) (Category.id_comp _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have hnat :
      vcomp (leftUnitorInv (looseId a)) (hcomp (unitCell f) G.unit)
          (Category.id_comp _) (Category.id_comp _) =
        vcomp G.unit (leftUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.leftUnitorInv_naturality G.unit).symm
  rw [ha1, ha2, ← PseudoDoubleCategory.interchange F.unit F.counit G.unit (cellId G.loose)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (hcomp (unitCell f) G.unit) (leftUnitor G.loose)
      (Category.id_comp _) (Category.id_comp _),
    hnat, PseudoDoubleCategory.vcomp_assoc G.unit (leftUnitorInv G.loose) (leftUnitor G.loose)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
  simp
  rfl

private theorem bicat_adjunction_toConjoint_unit {a b : LooseBicat D}
    (f : a ⟶ b) (g : b ⟶ a) :
    (λ_ (f ≫ g)).inv ≫ (α_ (𝟙 a) f g).inv ≫
        ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g ≫ (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom =
      𝟙 (f ≫ g) := by
  bicategory

private theorem adjunction_toConjoint_unit_split {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp F.unit (vcomp adj.unit (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _)) (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (cellId (looseId a)) adj.unit)
        (vcomp (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have htop_f : F.unit = vcomp (cellId (looseId a)) F.unit
      (Category.id_comp _) (Category.id_comp _) := (PseudoDoubleCategory.id_vcomp _).symm
  have hbot_f : F.unit = vcomp F.unit (cellId F.loose)
      (Category.comp_id _) (Category.comp_id _) := (PseudoDoubleCategory.vcomp_id _).symm
  have hbot_mid :
      hcomp F.unit (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id _) (Category.comp_id _)) =
        vcomp (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))
          (Category.comp_id _) (Category.id_comp _) := by
    conv_lhs => rw [hbot_f]
    exact PseudoDoubleCategory.interchange F.unit (cellId F.loose)
      (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
  conv_lhs => rw [htop_f]
  rw [PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit adj.unit
      (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hbot_mid]

private theorem adjunction_toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).unit = adj.unit := by
  have hnat :
      vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) adj.unit)
          (Category.id_comp _) (Category.id_comp _) =
        vcomp adj.unit (leftUnitorInv (F.loose ⊙ r))
          (Category.comp_id _) (Category.comp_id _) :=
    have h0 := (PseudoDoubleCategory.leftUnitorInv_naturality adj.unit).symm
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [adjunction_unit]
  dsimp only [toConjoint]
  rw [adjunction_toConjoint_unit_split F adj,
    ← globular_vcomp_vcomp (α := leftUnitorInv (looseId a))
      (β := hcomp (cellId (looseId a)) adj.unit),
    hnat, hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let g' : b' ⟶ a' := r
  have h : (adj.unit : 𝟙 a' ⟶ f' ≫ g') ≫
      (λ_ (f' ≫ g')).inv ≫ (α_ (𝟙 a') f' g').inv ≫
        ((λ_ f').hom ≫ (ρ_ f').inv) ▷ g' ≫ (α_ f' (𝟙 b') g').hom ≫ f' ◁ (λ_ g').hom =
      adj.unit := by
    rw [bicat_adjunction_toConjoint_unit f' g', Category.comp_id]
  simp only [a', b', f', g', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

private theorem bicat_adjunction_toConjoint_counit {a b : LooseBicat D}
    (f : a ⟶ b) (g : b ⟶ a) :
    (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 a) f).hom ≫
        g ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ g f (𝟙 b)).inv ≫ (ρ_ (g ≫ f)).hom =
      𝟙 (g ≫ f) := by
  bicategory

private theorem adjunction_toConjoint_counit_split {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _)) adj.counit
        (Category.comp_id _) (Category.comp_id _)) F.counit =
      vcomp
        (vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
          (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.comp_id _))
        (hcomp adj.counit (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _) := by
  have htop_f : F.counit = vcomp (cellId F.loose) F.counit
      (Category.id_comp _) (Category.id_comp _) := (PseudoDoubleCategory.id_vcomp _).symm
  have hbot_f : F.counit = vcomp F.counit (cellId (looseId b))
      (Category.comp_id _) (Category.comp_id _) := (PseudoDoubleCategory.vcomp_id _).symm
  have htop_mid :
      hcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _)) F.counit =
        vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
          (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.comp_id _) := by
    conv_lhs => rw [htop_f]
    exact PseudoDoubleCategory.interchange (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (cellId F.loose) F.counit (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  conv_lhs => rw [hbot_f]
  rw [PseudoDoubleCategory.interchange
      (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
      adj.counit F.counit (cellId (looseId b))
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _), htop_mid]

private theorem adjunction_toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).counit = adj.counit := by
  have hnat :
      vcomp (hcomp adj.counit (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (rightUnitor (r ⊙ F.loose)) adj.counit
          (Category.id_comp _) (Category.id_comp _) :=
    have h0 := PseudoDoubleCategory.rightUnitor_naturality adj.counit
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [adjunction_counit]
  dsimp only [toConjoint]
  rw [adjunction_toConjoint_counit_split F adj,
    leftUnitor_looseId_eq_rightUnitor_looseId,
    vcomp_vcomp_globular (β := hcomp adj.counit (cellId (looseId b)))
      (γ := rightUnitor (looseId b)), hnat,
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit, F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let g' : b' ⟶ a' := r
  have h : ((ρ_ g').inv ▷ f' ≫ (α_ g' (𝟙 a') f').hom ≫
        g' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ g' f' (𝟙 b')).inv ≫
        (ρ_ (g' ≫ f')).hom) ≫ (adj.counit : g' ≫ f' ⟶ 𝟙 b') = adj.counit := by
    rw [bicat_adjunction_toConjoint_counit f' g', Category.id_comp]
  simp only [a', b', f', g', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

/-- Forming the companion–conjoint adjunction for `F.toConjoint adj` recovers `adj`. -/
@[simp]
theorem adjunction_toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (F.toConjoint adj) = adj := by
  ext
  · exact adjunction_toConjoint_unit F adj
  · exact adjunction_toConjoint_counit F adj

end Companion

end

end TauCeti
