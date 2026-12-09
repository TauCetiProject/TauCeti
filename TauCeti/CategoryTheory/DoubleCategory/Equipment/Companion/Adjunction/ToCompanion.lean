/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Companion from a left adjoint of a conjoint

Conversely to `TauCeti.Companion.adjunction`, any left adjoint `l` of a conjoint `G : Conjoint f`
in `LooseBicat D` carries the structure of a companion of `f` (`Conjoint.toCompanion`), and this
construction is mutually inverse to `Companion.adjunction`.

## Main declarations

* `TauCeti.Conjoint.toCompanion`: constructs a companion of `f` from a left adjoint to `G.loose`
  in `LooseBicat D`.
* `TauCeti.Conjoint.toCompanion_adjunction` and `TauCeti.Conjoint.adjunction_toCompanion`:
  round-trip identities between `Companion.adjunction` and `Conjoint.toCompanion`.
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

private theorem hcomp_vcomp_cellId {a a' a'' b c : D}
    {m₁ : Loose a b} {m₂ : Loose a' b} {m₃ : Loose a'' b}
    {f₁ : a ⟶ a'} {f₂ : a' ⟶ a''} {f₃ : a ⟶ a''}
    (α : Cell m₁ m₂ f₁ (𝟙 b)) (β : Cell m₂ m₃ f₂ (𝟙 b)) (n : Loose b c)
    (hf : f₁ ≫ f₂ = f₃ := by cat_disch) :
    hcomp (vcomp α β hf (Category.id_comp _)) (cellId n) =
      vcomp (hcomp α (cellId n)) (hcomp β (cellId n)) hf (Category.id_comp _) := by
  have hi := PseudoDoubleCategory.interchange α β (cellId n) (cellId n)
    hf (Category.id_comp _) (Category.id_comp _)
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

namespace Conjoint

/-! ### Companion from a left adjoint of a conjoint -/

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

private theorem bicat_toCompanion_top {a b : D} {l : Loose a b} :
    vcomp (leftUnitorInv (l ⊙ looseId b)) (associatorInv (looseId a) l (looseId b))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (leftUnitorInv l) (cellId (looseId b)) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let l' : a' ⟶ b' := l
  have h : (λ_ (l' ≫ 𝟙 b')).inv ≫ (α_ (𝟙 a') l' (𝟙 b')).inv = (λ_ l').inv ▷ 𝟙 b' := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def] at h
  exact h

private theorem toCompanion_unit_vcomp_counit_bicat {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (rightUnitorInv G.loose)
        (vcomp (hcomp (cellId G.loose) adj.unit)
          (vcomp (associatorInv G.loose l G.loose)
            (vcomp (hcomp adj.counit (cellId G.loose))
              (leftUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      cellId G.loose := by
  have h := bicat_right_triangle_cancel adj
  simpa only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def,
    LooseBicat.rightUnitor_inv, LooseBicat.leftUnitor_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] using h

private theorem toCompanion_unit_vcomp_counit_mid_step1 {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (hcomp G.unit (cellId (looseId a))) (hcomp (cellId G.loose) adj.unit)
          (Category.comp_id _) (Category.id_comp _))
        (vcomp (associatorInv G.loose l G.loose)
          (vcomp (hcomp adj.counit (cellId G.loose)) (hcomp (cellId (looseId b)) G.counit)
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) =
      let l' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := l
      let g' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := G.loose
      let lG := l' ≫ g'
      let Gl := g' ≫ l'
      vcomp (hcomp (cellId (looseId a)) adj.unit)
        (vcomp (hcomp G.unit (cellId lG))
          (vcomp (associatorInv G.loose l G.loose)
            (vcomp (hcomp (cellId Gl) G.counit)
              (hcomp adj.counit (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  let l' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := l
  let g' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := G.loose
  let lG := l' ≫ g'
  let Gl := g' ≫ l'
  have htop :
      vcomp (hcomp G.unit (cellId (looseId a))) (hcomp (cellId G.loose) adj.unit)
          (Category.comp_id _) (Category.id_comp _) =
        vcomp (hcomp (cellId (looseId a)) adj.unit) (hcomp G.unit (cellId lG))
          (Category.id_comp _) (Category.id_comp _) :=
    (vcomp_hcomp_cellId_swap G.unit adj.unit).symm
  have hbot :
      vcomp (hcomp adj.counit (cellId G.loose)) (hcomp (cellId (looseId b)) G.counit)
          (Category.comp_id _) (Category.id_comp _) =
        vcomp (hcomp (cellId Gl) G.counit) (hcomp adj.counit (cellId (looseId b)))
          (Category.id_comp _) (Category.comp_id _) :=
    (vcomp_hcomp_cellId_swap adj.counit G.counit).symm
  have ha0 :
      vcomp (vcomp (hcomp (cellId (looseId a)) adj.unit) (hcomp G.unit (cellId lG))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (associatorInv G.loose l G.loose)
            (vcomp (hcomp (cellId Gl) G.counit) (hcomp adj.counit (cellId (looseId b)))
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _) =
        vcomp (hcomp (cellId (looseId a)) adj.unit)
          (vcomp (hcomp G.unit (cellId lG))
            (vcomp (associatorInv G.loose l G.loose)
              (vcomp (hcomp (cellId Gl) G.counit) (hcomp adj.counit (cellId (looseId b)))
                (Category.id_comp _) (Category.comp_id _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [htop, hbot, ha0]

private theorem toCompanion_unit_vcomp_counit_mid_aux {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (hcomp G.unit (cellId (looseId a))) (hcomp (cellId G.loose) adj.unit)
          (Category.comp_id _) (Category.id_comp _))
        (vcomp (associatorInv G.loose l G.loose)
          (vcomp (hcomp adj.counit (cellId G.loose)) (hcomp (cellId (looseId b)) G.counit)
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) =
      vcomp
        (vcomp (hcomp (cellId (looseId a)) adj.unit)
          (vcomp (vcomp (hcomp (cellId (looseId a)) (hcomp (cellId l) G.counit))
              (associatorInv (looseId a) l (looseId b)) (Category.id_comp _) (Category.comp_id _))
            (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp adj.counit (cellId (looseId b))) (Category.comp_id _) (Category.comp_id _) := by
  let l' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := l
  let g' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := G.loose
  let lG := l' ≫ g'
  let Gl := g' ≫ l'
  have ha1 :
      vcomp (hcomp G.unit (cellId lG)) (vcomp (associatorInv G.loose l G.loose)
          (hcomp (cellId Gl) G.counit) (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _) =
        vcomp (vcomp (hcomp G.unit (cellId lG)) (associatorInv G.loose l G.loose)
            (Category.comp_id _) (Category.id_comp _))
          (hcomp (cellId Gl) G.counit) (Category.comp_id _) (Category.id_comp _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have hcm1 : cellId (l' ≫ g') = hcomp (cellId l) (cellId G.loose) :=
    (PseudoDoubleCategory.hcomp_cellId l G.loose).symm
  have hswap :
      vcomp (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
          (hcomp (cellId Gl) G.counit) (Category.comp_id _) (Category.id_comp _) =
        vcomp (hcomp (cellId (looseId a ⊙ l)) G.counit)
          (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b)))
          (Category.id_comp _) (Category.comp_id _) :=
    (vcomp_hcomp_cellId_swap (hcomp G.unit (cellId l)) G.counit).symm
  have ha2 :
      vcomp (associatorInv (looseId a) l G.loose)
          (vcomp (hcomp (cellId (looseId a ⊙ l)) G.counit)
            (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (vcomp (associatorInv (looseId a) l G.loose)
            (hcomp (cellId (looseId a ⊙ l)) G.counit)
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b)))
          (Category.id_comp _) (Category.comp_id _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  rw [toCompanion_unit_vcomp_counit_mid_step1]
  dsimp only
  rw [← globular_vcomp_vcomp (α := associatorInv G.loose l G.loose)
      (γ := hcomp adj.counit (cellId (looseId b))),
    ← vcomp_vcomp_globular (α := hcomp G.unit (cellId lG))
      (γ := hcomp adj.counit (cellId (looseId b))), ha1, hcm1,
    PseudoDoubleCategory.associatorInv_naturality G.unit (cellId l) (cellId G.loose),
    PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) l G.loose)
      (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
      (hcomp (cellId Gl) G.counit) _ _ _ _ _ _ _ _,
    hswap, ha2, (PseudoDoubleCategory.hcomp_cellId (looseId a) l).symm,
    ← PseudoDoubleCategory.associatorInv_naturality (cellId (looseId a)) (cellId l) G.counit]
  · exact (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  all_goals simp

private theorem toCompanion_unit_vcomp_counit_mid {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (hcomp G.unit (cellId (looseId a))) (hcomp (cellId G.loose) adj.unit)
          (Category.comp_id _) (Category.id_comp _))
        (vcomp (associatorInv G.loose l G.loose)
          (vcomp (hcomp adj.counit (cellId G.loose)) (hcomp (cellId (looseId b)) G.counit)
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) =
      vcomp
        (hcomp (cellId (looseId a))
          (vcomp adj.unit (hcomp (cellId l) G.counit) (Category.id_comp _) (Category.id_comp _)))
        (vcomp (associatorInv (looseId a) l (looseId b))
          (hcomp (vcomp (hcomp G.unit (cellId l)) adj.counit
              (Category.comp_id _) (Category.id_comp _)) (cellId (looseId b)))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) := by
  let X₁ := hcomp (cellId (looseId a)) adj.unit
  let X₂ := hcomp (cellId (looseId a)) (hcomp (cellId l) G.counit)
  let X₃ := associatorInv (looseId a) l (looseId b)
  let X₄ := hcomp (hcomp G.unit (cellId l)) (cellId (looseId b))
  let X₅ := hcomp adj.counit (cellId (looseId b))
  have ha2b : vcomp (vcomp X₂ X₃ (Category.id_comp _) (Category.comp_id _)) X₄
      (Category.id_comp _) (Category.comp_id _) =
      vcomp X₂ (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  have ha3 : vcomp X₁ (vcomp X₂ (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.comp_id _)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _))
        (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have ha4 : vcomp (vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _))
        (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _))
      X₅ (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp X₁ X₂ (Category.id_comp _) (Category.id_comp _))
        (vcomp (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _))
          X₅ (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  have ha5 : vcomp (vcomp X₃ X₄ (Category.id_comp _) (Category.comp_id _)) X₅
      (Category.comp_id _) (Category.comp_id _) =
      vcomp X₃ (vcomp X₄ X₅ (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [toCompanion_unit_vcomp_counit_mid_aux, ha2b, ha3, ha4, ha5]
  dsimp [X₁, X₂, X₃, X₄, X₅]
  rw [← hcomp_cellId_vcomp (looseId a) adj.unit (hcomp (cellId l) G.counit) (Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hcomp G.unit (cellId l)) adj.counit
      (cellId (looseId b)) (cellId (looseId b))
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem toCompanion_unit_vcomp_counit_top_bot_assoc {a b : D} {f : a ⟶ b}
    {l : Loose a b} (U : Cell (looseId a) (l ⊙ looseId b) (𝟙 a) f)
    (C : Cell (looseId a ⊙ l) (looseId b) f (𝟙 b)) :
    vcomp (leftUnitorInv (looseId a))
        (vcomp
          (vcomp (hcomp (cellId (looseId a)) U)
            (vcomp (associatorInv (looseId a) l (looseId b))
              (hcomp C (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.comp_id _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) U)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (associatorInv (looseId a) l (looseId b))
            (hcomp C (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) := by
  have hh :
      vcomp
          (vcomp (hcomp (cellId (looseId a)) U)
            (vcomp (associatorInv (looseId a) l (looseId b))
              (hcomp C (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.comp_id _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) =
        vcomp (hcomp (cellId (looseId a)) U)
          (vcomp
            (vcomp (associatorInv (looseId a) l (looseId b))
              (hcomp C (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
            (rightUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  rw [congrArg (vcomp (leftUnitorInv (looseId a)) · (Category.id_comp _) (Category.id_comp _)) hh]
  exact (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm

private theorem toCompanion_unit_vcomp_counit_top_bot {a b : D} {f : a ⟶ b} {l : Loose a b}
    (U : Cell (looseId a) (l ⊙ looseId b) (𝟙 a) f)
    (C : Cell (looseId a ⊙ l) (looseId b) f (𝟙 b)) :
    vcomp (rightUnitorInv (looseId a))
        (vcomp
          (vcomp (hcomp (cellId (looseId a)) U)
            (vcomp (associatorInv (looseId a) l (looseId b))
              (hcomp C (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.comp_id _))
          (leftUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp U (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
        (vcomp (leftUnitorInv l) C (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) := by
  have hu :
      vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) U)
          (Category.id_comp _) (Category.id_comp _) =
        vcomp U (leftUnitorInv (l ⊙ looseId b)) (Category.id_comp _) (Category.comp_id _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.leftUnitorInv_naturality U).symm
  have hc :
      vcomp (hcomp (vcomp (leftUnitorInv l) C (Category.id_comp _) (Category.comp_id _))
          (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (rightUnitor l) (vcomp (leftUnitorInv l) C (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.rightUnitor_naturality
        (vcomp (leftUnitorInv l) C (Category.id_comp _) (Category.comp_id _))
  rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    leftUnitor_looseId_eq_rightUnitor_looseId, toCompanion_unit_vcomp_counit_top_bot_assoc,
    hu, vcomp_globular_vcomp (α := U),
    vcomp_vcomp_globular (α := associatorInv (looseId a) l (looseId b))
      (γ := rightUnitor (looseId b)),
    ← globular_vcomp_vcomp (α := leftUnitorInv (l ⊙ looseId b))
      (β := associatorInv (looseId a) l (looseId b)),
    bicat_toCompanion_top,
    ← vcomp_vcomp_globular (α := hcomp (leftUnitorInv l) (cellId (looseId b)))
      (γ := rightUnitor (looseId b)),
    ← hcomp_vcomp_cellId (leftUnitorInv l) C (looseId b),
    hc, ← vcomp_globular_vcomp (α := U) (β := rightUnitor l)]

private theorem toCompanion_unit_vcomp_counit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp
        (vcomp adj.unit
          (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
            (Category.id_comp _) (Category.id_comp _))
          adj.counit (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp f) (Category.comp_id f) =
      unitCell f := by
  have hg1 :
      vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.id_comp _) =
        vcomp (rightUnitorInv (looseId a)) (hcomp G.unit (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.rightUnitorInv_naturality G.unit
  have hg2 :
      vcomp (leftUnitor G.loose) G.counit (Category.id_comp _) (Category.id_comp _) =
        vcomp (hcomp (cellId (looseId b)) G.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.comp_id _) := by
    simpa [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.leftUnitor_naturality G.counit).symm
  let c₁ := hcomp (cellId G.loose) adj.unit
  let c₂ := associatorInv G.loose l G.loose
  let c₃ := hcomp adj.counit (cellId G.loose)
  let mid := vcomp c₁ (vcomp c₂ (vcomp c₃ (leftUnitor G.loose)
    (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _))
    (Category.id_comp _) (Category.id_comp _)
  have hrw :
      vcomp G.unit (vcomp (rightUnitorInv G.loose) mid (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _) = G.unit := by
    rw [toCompanion_unit_vcomp_counit_bicat G adj, PseudoDoubleCategory.vcomp_id]
  have ha_step :
      vcomp (vcomp (hcomp G.unit (cellId (looseId a))) mid (Category.comp_id _)
          (Category.id_comp _)) G.counit (Category.comp_id _) (Category.id_comp _) =
        vcomp (hcomp G.unit (cellId (looseId a))) (vcomp mid G.counit
          (Category.id_comp _) (Category.id_comp _)) (Category.comp_id _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  conv_rhs =>
    rw [← G.unit_vcomp_counit, ← hrw,
      ← vcomp_vcomp_globular (α := G.unit) (β := rightUnitorInv G.loose), hg1,
      globular_vcomp_vcomp (α := rightUnitorInv (looseId a))
        (β := hcomp G.unit (cellId (looseId a))),
      globular_vcomp_vcomp (α := rightUnitorInv (looseId a)) (γ := G.counit), ha_step,
      globular_vcomp_vcomp (α := c₁) (γ := G.counit),
      globular_vcomp_vcomp (α := c₂) (γ := G.counit),
      globular_vcomp_vcomp (α := c₃) (γ := G.counit), hg2,
      ← globular_vcomp_vcomp (α := c₃) (γ := leftUnitor (looseId b)),
      ← globular_vcomp_vcomp (α := c₂) (γ := leftUnitor (looseId b)),
      ← globular_vcomp_vcomp (α := c₁) (γ := leftUnitor (looseId b)),
      ← vcomp_vcomp_globular (α := hcomp G.unit (cellId (looseId a)))
        (γ := leftUnitor (looseId b)),
      ← vcomp_globular_vcomp (α := hcomp G.unit (cellId (looseId a))) (β := c₁)]
    dsimp only [c₁, c₂, c₃]
    rw [toCompanion_unit_vcomp_counit_mid G adj]
  rw [toCompanion_unit_vcomp_counit_top_bot,
    ← globular_vcomp_vcomp (α := adj.unit),
    globular_vcomp_vcomp (α := leftUnitorInv l)]

private theorem bicat_toCompanion_hcomp_coh {a b : LooseBicat D} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (λ_ f).inv ≫
      (adj.unit ▷ f ≫ (f ≫ g) ◁ (λ_ f).inv) ≫
      ((α_ f g (𝟙 a ≫ f)).hom ≫ f ◁ (α_ g (𝟙 a) f).inv) ≫
      (f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ▷ f) ≫
      (f ◁ (α_ (𝟙 b) g f).hom ≫ (α_ f (𝟙 b) (g ≫ f)).inv) ≫
      ((ρ_ f).hom ▷ (g ≫ f) ≫ f ◁ adj.counit) ≫ (ρ_ f).hom = 𝟙 f := by
  have hpre :
      (λ_ f).inv ≫
        (adj.unit ▷ f ≫ (f ≫ g) ◁ (λ_ f).inv) ≫
        ((α_ f g (𝟙 a ≫ f)).hom ≫ f ◁ (α_ g (𝟙 a) f).inv) ≫
        (f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ▷ f) ≫
        (f ◁ (α_ (𝟙 b) g f).hom ≫ (α_ f (𝟙 b) (g ≫ f)).inv) ≫
        ((ρ_ f).hom ▷ (g ≫ f) ≫ f ◁ adj.counit) ≫ (ρ_ f).hom =
      (λ_ f).inv ≫ (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit) ≫ (ρ_ f).hom := by
    bicategory
  rw [hpre, bicat_left_triangle_cancel adj]

private theorem toCompanion_hcomp_unit_counit_bicat {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (leftUnitorInv l)
        (vcomp (hcomp adj.unit (cellId l))
          (vcomp (hcomp (cellId (l ⊙ G.loose)) (leftUnitorInv l))
            (vcomp (associator l G.loose (looseId a ⊙ l))
              (vcomp (hcomp (cellId l) (associatorInv G.loose (looseId a) l))
                (vcomp (hcomp (cellId l) (hcomp (vcomp (rightUnitor G.loose)
                    (leftUnitorInv G.loose) (Category.id_comp _) (Category.id_comp _))
                      (cellId l)))
                  (vcomp (hcomp (cellId l) (associator (looseId b) G.loose l))
                    (vcomp (associatorInv l (looseId b) (G.loose ⊙ l))
                      (vcomp (hcomp (rightUnitor l) (cellId (G.loose ⊙ l)))
                        (vcomp (hcomp (cellId l) adj.counit)
                          (rightUnitor l) (Category.id_comp _) (Category.id_comp _))
                        (Category.id_comp _) (Category.id_comp _))
                      (Category.id_comp _) (Category.id_comp _))
                    (Category.id_comp _) (Category.id_comp _))
                  (Category.id_comp _) (Category.id_comp _))
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      cellId l := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := l; let g' : b' ⟶ a' := G.loose
  let ia : a' ⟶ a' := looseId a; let ib : b' ⟶ b' := looseId b
  have h : (λ_ f').inv ≫
      (adj.unit ▷ f' ≫ (f' ⊙ g') ◁ (λ_ f').inv) ≫
      ((α_ f' g' (ia ⊙ f')).hom ≫ f' ◁ (α_ g' ia f').inv) ≫
      (f' ◁ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ f') ≫
      (f' ◁ (α_ ib g' f').hom ≫ (α_ f' ib (g' ⊙ f')).inv) ≫
      ((ρ_ f').hom ▷ (g' ⊙ f') ≫ f' ◁ adj.counit) ≫ (ρ_ f').hom = 𝟙 f' :=
    bicat_toCompanion_hcomp_coh adj
  simp only [a', b', f', g', ia, ib, LooseBicat.hom_id_def, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

private theorem toCompanion_hcomp_unit_counit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (leftUnitorInv l)
          (hcomp
            (vcomp adj.unit
              (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
                (Category.id_comp _) (Category.comp_id _))
              (Category.id_comp _) (Category.id_comp _))
            (vcomp
              (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
                (Category.id_comp _) (Category.id_comp _))
              adj.counit (Category.comp_id _) (Category.comp_id _)))
          (Category.id_comp _) (Category.id_comp _))
        (rightUnitor l) (Category.id_comp _) (Category.id_comp _) =
      cellId l := by
  have ha :
      vcomp adj.unit
          (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor l) (Category.id_comp _) (Category.comp_id _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  rw [ha,
    PseudoDoubleCategory.interchange _ (rightUnitor l) _ adj.counit
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
    PseudoDoubleCategory.interchange adj.unit (hcomp (cellId l) G.counit)
      (leftUnitorInv l) (hcomp G.unit (cellId l))
      (Category.id_comp _) (Category.id_comp f) (Category.id_comp _)]
  have hmid :
      hcomp (hcomp (cellId l) G.counit) (hcomp G.unit (cellId l)) =
        vcomp
          (vcomp (associator l G.loose (looseId a ⊙ l))
            (hcomp (cellId l) (associatorInv G.loose (looseId a) l))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId l) (hcomp (hcomp G.counit G.unit) (cellId l)))
            (vcomp (hcomp (cellId l) (associator (looseId b) G.loose l))
              (associatorInv l (looseId b) (G.loose ⊙ l))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    rw [hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit (hcomp G.unit (cellId l)),
      hcomp_hcomp_eq_associatorInv_vcomp G.counit G.unit (cellId l),
      hcomp_cellId_vcomp, hcomp_cellId_vcomp]
    simp only [← Globular.comp_def, Globular.comp_assoc]
  rw [hmid, G.hcomp_counit_unit,
    hcomp_eq_vcomp_right (m₂ := l ⊙ G.loose) (n₁ := l) adj.unit (leftUnitorInv l),
    hcomp_eq_vcomp_right (m₂ := l) (n₁ := G.loose ⊙ l) (rightUnitor l) adj.counit]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  simpa only [← Globular.comp_def, Globular.comp_assoc] using
    toCompanion_hcomp_unit_counit_bicat G adj

/-- Construct a companion of `f` from a conjoint `G : Conjoint f` and a left adjoint `l` of
`G.loose` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `toCompanion_loose = l` definitionally in dependent types.
@[expose] def toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f where
  loose := l
  unit := vcomp adj.unit
    (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp
    (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
    adj.counit (Category.comp_id _) (Category.comp_id _)
  unit_vcomp_counit := by exact toCompanion_unit_vcomp_counit G adj
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact toCompanion_hcomp_unit_counit G adj

@[simp]
theorem toCompanion_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).loose = l := (rfl)

@[simp]
theorem toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).unit = vcomp adj.unit
      (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).counit = vcomp
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := (rfl)

/-- Constructing a companion from `F.adjunction G` recovers `F`. -/
@[simp]
theorem toCompanion_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    G.toCompanion (F.adjunction G) = F := by
  refine Companion.ext_of_unit (hl := rfl) (heq_of_eq ?_)
  rw [toCompanion_unit, Companion.adjunction_unit]
  have ha1 :
      vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId F.loose) G.counit) (rightUnitor F.loose)
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (leftUnitorInv (looseId a))
          (vcomp (hcomp F.unit G.unit)
            (vcomp (hcomp (cellId F.loose) G.counit) (rightUnitor F.loose)
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
  have ha2 :
      vcomp (hcomp F.unit G.unit)
          (vcomp (hcomp (cellId F.loose) G.counit) (rightUnitor F.loose)
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (vcomp (hcomp F.unit G.unit) (hcomp (cellId F.loose) G.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor F.loose) (Category.id_comp _) (Category.comp_id _) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
  have hnat :
      vcomp (rightUnitorInv (looseId a)) (hcomp F.unit (unitCell f))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.rightUnitorInv_naturality F.unit).symm
  rw [ha1, ha2, ← PseudoDoubleCategory.interchange F.unit (cellId F.loose) G.unit G.counit
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    G.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp F.unit (unitCell f)) (rightUnitor F.loose)
      (Category.id_comp _) (Category.id_comp _),
    hnat, PseudoDoubleCategory.vcomp_assoc F.unit (rightUnitorInv F.loose) (rightUnitor F.loose)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
  simp
  rfl

private theorem bicat_adjunction_toCompanion_unit {a b : LooseBicat D}
    (f : a ⟶ b) (g : b ⟶ a) :
    (ρ_ (f ≫ g)).inv ≫ (α_ f g (𝟙 a)).hom ≫
        f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 b) g).inv ≫ (ρ_ f).hom ▷ g =
      𝟙 (f ≫ g) := by
  bicategory

private theorem adjunction_toCompanion_unit_split {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    hcomp (vcomp adj.unit (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
        (Category.id_comp _) (Category.comp_id _)) (Category.id_comp _) (Category.id_comp _))
      G.unit =
      vcomp (hcomp adj.unit (cellId (looseId a)))
        (vcomp (hcomp (hcomp (cellId l) G.counit) G.unit) (hcomp (rightUnitor l) (cellId G.loose))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  have htop_g : G.unit = vcomp (cellId (looseId a)) G.unit
      (Category.id_comp _) (Category.id_comp _) := (PseudoDoubleCategory.id_vcomp _).symm
  have hbot_g : G.unit = vcomp G.unit (cellId G.loose)
      (Category.comp_id _) (Category.comp_id _) := (PseudoDoubleCategory.vcomp_id _).symm
  have hbot_mid :
      hcomp (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
          (Category.id_comp _) (Category.comp_id _)) G.unit =
        vcomp (hcomp (hcomp (cellId l) G.counit) G.unit) (hcomp (rightUnitor l) (cellId G.loose))
          (Category.id_comp _) (Category.comp_id _) := by
    conv_rhs => rw [← PseudoDoubleCategory.interchange (hcomp (cellId l) G.counit) (rightUnitor l)
      G.unit (cellId G.loose) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      ← hbot_g]
  conv_lhs => rw [htop_g]
  rw [PseudoDoubleCategory.interchange adj.unit
      (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
      (cellId (looseId a)) G.unit
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hbot_mid]

private theorem adjunction_toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    ((G.toCompanion adj).adjunction G).unit = adj.unit := by
  have hnat :
      vcomp (rightUnitorInv (looseId a)) (hcomp adj.unit (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp adj.unit (rightUnitorInv (l ⊙ G.loose))
          (Category.comp_id _) (Category.comp_id _) :=
    have h0 := (PseudoDoubleCategory.rightUnitorInv_naturality adj.unit).symm
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [Companion.adjunction_unit]
  dsimp only [toCompanion]
  rw [adjunction_toCompanion_unit_split G adj,
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← globular_vcomp_vcomp (α := rightUnitorInv (looseId a))
      (β := hcomp adj.unit (cellId (looseId a))),
    hnat, hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit G.unit, G.hcomp_counit_unit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := l; let g' : b' ⟶ a' := G.loose
  have h : (adj.unit : 𝟙 a' ⟶ f' ≫ g') ≫
      (ρ_ (f' ≫ g')).inv ≫ (α_ f' g' (𝟙 a')).hom ≫
        f' ◁ ((ρ_ g').hom ≫ (λ_ g').inv) ≫ (α_ f' (𝟙 b') g').inv ≫ (ρ_ f').hom ▷ g' =
      adj.unit := by
    rw [bicat_adjunction_toCompanion_unit f' g', Category.comp_id]
  simp only [a', b', f', g', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

private theorem bicat_adjunction_toCompanion_counit {a b : LooseBicat D}
    (f : a ⟶ b) (g : b ⟶ a) :
    g ◁ (λ_ f).inv ≫ (α_ g (𝟙 a) f).inv ≫
        ((ρ_ g).hom ≫ (λ_ g).inv) ▷ f ≫ (α_ (𝟙 b) g f).hom ≫ (λ_ (g ≫ f)).hom =
      𝟙 (g ≫ f) := by
  bicategory

private theorem adjunction_toCompanion_counit_split {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    hcomp G.counit (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
        (Category.id_comp _) (Category.id_comp _)) adj.counit
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp
        (vcomp (hcomp (cellId G.loose) (leftUnitorInv l))
          (hcomp G.counit (hcomp G.unit (cellId l))) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) adj.counit) (Category.id_comp _) (Category.id_comp _) := by
  have htop_g : G.counit = vcomp (cellId G.loose) G.counit
      (Category.id_comp _) (Category.id_comp _) := (PseudoDoubleCategory.id_vcomp _).symm
  have hbot_g : G.counit = vcomp G.counit (cellId (looseId b))
      (Category.comp_id _) (Category.comp_id _) := (PseudoDoubleCategory.vcomp_id _).symm
  have htop_mid :
      hcomp G.counit (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp _) (Category.id_comp _)) =
        vcomp (hcomp (cellId G.loose) (leftUnitorInv l))
          (hcomp G.counit (hcomp G.unit (cellId l))) (Category.id_comp _) (Category.id_comp _) := by
    conv_lhs => rw [htop_g]
    exact PseudoDoubleCategory.interchange (cellId G.loose) G.counit
      (leftUnitorInv l) (hcomp G.unit (cellId l))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  conv_lhs => rw [hbot_g]
  rw [PseudoDoubleCategory.interchange G.counit (cellId (looseId b))
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) (Category.id_comp _), htop_mid]

private theorem adjunction_toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    ((G.toCompanion adj).adjunction G).counit = adj.counit := by
  have hnat :
      vcomp (hcomp (cellId (looseId b)) adj.counit) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (leftUnitor (G.loose ⊙ l)) adj.counit
          (Category.id_comp _) (Category.id_comp _) :=
    have h0 := PseudoDoubleCategory.leftUnitor_naturality adj.counit
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [Companion.adjunction_counit]
  dsimp only [toCompanion]
  rw [adjunction_toCompanion_counit_split G adj,
    vcomp_vcomp_globular (β := hcomp (cellId (looseId b)) adj.counit)
      (γ := leftUnitor (looseId b)), hnat,
    hcomp_hcomp_eq_associatorInv_vcomp G.counit G.unit (cellId l), G.hcomp_counit_unit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := l; let g' : b' ⟶ a' := G.loose
  have h : (g' ◁ (λ_ f').inv ≫ (α_ g' (𝟙 a') f').inv ≫
        ((ρ_ g').hom ≫ (λ_ g').inv) ▷ f' ≫ (α_ (𝟙 b') g' f').hom ≫
        (λ_ (g' ≫ f')).hom) ≫ (adj.counit : g' ≫ f' ⟶ 𝟙 b') = adj.counit := by
    rw [bicat_adjunction_toCompanion_counit f' g', Category.id_comp]
  simp only [a', b', f', g', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    ← Globular.comp_def, Globular.comp_assoc] at h ⊢
  exact h

/-- Forming the companion–conjoint adjunction for `G.toCompanion adj` recovers `adj`. -/
@[simp]
theorem adjunction_toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).adjunction G = adj := by
  ext
  · exact adjunction_toCompanion_unit G adj
  · exact adjunction_toCompanion_counit G adj

end Conjoint

end

end TauCeti
