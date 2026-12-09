/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Composition compatibility for sliding along companions and conjoints

This module establishes compatibility of the single-frame and double-frame sliding
equivalences from `TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic`
with both tight composition (`vcomp`, using `Companion.comp` and `Conjoint.comp`) and
loose composition (`hcomp`) of cells.

## Main declarations

* Single-frame tight-composition laws: `Companion.slideLeftEquiv_comp_vcomp`,
  `Companion.slideRightEquiv_comp_vcomp`, `Conjoint.slideLeftEquiv_comp_vcomp`,
  `Conjoint.slideRightEquiv_comp_vcomp`.
* Single-frame loose-composition laws: `Companion.slideLeftEquiv_hcomp`,
  `Companion.slideRightEquiv_hcomp`, `Conjoint.slideLeftEquiv_hcomp`,
  `Conjoint.slideRightEquiv_hcomp`, together with middle-frame factorizations
  `Companion.hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv` and
  `Conjoint.hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv`.
* Double-sliding tight-composition laws: `Companion.slideEquiv_comp_vcomp`,
  `Companion.slideConjointEquiv_comp_vcomp`, `Conjoint.slideCompanionEquiv_comp_vcomp`,
  `Conjoint.slideEquiv_comp_vcomp`.
* Double-sliding loose-composition laws: `Companion.slideEquiv_hcomp`,
  `Companion.slideConjointEquiv_hcomp`, `Conjoint.slideCompanionEquiv_hcomp`,
  `Conjoint.slideEquiv_hcomp`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

/-! ### Bicategory coherence and interchange helpers -/

private theorem rightUnitorInv_whiskerRight_vcomp_associator {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (hcomp (rightUnitorInv m) (cellId n)) (associator m (looseId b) n)
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId m) (leftUnitorInv n) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hbicat : (ρ_ m').inv ▷ n' ≫ (α_ m' (𝟙 b') n').hom = m' ◁ (λ_ n').inv := by bicategory
  simp only [a', b', c', m', n', LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.leftUnitor_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem whiskerLeft_leftUnitorInv_vcomp_associatorInv {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (hcomp (cellId m) (leftUnitorInv n)) (associatorInv m (looseId b) n)
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitorInv m) (cellId n) := by
  rw [← rightUnitorInv_whiskerRight_vcomp_associator m n, Globular.vcomp_assoc,
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.vcomp_id]

private theorem associatorInv_vcomp_rightUnitor {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (associatorInv m n (looseId c)) (rightUnitor (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId m) (rightUnitor n) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hbicat : (α_ m' n' (𝟙 c')).inv ≫ (ρ_ (m' ≫ n')).hom = m' ◁ (ρ_ n').hom := by bicategory
  simp only [a', b', c', m', n', LooseBicat.hom_comp_def, LooseBicat.associator_inv,
    LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def] at hbicat
  exact hbicat

private theorem associator_vcomp_leftUnitor {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (associator (looseId a) m n) (leftUnitor (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (leftUnitor m) (cellId n) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hbicat : (α_ (𝟙 a') m' n').hom ≫ (λ_ (m' ≫ n')).hom = (λ_ m').hom ▷ n' := by bicategory
  simp only [a', b', c', m', n', LooseBicat.hom_comp_def, LooseBicat.associator_hom,
    LooseBicat.leftUnitor_hom, LooseBicat.whiskerRight_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem associatorInv_vcomp_whiskerRight_leftUnitor {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (associatorInv (looseId a) m n) (hcomp (leftUnitor m) (cellId n))
        (Category.id_comp _) (Category.id_comp _) =
      leftUnitor (m ⊙ n) := by
  rw [← associator_vcomp_leftUnitor m n, ← Globular.vcomp_assoc,
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp]

private theorem hcomp_vcomp_idRight {a b c a' b' c' a'' : D}
    {m₁ : Loose a b} {m₂ : Loose a' b'} {m₃ : Loose a'' b'} {n : Loose b c} {n' : Loose b' c'}
    {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {h : c ⟶ c'} {ff' : a ⟶ a''}
    (α : Cell m₁ m₂ f g) (α' : Cell m₂ m₃ f' (𝟙 b')) (β : Cell n n' g h)
    (hf : f ≫ f' = ff') :
    hcomp (vcomp α α' hf (Category.comp_id g)) β =
      vcomp (hcomp α β) (hcomp α' (cellId n')) hf (Category.comp_id h) := by
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id β]
  exact PseudoDoubleCategory.interchange α α' β (cellId n') hf (Category.comp_id g)
    (Category.comp_id h)

private theorem hcomp_vcomp_idLeft {a b c a' a'' b'' : D}
    {m₁ : Loose a b} {m₂ : Loose a' b} {m₃ : Loose a'' b''} {n : Loose b c} {n' : Loose b'' c'}
    {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b''} {h : c ⟶ c'} {ff' : a ⟶ a''}
    (α : Cell m₁ m₂ f (𝟙 b)) (α' : Cell m₂ m₃ f' g) (β : Cell n n' g h)
    (hf : f ≫ f' = ff') :
    hcomp (vcomp α α' hf (Category.id_comp g)) β =
      vcomp (hcomp α (cellId n)) (hcomp α' β) hf (Category.id_comp h) := by
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp β]
  exact PseudoDoubleCategory.interchange α α' (cellId n) β hf (Category.id_comp g)
    (Category.id_comp h)

private theorem hcomp_idRight_vcomp {a b c a' b' c' c'' : D}
    {m : Loose a b} {m' : Loose a' b'} {n₁ : Loose b c} {n₂ : Loose b' c'} {n₃ : Loose b' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {h' : c' ⟶ c''} {hh' : c ⟶ c''}
    (α : Cell m m' f g) (β : Cell n₁ n₂ g h) (β' : Cell n₂ n₃ (𝟙 b') h')
    (hh : h ≫ h' = hh') :
    hcomp α (vcomp β β' (Category.comp_id g) hh) =
      vcomp (hcomp α β) (hcomp (cellId m') β') (Category.comp_id f) hh := by
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id α]
  exact PseudoDoubleCategory.interchange α (cellId m') β β' (Category.comp_id f)
    (Category.comp_id g) hh

private theorem hcomp_idLeft_vcomp {a b c b' c' c'' : D}
    {m : Loose a b} {m' : Loose a' b'} {n₁ : Loose b c} {n₂ : Loose b c'} {n₃ : Loose b' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {h' : c' ⟶ c''} {hh' : c ⟶ c''}
    (α : Cell m m' f g) (β : Cell n₁ n₂ (𝟙 b) h) (β' : Cell n₂ n₃ g h')
    (hh : h ≫ h' = hh') :
    hcomp α (vcomp β β' (Category.id_comp g) hh) =
      vcomp (hcomp (cellId m) β) (hcomp α β') (Category.id_comp f) hh := by
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp α]
  exact PseudoDoubleCategory.interchange (cellId m) α β β' (Category.id_comp f)
    (Category.id_comp g) hh

namespace Companion

/-! ### Single-frame composition laws for companions -/

theorem slideLeftEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hg' : b ⟶ e'}
    (F : Companion f) (F' : Companion f') (α : Cell m n f g) (β : Cell n p f' g')
    (hg : g ≫ g' = hg' := by cat_disch) :
    (F.comp F').slideLeftEquiv (vcomp α β rfl hg) =
      vcomp (vcomp (F.slideLeftEquiv α) (hcomp (cellId F.loose) (F'.slideLeftEquiv β))
          (Category.id_comp _) hg)
        (associatorInv F.loose F'.loose p) (Category.comp_id _) (Category.comp_id _) := by
  rw [slideLeftEquiv_apply, slideLeftEquiv_apply, slideLeftEquiv_apply]
  simp only [comp_loose, comp_unit]
  rw [globular_vcomp_vcomp (leftUnitorInv m), vcomp_vcomp_globular (leftUnitorInv m),
    PseudoDoubleCategory.vcomp_assoc (hcomp F.unit α)
      (hcomp (cellId F.loose) (vcomp (leftUnitorInv n) (hcomp F'.unit β) _ _))
      (associatorInv F.loose F'.loose p) (Category.id_comp _) hg (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) hg]
  congr 1
  rw [hcomp_idLeft_vcomp,
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) (leftUnitorInv n))
      (hcomp (cellId F.loose) (hcomp F'.unit β)) (associatorInv F.loose F'.loose p)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.associatorInv_naturality (cellId F.loose) F'.unit β,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) (leftUnitorInv n))
      (associatorInv F.loose (looseId c) n) (hcomp (hcomp (cellId F.loose) F'.unit) β)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    triangle_assoc_comp_left_inv,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit α)
      (hcomp (rightUnitorInv F.loose) (cellId n)) (hcomp (hcomp (cellId F.loose) F'.unit) β)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) hg (Category.id_comp _) hg,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id f), PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hg := rfl)]

theorem slideRightEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hf' : a ⟶ e}
    (G : Companion g) (G' : Companion g') (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = hf' := by cat_disch) :
    (G.comp G').slideRightEquiv (vcomp α β hf rfl) =
      vcomp (associatorInv m G.loose G'.loose)
        (vcomp (hcomp (G.slideRightEquiv α) (cellId G'.loose)) (G'.slideRightEquiv β)
          hf (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideRightEquiv_apply, slideRightEquiv_apply, slideRightEquiv_apply]
  simp only [comp_loose, comp_counit]
  rw [PseudoDoubleCategory.interchange α β _ G'.counit hf rfl (Category.id_comp _),
    hcomp_vcomp_idRight (hcomp α G.counit) (rightUnitor n) (cellId G'.loose) (Category.comp_id _),
    ← globular_vcomp_vcomp (associatorInv m G.loose G'.loose),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose G'.loose)
      (hcomp (hcomp α G.counit) (cellId G'.loose)) (hcomp (rightUnitor n) (cellId G'.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.comp_id _),
    ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId G'.loose),
    PseudoDoubleCategory.vcomp_assoc (hcomp α (hcomp G.counit (cellId G'.loose)))
      (associatorInv n (looseId d) G'.loose) (hcomp (rightUnitor n) (cellId G'.loose))
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    triangle_assoc_comp_right,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id g), PseudoDoubleCategory.vcomp_id,
    ← vcomp_vcomp_globular (hcomp α _)]

theorem slideLeftEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideLeftEquiv (hcomp α β) =
      vcomp (hcomp (F.slideLeftEquiv α) β) (associator F.loose n n')
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_vcomp_idLeft, globular_vcomp_vcomp (hcomp (leftUnitorInv m) (cellId m')),
    PseudoDoubleCategory.associator_naturality F.unit α β,
    ← globular_vcomp_vcomp (hcomp (leftUnitorInv m) (cellId m')),
    ← leftUnitorInv_vcomp_associatorInv, Globular.vcomp_assoc,
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.vcomp_id]

theorem slideRightEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (H : Companion h) (α : Cell m n f g) (β : Cell m' n' g h) :
    H.slideRightEquiv (hcomp α β) =
      vcomp (associator m m' H.loose) (hcomp α (H.slideRightEquiv β))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_idRight_vcomp, ← vcomp_vcomp_globular (associator m m' H.loose),
    ← PseudoDoubleCategory.associator_naturality α β H.counit,
    vcomp_vcomp_globular (hcomp (hcomp α β) H.counit), ← associatorInv_vcomp_rightUnitor,
    ← Globular.vcomp_assoc, PseudoDoubleCategory.associator_vcomp_inv,
    PseudoDoubleCategory.id_vcomp]

/-- Factor horizontal composition `hcomp α β` through the middle companion `G`. -/
theorem hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (G : Companion g)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β =
      vcomp (hcomp (cellId m) (G.slideLeftEquiv β))
        (vcomp (associatorInv m G.loose n') (hcomp (G.slideRightEquiv α) (cellId n'))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  simp only [slideLeftEquiv_apply, slideRightEquiv_apply]
  rw [hcomp_idLeft_vcomp, hcomp_vcomp_idRight,
    globular_vcomp_vcomp (hcomp (cellId m) (leftUnitorInv m')),
    ← vcomp_globular_vcomp (hcomp (cellId m) (hcomp G.unit β)) (associatorInv m G.loose n'),
    PseudoDoubleCategory.associatorInv_naturality (cellId m) G.unit β,
    globular_vcomp_vcomp (associatorInv m (looseId b) m'),
    ← globular_vcomp_vcomp (hcomp (cellId m) (leftUnitorInv m'))
      (associatorInv m (looseId b) m'),
    whiskerLeft_leftUnitorInv_vcomp_associatorInv,
    ← vcomp_vcomp_globular (hcomp (hcomp (cellId m) G.unit) β),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv m) (cellId m'))
      (vcomp (hcomp (hcomp (cellId m) G.unit) β) (hcomp (hcomp α G.counit) (cellId n')) _ _)
      (hcomp (rightUnitor n) (cellId n'))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    ← PseudoDoubleCategory.interchange (cellId m) α G.unit G.counit (hg := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id, G.unit_vcomp_counit,
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    PseudoDoubleCategory.vcomp_id,
    rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor α]

end Companion

namespace Conjoint

/-! ### Single-frame composition laws for conjoints -/

theorem slideLeftEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hg' : b ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (α : Cell m n f g) (β : Cell n p f' g')
    (hg : g ≫ g' = hg' := by cat_disch) :
    (F.comp F').slideLeftEquiv (vcomp α β rfl hg) =
      vcomp (associator F'.loose F.loose m)
        (vcomp (hcomp (cellId F'.loose) (F.slideLeftEquiv α)) (F'.slideLeftEquiv β)
          (Category.id_comp _) hg)
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideLeftEquiv_apply, slideLeftEquiv_apply, slideLeftEquiv_apply]
  simp only [comp_loose, comp_counit]
  rw [PseudoDoubleCategory.interchange _ F'.counit α β (Category.id_comp _) rfl hg,
    hcomp_idLeft_vcomp (cellId F'.loose) (hcomp F.counit α) (leftUnitor n) (Category.comp_id _),
    ← globular_vcomp_vcomp (associator F'.loose F.loose m),
    ← PseudoDoubleCategory.vcomp_assoc (associator F'.loose F.loose m)
      (hcomp (cellId F'.loose) (hcomp F.counit α)) (hcomp (cellId F'.loose) (leftUnitor n))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    ← PseudoDoubleCategory.associator_naturality (cellId F'.loose) F.counit α,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (cellId F'.loose) F.counit) α)
      (associator F'.loose (looseId c) n) (hcomp (cellId F'.loose) (leftUnitor n))
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.triangle,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id f), PseudoDoubleCategory.vcomp_id,
    ← vcomp_vcomp_globular (hcomp _ α)]

theorem slideRightEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hf' : a ⟶ e}
    (G : Conjoint g) (G' : Conjoint g') (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = hf' := by cat_disch) :
    (G.comp G').slideRightEquiv (vcomp α β hf rfl) =
      vcomp (G.slideRightEquiv α)
        (vcomp (hcomp (G'.slideRightEquiv β) (cellId G.loose)) (associator p G'.loose G.loose)
          (Category.comp_id _) (Category.comp_id _))
        hf (Category.id_comp _) := by
  rw [slideRightEquiv_apply, slideRightEquiv_apply, slideRightEquiv_apply]
  simp only [comp_loose, comp_unit]
  rw [globular_vcomp_vcomp (rightUnitorInv m)]
  congr 1
  rw [hcomp_vcomp_idLeft,
    PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv n) (cellId G.loose))
      (hcomp (hcomp β G'.unit) (cellId G.loose)) (associator p G'.loose G.loose)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.associator_naturality β G'.unit (cellId G.loose),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv n) (cellId G.loose))
      (associator n (looseId d) G.loose) (hcomp β (hcomp G'.unit (cellId G.loose)))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    rightUnitorInv_whiskerRight_vcomp_associator,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp α G.unit)
      (hcomp (cellId n) (leftUnitorInv G.loose)) (hcomp β (hcomp G'.unit (cellId G.loose)))
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      hf (Category.id_comp _) hf (Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id g), PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hg := rfl)]

theorem slideLeftEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideLeftEquiv (hcomp α β) =
      vcomp (associatorInv F.loose m m') (hcomp (F.slideLeftEquiv α) β)
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_vcomp_idRight, ← globular_vcomp_vcomp (associatorInv F.loose m m'),
    ← PseudoDoubleCategory.associatorInv_naturality F.counit α β,
    vcomp_globular_vcomp (hcomp F.counit (hcomp α β)),
    associatorInv_vcomp_whiskerRight_leftUnitor]

theorem slideRightEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (H : Conjoint h) (α : Cell m n f g) (β : Cell m' n' g h) :
    H.slideRightEquiv (hcomp α β) =
      vcomp (hcomp α (H.slideRightEquiv β)) (associatorInv n n' H.loose)
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_idLeft_vcomp, globular_vcomp_vcomp (hcomp (cellId m) (rightUnitorInv m')),
    PseudoDoubleCategory.associatorInv_naturality α β H.unit,
    ← globular_vcomp_vcomp (hcomp (cellId m) (rightUnitorInv m')),
    ← rightUnitorInv_vcomp_associator, Globular.vcomp_assoc,
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.vcomp_id]

/-- Factor horizontal composition `hcomp α β` through the middle conjoint `G`. -/
theorem hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (G : Conjoint g)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β =
      vcomp (hcomp (G.slideRightEquiv α) (cellId m'))
        (vcomp (associator n G.loose m') (hcomp (cellId n) (G.slideLeftEquiv β))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  simp only [slideRightEquiv_apply, slideLeftEquiv_apply]
  rw [hcomp_vcomp_idLeft, hcomp_idRight_vcomp,
    globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId m')),
    ← vcomp_globular_vcomp (hcomp (hcomp α G.unit) (cellId m')) (associator n G.loose m'),
    PseudoDoubleCategory.associator_naturality α G.unit (cellId m'),
    globular_vcomp_vcomp (associator m (looseId b) m'),
    ← globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId m'))
      (associator m (looseId b) m'),
    rightUnitorInv_whiskerRight_vcomp_associator,
    ← vcomp_vcomp_globular (hcomp α (hcomp G.unit (cellId m'))),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) (leftUnitorInv m'))
      (vcomp (hcomp α (hcomp G.unit (cellId m'))) (hcomp (cellId n) (hcomp G.counit β)) _ _)
      (hcomp (cellId n) (leftUnitor n'))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    ← PseudoDoubleCategory.interchange G.unit G.counit (cellId m') β (hg := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit,
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
    PseudoDoubleCategory.vcomp_id,
    leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor β]

end Conjoint

/-! ### Double-sliding compatibility with tight and loose composition -/

namespace Companion

/-- First sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (associatorInv m G.loose G'.loose)
        (vcomp (hcomp (F.slideEquiv G α) (cellId G'.loose))
          (vcomp (associator F.loose n G'.loose)
            (vcomp (hcomp (cellId F.loose) (F'.slideEquiv G' β))
              (associatorInv F.loose F'.loose p)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, slideLeftEquiv_comp_vcomp]
  change (G.comp G').slideRightEquiv (n := (F.loose ⊙ F'.loose) ⊙ p) _ = _
  rw [slideRightEquiv_vcomp_right, slideRightEquiv_comp_vcomp, slideRightEquiv_hcomp]
  dsimp only [comp_loose, Conjoint.comp_loose]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

/-- Second sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideConjointEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideConjointEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (F.slideConjointEquiv G α)
        (vcomp (hcomp (hcomp (cellId F.loose) (F'.slideConjointEquiv G' β)) (cellId G.loose))
          (vcomp (hcomp (associatorInv F.loose (F'.loose ⊙ p) G'.loose) (cellId G.loose))
            (vcomp (associator (F.loose ⊙ (F'.loose ⊙ p)) G'.loose G.loose)
              (hcomp (associatorInv F.loose F'.loose p) (cellId (G'.loose ⊙ G.loose)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideConjointEquiv_apply, slideLeftEquiv_comp_vcomp]
  change (G.comp G').slideRightEquiv (n := (F.loose ⊙ F'.loose) ⊙ p) _ = _
  rw [Conjoint.slideRightEquiv_vcomp_right]
  change vcomp ((G.comp G').slideRightEquiv _) (hcomp _ (cellId (G'.loose ⊙ G.loose))) _ _ = _
  rw [Conjoint.slideRightEquiv_comp_vcomp, Conjoint.slideRightEquiv_hcomp, hcomp_vcomp_idRight]
  dsimp only [comp_loose, Conjoint.comp_loose]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideConjointEquiv_apply]

/-- First sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideEquiv H (hcomp α β) =
      vcomp (associator m m' H.loose)
        (vcomp (hcomp (cellId m) (G.slideEquiv H β))
          (vcomp (associatorInv m G.loose n')
            (vcomp (hcomp (F.slideEquiv G α) (cellId n')) (associator F.loose n n')
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideEquiv_apply]
  rw [hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_left, slideLeftEquiv_vcomp_left, slideLeftEquiv_hcomp,
    ← slideEquiv_apply_comm,
    slideRightEquiv_vcomp_right, slideRightEquiv_hcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

/-- Second sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideConjointEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideConjointEquiv H (hcomp α β) =
      vcomp (hcomp (cellId m) (G.slideConjointEquiv H β))
        (vcomp (associatorInv m (G.loose ⊙ n') H.loose)
          (vcomp (hcomp (associatorInv m G.loose n') (cellId H.loose))
            (vcomp (hcomp (hcomp (F.slideEquiv G α) (cellId n')) (cellId H.loose))
              (hcomp (associator F.loose n n') (cellId H.loose))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideConjointEquiv_apply]
  rw [hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_left, slideLeftEquiv_vcomp_left, slideLeftEquiv_hcomp,
    ← slideEquiv_apply_comm,
    Conjoint.slideRightEquiv_vcomp_right, Conjoint.slideRightEquiv_hcomp,
    hcomp_vcomp_idRight, hcomp_vcomp_idRight]
  repeat rw [Globular.vcomp_assoc]

end Companion

namespace Conjoint

/-- Third sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideCompanionEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideCompanionEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (hcomp (associator F'.loose F.loose m) (cellId (G.loose ⊙ G'.loose)))
        (vcomp (associatorInv (F'.loose ⊙ (F.loose ⊙ m)) G.loose G'.loose)
          (vcomp (hcomp (associator F'.loose (F.loose ⊙ m) G.loose) (cellId G'.loose))
            (vcomp (hcomp (hcomp (cellId F'.loose) (F.slideCompanionEquiv G α)) (cellId G'.loose))
              (F'.slideCompanionEquiv G' β)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideCompanionEquiv_apply, slideLeftEquiv_comp_vcomp]
  change (G.comp G').slideRightEquiv (m := (F'.loose ⊙ F.loose) ⊙ m) _ = _
  rw [Companion.slideRightEquiv_vcomp_left]
  change vcomp (hcomp _ (cellId (G.loose ⊙ G'.loose))) ((G.comp G').slideRightEquiv _) _ _ = _
  rw [Companion.slideRightEquiv_comp_vcomp, Companion.slideRightEquiv_hcomp, hcomp_vcomp_idLeft]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideCompanionEquiv_apply]

/-- Fourth sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (associator F'.loose F.loose m)
        (vcomp (hcomp (cellId F'.loose) (F.slideEquiv G α))
          (vcomp (associatorInv F'.loose n G.loose)
            (vcomp (hcomp (F'.slideEquiv G' β) (cellId G.loose))
              (associator p G'.loose G.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, slideLeftEquiv_comp_vcomp]
  change (G.comp G').slideRightEquiv (m := (F'.loose ⊙ F.loose) ⊙ m) _ = _
  rw [slideRightEquiv_vcomp_left, slideRightEquiv_comp_vcomp, slideRightEquiv_hcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]
  rfl

/-- Third sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideCompanionEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideCompanionEquiv H (hcomp α β) =
      vcomp (hcomp (associatorInv F.loose m m') (cellId H.loose))
        (vcomp (hcomp (hcomp (F.slideEquiv G α) (cellId m')) (cellId H.loose))
          (vcomp (hcomp (associator n G.loose m') (cellId H.loose))
            (vcomp (associator n (G.loose ⊙ m') H.loose)
              (hcomp (cellId n) (G.slideCompanionEquiv H β))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideCompanionEquiv_apply]
  rw [hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_right, slideLeftEquiv_hcomp, ← slideEquiv_apply_comm,
    Companion.slideRightEquiv_vcomp_left, Companion.slideRightEquiv_vcomp_left,
    Companion.slideRightEquiv_hcomp, hcomp_vcomp_idLeft]
  repeat rw [Globular.vcomp_assoc]

/-- Fourth sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideEquiv H (hcomp α β) =
      vcomp (associatorInv F.loose m m')
        (vcomp (hcomp (F.slideEquiv G α) (cellId m'))
          (vcomp (associator n G.loose m')
            (vcomp (hcomp (cellId n) (G.slideEquiv H β)) (associatorInv n n' H.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_right, slideLeftEquiv_hcomp, ← slideEquiv_apply_comm,
    slideRightEquiv_vcomp_left, slideRightEquiv_vcomp_left, slideRightEquiv_hcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

end Conjoint

end

end TauCeti
