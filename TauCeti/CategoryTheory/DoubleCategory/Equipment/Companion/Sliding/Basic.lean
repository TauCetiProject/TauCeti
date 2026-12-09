/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding cells along companions and conjoints

In a pseudo double category, companions and conjoints allow tight frames of a cell to be "slid"
onto the loose top or bottom boundary. Given tight arrows `f : a ⟶ c` and `g : b ⟶ d` with
companions or conjoints, any cell `Cell m n f g` corresponds bijectively to globular cells:

* `TauCeti.Companion.slideEquiv`: `Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)`
* `TauCeti.Companion.slideConjointEquiv`: `Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G.loose)`
* `TauCeti.Conjoint.slideCompanionEquiv`: `Cell m n f g ≃ Globular ((F.loose ⊙ m) ⊙ G.loose) n`
* `TauCeti.Conjoint.slideEquiv`: `Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose)`

These four equivalences are built from four elementary single-frame sliding equivalences
(`Companion.slideLeftEquiv`, `Companion.slideRightEquiv`, `Conjoint.slideLeftEquiv`, and
`Conjoint.slideRightEquiv`), which commute with one another and satisfy naturality in globular
cells, transport along tight-arrow equalities and canonical `uniqueUpToIso` comparisons, and
the unit-cell evaluations on `unitCell f`.

## Main declarations

* `TauCeti.Companion.slideLeftEquiv`, `TauCeti.Companion.slideRightEquiv`,
  `TauCeti.Conjoint.slideLeftEquiv`, `TauCeti.Conjoint.slideRightEquiv`: elementary single-frame
  sliding equivalences along a companion or conjoint.
* `TauCeti.Companion.slideEquiv`, `TauCeti.Companion.slideConjointEquiv`,
  `TauCeti.Conjoint.slideCompanionEquiv`, `TauCeti.Conjoint.slideEquiv`: the four double-sliding
  equivalences between framed cells and globular cells, with naturality and unit-cell evaluations.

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

private theorem companion_slideLeft_right_inv_aux {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    vcomp (vcomp (leftUnitorInv (F.loose ⊙ n)) (hcomp F.unit (hcomp F.counit (cellId n)))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId F.loose) (leftUnitor n)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.loose ⊙ n) := by
  rw [hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId n), F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let f' : a' ⟶ c' := F.loose; let n' : c' ⟶ d' := n
  have hbicat : ((λ_ (f' ≫ n')).inv ≫ ((α_ (𝟙 a') f' n').inv ≫
      ((λ_ f').hom ≫ (ρ_ f').inv) ▷ n') ≫ (α_ f' (𝟙 c') n').hom) ≫ f' ◁ (λ_ n').hom =
      𝟙 (f' ≫ n') := by bicategory
  simp only [a', c', d', f', n', LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem companion_slideRight_right_inv_aux {a b d : D} {g : b ⟶ d}
    (G : Companion g) (m : Loose a b) :
    vcomp (hcomp (rightUnitorInv m) (cellId G.loose))
        (vcomp (hcomp (hcomp (cellId m) G.unit) G.counit) (rightUnitor (m ⊙ G.loose))
          (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _) =
      cellId (m ⊙ G.loose) := by
  rw [hcomp_hcomp_eq_associator_vcomp (cellId m) G.unit G.counit, G.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let d' : LooseBicat D := ⟨d⟩
  let m' : a' ⟶ b' := m; let g' : b' ⟶ d' := G.loose
  have hbicat : (ρ_ m').inv ▷ g' ≫ (((α_ m' (𝟙 b') g').hom ≫
      m' ◁ ((λ_ g').hom ≫ (ρ_ g').inv)) ≫ (α_ m' g' (𝟙 d')).inv) ≫ (ρ_ (m' ≫ g')).hom =
      𝟙 (m' ≫ g') := by bicategory
  simp only [a', b', d', m', g', LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem conjoint_slideLeft_right_inv_aux {a b c : D} {f : a ⟶ c}
    (F : Conjoint f) (m : Loose a b) :
    vcomp (hcomp (cellId F.loose) (leftUnitorInv m))
        (vcomp (hcomp F.counit (hcomp F.unit (cellId m))) (leftUnitor (F.loose ⊙ m))
          (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.loose ⊙ m) := by
  rw [hcomp_hcomp_eq_associatorInv_vcomp F.counit F.unit (cellId m), F.hcomp_counit_unit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : c' ⟶ a' := F.loose; let m' : a' ⟶ b' := m
  have hbicat : f' ◁ (λ_ m').inv ≫ (((α_ f' (𝟙 a') m').inv ≫
      ((ρ_ f').hom ≫ (λ_ f').inv) ▷ m') ≫ (α_ (𝟙 c') f' m').hom) ≫ (λ_ (f' ≫ m')).hom =
      𝟙 (f' ≫ m') := by bicategory
  simp only [a', b', c', f', m', LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem conjoint_slideRight_right_inv_aux {b c d : D} {g : b ⟶ d}
    (G : Conjoint g) (n : Loose c d) :
    vcomp (vcomp (rightUnitorInv (n ⊙ G.loose)) (hcomp (hcomp (cellId n) G.counit) G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (rightUnitor n) (cellId G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (n ⊙ G.loose) := by
  rw [hcomp_hcomp_eq_associator_vcomp (cellId n) G.counit G.unit, G.hcomp_counit_unit]
  let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let n' : c' ⟶ d' := n; let g' : d' ⟶ b' := G.loose
  have hbicat : ((ρ_ (n' ≫ g')).inv ≫ ((α_ n' g' (𝟙 b')).hom ≫
      n' ◁ ((ρ_ g').hom ≫ (λ_ g').inv)) ≫ (α_ n' (𝟙 d') g').inv) ≫ (ρ_ n').hom ▷ g' =
      𝟙 (n' ≫ g') := by bicategory
  simp only [b', c', d', n', g', LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem rightUnitorInv_comp_eq {a b c : D} (m : Loose a b) (n : Loose b c) :
    rightUnitorInv (m ⊙ n) =
      vcomp (hcomp (cellId m) (rightUnitorInv n)) (associatorInv m n (looseId c))
        (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hbicat : (ρ_ (m' ≫ n')).inv = m' ◁ (ρ_ n').inv ≫ (α_ m' n' (𝟙 c')).inv := by bicategory
  simp only [a', b', c', m', n', LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def] at hbicat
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

private theorem rightUnitor_comp_eq {a b c : D} (m : Loose a b) (n : Loose b c) :
    rightUnitor (m ⊙ n) =
      vcomp (associator m n (looseId c)) (hcomp (cellId m) (rightUnitor n))
        (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hbicat : (ρ_ (m' ≫ n')).hom = (α_ m' n' (𝟙 c')).hom ≫ m' ◁ (ρ_ n').hom := by bicategory
  simp only [a', b', c', m', n', LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def] at hbicat
  exact hbicat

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

/-! ### Single-frame sliding along a companion -/

/-- Slide the left frame `f` of a cell onto its bottom boundary as a companion `f_!`. -/
def slideLeftEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) : Cell m n f g ≃ Cell m (F.loose ⊙ n) (𝟙 a) g where
  toFun α := vcomp (leftUnitorInv m) (hcomp F.unit α) (Category.id_comp _) (Category.id_comp _)
  invFun β :=
    vcomp (vcomp β (hcomp F.counit (cellId n)) (Category.id_comp _) (Category.comp_id _))
      (leftUnitor n) (Category.comp_id _) (Category.comp_id _)
  left_inv α := by
    dsimp only
    rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
      F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
    exact leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor α
  right_inv β := by
    dsimp only
    rw [hcomp_idRight_vcomp, hcomp_idLeft_vcomp, ← PseudoDoubleCategory.unitCell_id a,
      ← globular_vcomp_vcomp (leftUnitorInv m), ← globular_vcomp_vcomp (leftUnitorInv m),
      ← PseudoDoubleCategory.leftUnitorInv_naturality β,
      PseudoDoubleCategory.vcomp_assoc β (leftUnitorInv (F.loose ⊙ n)) _
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      vcomp_globular_vcomp β, companion_slideLeft_right_inv_aux, PseudoDoubleCategory.vcomp_id]

@[simp]
theorem slideLeftEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (α : Cell m n f g) :
    F.slideLeftEquiv α =
      vcomp (leftUnitorInv m) (hcomp F.unit α) (Category.id_comp _) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem slideLeftEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (β : Cell m (F.loose ⊙ n) (𝟙 a) g) :
    F.slideLeftEquiv.symm β =
      vcomp (vcomp β (hcomp F.counit (cellId n)) (Category.id_comp _) (Category.comp_id _))
        (leftUnitor n) (Category.comp_id _) (Category.comp_id _) :=
  (rfl)

/-- Slide the right frame `g` of a cell onto its top boundary as a companion `g_!`. -/
def slideRightEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (G : Companion g) : Cell m n f g ≃ Cell (m ⊙ G.loose) n f (𝟙 d) where
  toFun α := vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id _) (Category.comp_id _)
  invFun β :=
    vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) (Category.id_comp _)
        (Category.id_comp _))
      β (Category.id_comp _) (Category.comp_id _)
  left_inv α := by
    dsimp only
    rw [globular_vcomp_vcomp, ← vcomp_vcomp_globular (hcomp (cellId m) G.unit),
      ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
      PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit, ← vcomp_vcomp_globular (rightUnitorInv m)]
    exact rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor α
  right_inv β := by
    dsimp only
    rw [hcomp_vcomp_idRight, hcomp_vcomp_idLeft, ← PseudoDoubleCategory.unitCell_id d,
      globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId G.loose)),
      globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId G.loose)),
      vcomp_vcomp_globular (hcomp (hcomp (cellId m) G.unit) G.counit),
      PseudoDoubleCategory.rightUnitor_naturality β,
      ← globular_vcomp_vcomp (hcomp (hcomp (cellId m) G.unit) G.counit),
      ← Globular.comp_vcomp, Globular.comp_def, companion_slideRight_right_inv_aux,
      PseudoDoubleCategory.id_vcomp]

@[simp]
theorem slideRightEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G : Companion g) (α : Cell m n f g) :
    G.slideRightEquiv α =
      vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id _) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem slideRightEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G : Companion g) (β : Cell (m ⊙ G.loose) n f (𝟙 d)) :
    G.slideRightEquiv.symm β =
      vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) (Category.id_comp _)
          (Category.id_comp _))
        β (Category.id_comp _) (Category.comp_id _) :=
  (rfl)

theorem slideLeftEquiv_vcomp_left {a b c d b' : D} {m' : Loose a b'} {m : Loose a b}
    {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ b} {hg' : b' ⟶ d}
    (F : Companion f) (φ : Cell m' m (𝟙 a) h) (α : Cell m n f g)
    (hg : h ≫ g = hg' := by cat_disch) :
    F.slideLeftEquiv (vcomp φ α (Category.id_comp f) hg) =
      vcomp φ (F.slideLeftEquiv α) (Category.id_comp _) hg := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_idLeft_vcomp F.unit φ α hg, ← PseudoDoubleCategory.unitCell_id a,
    ← globular_vcomp_vcomp (leftUnitorInv m'), ← PseudoDoubleCategory.leftUnitorInv_naturality φ,
    PseudoDoubleCategory.vcomp_assoc φ (leftUnitorInv m) (hcomp F.unit α)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) hg (Category.id_comp _) hg]

theorem slideLeftEquiv_vcomp_right {a b c d d' : D} {m : Loose a b} {n : Loose c d}
    {n' : Loose c d'} {f : a ⟶ c} {g : b ⟶ d} {k : d ⟶ d'} {hg' : b ⟶ d'}
    (F : Companion f) (α : Cell m n f g) (ψ : Cell n n' (𝟙 c) k)
    (hg : g ≫ k = hg' := by cat_disch) :
    F.slideLeftEquiv (vcomp α ψ (Category.comp_id f) hg) =
      vcomp (F.slideLeftEquiv α) (hcomp (cellId F.loose) ψ) (Category.comp_id _) hg := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_idRight_vcomp F.unit α ψ hg, ← globular_vcomp_vcomp (leftUnitorInv m)]

theorem slideRightEquiv_vcomp_left {a b c d a' : D} {m' : Loose a' b} {m : Loose a b}
    {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} {h : a' ⟶ a} {hf' : a' ⟶ c}
    (G : Companion g) (φ : Cell m' m h (𝟙 b)) (α : Cell m n f g)
    (hf : h ≫ f = hf' := by cat_disch) :
    G.slideRightEquiv (vcomp φ α hf (Category.id_comp g)) =
      vcomp (hcomp φ (cellId G.loose)) (G.slideRightEquiv α) hf (Category.id_comp _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_idLeft φ α G.counit hf, vcomp_vcomp_globular]

theorem slideRightEquiv_vcomp_right {a b c d c' : D} {m : Loose a b} {n : Loose c d}
    {n' : Loose c' d} {f : a ⟶ c} {g : b ⟶ d} {k : c ⟶ c'} {hf' : a ⟶ c'}
    (G : Companion g) (α : Cell m n f g) (ψ : Cell n n' k (𝟙 d))
    (hf : f ≫ k = hf' := by cat_disch) :
    G.slideRightEquiv (vcomp α ψ hf (Category.comp_id g)) =
      vcomp (G.slideRightEquiv α) ψ hf (Category.comp_id _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_idRight α ψ G.counit hf, ← PseudoDoubleCategory.unitCell_id d,
    PseudoDoubleCategory.vcomp_assoc (hcomp α G.counit) (hcomp ψ (unitCell (𝟙 d)))
      (rightUnitor n') hf (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) hf (Category.comp_id _),
    PseudoDoubleCategory.rightUnitor_naturality ψ,
    ← vcomp_globular_vcomp (hcomp α G.counit)]

theorem slideLeftEquiv_id_apply {a b d : D} {m : Loose a b} {n : Loose a d} {g : b ⟶ d}
    (α : Cell m n (𝟙 a) g) :
    (Companion.id a).slideLeftEquiv α =
      vcomp α (leftUnitorInv n) (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideLeftEquiv_apply, id_unit, ← PseudoDoubleCategory.unitCell_id a]
  exact (PseudoDoubleCategory.leftUnitorInv_naturality α).symm

theorem slideRightEquiv_id_apply {a b c : D} {m : Loose a b} {n : Loose c b} {f : a ⟶ c}
    (α : Cell m n f (𝟙 b)) :
    (Companion.id b).slideRightEquiv α =
      vcomp (rightUnitor m) α (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideRightEquiv_apply, id_counit, ← PseudoDoubleCategory.unitCell_id b]
  exact PseudoDoubleCategory.rightUnitor_naturality α

theorem slideLeftEquiv_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g : b ⟶ d} (F : Companion f) (h : f = f') (α : Cell m n f g) :
    (F.cast h).slideLeftEquiv (α.cast h rfl) = F.slideLeftEquiv α := by
  subst h; simp only [slideLeftEquiv_apply, cast_unit, Cell.cast_rfl]; rfl

theorem slideRightEquiv_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g g' : b ⟶ d} (G : Companion g) (h : g = g') (α : Cell m n f g) :
    (G.cast h).slideRightEquiv (α.cast rfl h) = G.slideRightEquiv α := by
  subst h; simp only [slideRightEquiv_apply, cast_counit, Cell.cast_rfl]; rfl

theorem slideLeftEquiv_uniqueUpToIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F₁ F₂ : Companion f) (α : Cell m n f g) :
    vcomp (F₁.slideLeftEquiv α) (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
        (Category.comp_id _) (Category.comp_id _) =
      F₂.slideLeftEquiv α := by
  simp only [slideLeftEquiv_apply]
  rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    F₁.unit_vcomp_uniqueUpToIso_hom, PseudoDoubleCategory.vcomp_id]

theorem slideRightEquiv_uniqueUpToIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G₁ G₂ : Companion g) (α : Cell m n f g) :
    vcomp (hcomp (cellId m) (G₁.uniqueUpToIso G₂).hom) (G₂.slideRightEquiv α)
        (Category.id_comp _) (Category.id_comp _) =
      G₁.slideRightEquiv α := by
  simp only [slideRightEquiv_apply]
  rw [← vcomp_vcomp_globular, ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, uniqueUpToIso_hom_vcomp_counit]

theorem slideRightEquiv_slideLeftEquiv {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    G.slideRightEquiv (F.slideLeftEquiv α) = F.slideLeftEquiv (G.slideRightEquiv α) := by
  simp only [slideRightEquiv_apply, slideLeftEquiv_apply]
  have hmid :
      vcomp (associatorInv (looseId a) m G.loose)
          (vcomp (hcomp (hcomp F.unit α) G.counit) (associator F.loose n (looseId d))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp F.unit (hcomp α G.counit) := by
    rw [PseudoDoubleCategory.associator_naturality F.unit α G.counit, ← Globular.comp_vcomp,
      Globular.comp_def, PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp (hcomp (vcomp (leftUnitorInv m) (hcomp F.unit α)
          (Category.id_comp _) (Category.id_comp _)) G.counit)
        (rightUnitor (F.loose ⊙ n)) (Category.comp_id _) (Category.comp_id _)
      = vcomp (vcomp (hcomp (leftUnitorInv m) (cellId G.loose)) (hcomp (hcomp F.unit α) G.counit)
          (Category.id_comp _) (Category.id_comp _)) (rightUnitor (F.loose ⊙ n))
          (Category.comp_id _) (Category.comp_id _) := by
          rw [hcomp_vcomp_idLeft]
    _ = vcomp (vcomp (vcomp (leftUnitorInv (m ⊙ G.loose)) (associatorInv (looseId a) m G.loose)
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (hcomp F.unit α) G.counit) (Category.id_comp _) (Category.id_comp _))
          (vcomp (associator F.loose n (looseId d)) (hcomp (cellId F.loose) (rightUnitor n))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _) := by
          rw [← leftUnitorInv_vcomp_associatorInv, rightUnitor_comp_eq]
    _ = vcomp (leftUnitorInv (m ⊙ G.loose))
          (vcomp (hcomp F.unit (hcomp α G.counit)) (hcomp (cellId F.loose) (rightUnitor n))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [globular_vcomp_vcomp (leftUnitorInv (m ⊙ G.loose)),
            globular_vcomp_vcomp (leftUnitorInv (m ⊙ G.loose)),
            globular_vcomp_vcomp (associatorInv (looseId a) m G.loose),
            ← vcomp_globular_vcomp (hcomp (hcomp F.unit α) G.counit),
            ← globular_vcomp_vcomp (associatorInv (looseId a) m G.loose),
            hmid]
    _ = vcomp (leftUnitorInv (m ⊙ G.loose))
          (hcomp F.unit (vcomp (hcomp α G.counit) (rightUnitor n)
            (Category.comp_id _) (Category.comp_id _)))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [hcomp_idRight_vcomp]

end Companion

namespace Conjoint

/-! ### Single-frame sliding along a conjoint -/

/-- Slide the left frame `f` of a cell onto its top boundary as a conjoint `f^*`. -/
def slideLeftEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) : Cell m n f g ≃ Cell (F.loose ⊙ m) n (𝟙 c) g where
  toFun α := vcomp (hcomp F.counit α) (leftUnitor n) (Category.comp_id _) (Category.comp_id _)
  invFun β :=
    vcomp (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m)) (Category.id_comp _)
        (Category.id_comp _))
      β (Category.comp_id _) (Category.id_comp _)
  left_inv α := by
    dsimp only
    rw [globular_vcomp_vcomp, ← vcomp_vcomp_globular (hcomp F.unit (cellId m)),
      ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
      F.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp, ← globular_vcomp_vcomp (leftUnitorInv m)]
    exact leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor α
  right_inv β := by
    dsimp only
    rw [hcomp_idRight_vcomp, hcomp_idLeft_vcomp, ← PseudoDoubleCategory.unitCell_id c,
      globular_vcomp_vcomp (hcomp (cellId F.loose) (leftUnitorInv m)),
      globular_vcomp_vcomp (hcomp (cellId F.loose) (leftUnitorInv m)),
      vcomp_vcomp_globular (hcomp F.counit (hcomp F.unit (cellId m))),
      PseudoDoubleCategory.leftUnitor_naturality β,
      ← globular_vcomp_vcomp (hcomp F.counit (hcomp F.unit (cellId m))),
      ← Globular.comp_vcomp, Globular.comp_def, conjoint_slideLeft_right_inv_aux,
      PseudoDoubleCategory.id_vcomp]

@[simp]
theorem slideLeftEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (α : Cell m n f g) :
    F.slideLeftEquiv α =
      vcomp (hcomp F.counit α) (leftUnitor n) (Category.comp_id _) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem slideLeftEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (β : Cell (F.loose ⊙ m) n (𝟙 c) g) :
    F.slideLeftEquiv.symm β =
      vcomp (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m)) (Category.id_comp _)
          (Category.id_comp _))
        β (Category.comp_id _) (Category.id_comp _) :=
  (rfl)

/-- Slide the right frame `g` of a cell onto its bottom boundary as a conjoint `g^*`. -/
def slideRightEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (G : Conjoint g) : Cell m n f g ≃ Cell m (n ⊙ G.loose) f (𝟙 b) where
  toFun α := vcomp (rightUnitorInv m) (hcomp α G.unit) (Category.id_comp _) (Category.id_comp _)
  invFun β :=
    vcomp (vcomp β (hcomp (cellId n) G.counit) (Category.comp_id _) (Category.id_comp _))
      (rightUnitor n) (Category.comp_id _) (Category.comp_id _)
  left_inv α := by
    dsimp only
    rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
      PseudoDoubleCategory.vcomp_id, G.unit_vcomp_counit]
    exact rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor α
  right_inv β := by
    dsimp only
    rw [hcomp_vcomp_idRight, hcomp_vcomp_idLeft, ← PseudoDoubleCategory.unitCell_id b,
      ← globular_vcomp_vcomp (rightUnitorInv m), ← globular_vcomp_vcomp (rightUnitorInv m),
      ← PseudoDoubleCategory.rightUnitorInv_naturality β,
      PseudoDoubleCategory.vcomp_assoc β (rightUnitorInv (n ⊙ G.loose)) _
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      vcomp_globular_vcomp β, conjoint_slideRight_right_inv_aux, PseudoDoubleCategory.vcomp_id]

@[simp]
theorem slideRightEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G : Conjoint g) (α : Cell m n f g) :
    G.slideRightEquiv α =
      vcomp (rightUnitorInv m) (hcomp α G.unit) (Category.id_comp _) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem slideRightEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G : Conjoint g) (β : Cell m (n ⊙ G.loose) f (𝟙 b)) :
    G.slideRightEquiv.symm β =
      vcomp (vcomp β (hcomp (cellId n) G.counit) (Category.comp_id _) (Category.id_comp _))
        (rightUnitor n) (Category.comp_id _) (Category.comp_id _) :=
  (rfl)

theorem slideLeftEquiv_vcomp_left {a b c d b' : D} {m' : Loose a b'} {m : Loose a b}
    {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ b} {hg' : b' ⟶ d}
    (F : Conjoint f) (φ : Cell m' m (𝟙 a) h) (α : Cell m n f g)
    (hg : h ≫ g = hg' := by cat_disch) :
    F.slideLeftEquiv (vcomp φ α (Category.id_comp f) hg) =
      vcomp (hcomp (cellId F.loose) φ) (F.slideLeftEquiv α) (Category.id_comp _) hg := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_idLeft_vcomp F.counit φ α hg, vcomp_vcomp_globular]

theorem slideLeftEquiv_vcomp_right {a b c d d' : D} {m : Loose a b} {n : Loose c d}
    {n' : Loose c d'} {f : a ⟶ c} {g : b ⟶ d} {k : d ⟶ d'} {hg' : b ⟶ d'}
    (F : Conjoint f) (α : Cell m n f g) (ψ : Cell n n' (𝟙 c) k)
    (hg : g ≫ k = hg' := by cat_disch) :
    F.slideLeftEquiv (vcomp α ψ (Category.comp_id f) hg) =
      vcomp (F.slideLeftEquiv α) ψ (Category.comp_id _) hg := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_idRight_vcomp F.counit α ψ hg, ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit α) (hcomp (unitCell (𝟙 c)) ψ)
      (leftUnitor n') (Category.comp_id _) hg (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) hg,
    PseudoDoubleCategory.leftUnitor_naturality ψ, ← vcomp_globular_vcomp (hcomp F.counit α)]

theorem slideRightEquiv_vcomp_left {a b c d a' : D} {m' : Loose a' b} {m : Loose a b}
    {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} {h : a' ⟶ a} {hf' : a' ⟶ c}
    (G : Conjoint g) (φ : Cell m' m h (𝟙 b)) (α : Cell m n f g)
    (hf : h ≫ f = hf' := by cat_disch) :
    G.slideRightEquiv (vcomp φ α hf (Category.id_comp g)) =
      vcomp φ (G.slideRightEquiv α) hf (Category.id_comp _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_idLeft φ α G.unit hf, ← PseudoDoubleCategory.unitCell_id b,
    ← globular_vcomp_vcomp (rightUnitorInv m'), ← PseudoDoubleCategory.rightUnitorInv_naturality φ,
    PseudoDoubleCategory.vcomp_assoc φ (rightUnitorInv m) (hcomp α G.unit)
      (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
      hf (Category.id_comp _) hf (Category.id_comp _)]

theorem slideRightEquiv_vcomp_right {a b c d c' : D} {m : Loose a b} {n : Loose c d}
    {n' : Loose c' d} {f : a ⟶ c} {g : b ⟶ d} {k : c ⟶ c'} {hf' : a ⟶ c'}
    (G : Conjoint g) (α : Cell m n f g) (ψ : Cell n n' k (𝟙 d))
    (hf : f ≫ k = hf' := by cat_disch) :
    G.slideRightEquiv (vcomp α ψ hf (Category.comp_id g)) =
      vcomp (G.slideRightEquiv α) (hcomp ψ (cellId G.loose)) hf (Category.comp_id _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_idRight α ψ G.unit hf, ← globular_vcomp_vcomp (rightUnitorInv m)]

theorem slideLeftEquiv_id_apply {a b d : D} {m : Loose a b} {n : Loose a d} {g : b ⟶ d}
    (α : Cell m n (𝟙 a) g) :
    (Conjoint.id a).slideLeftEquiv α =
      vcomp (leftUnitor m) α (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideLeftEquiv_apply, id_counit, ← PseudoDoubleCategory.unitCell_id a]
  exact PseudoDoubleCategory.leftUnitor_naturality α

theorem slideRightEquiv_id_apply {a b c : D} {m : Loose a b} {n : Loose c b} {f : a ⟶ c}
    (α : Cell m n f (𝟙 b)) :
    (Conjoint.id b).slideRightEquiv α =
      vcomp α (rightUnitorInv n) (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideRightEquiv_apply, id_unit, ← PseudoDoubleCategory.unitCell_id b]
  exact (PseudoDoubleCategory.rightUnitorInv_naturality α).symm

theorem slideLeftEquiv_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (h : f = f') (α : Cell m n f g) :
    (F.cast h).slideLeftEquiv (α.cast h rfl) = F.slideLeftEquiv α := by
  subst h; simp only [slideLeftEquiv_apply, cast_counit, Cell.cast_rfl]; rfl

theorem slideRightEquiv_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g g' : b ⟶ d} (G : Conjoint g) (h : g = g') (α : Cell m n f g) :
    (G.cast h).slideRightEquiv (α.cast rfl h) = G.slideRightEquiv α := by
  subst h; simp only [slideRightEquiv_apply, cast_unit, Cell.cast_rfl]; rfl

theorem slideLeftEquiv_uniqueUpToIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F₁ F₂ : Conjoint f) (α : Cell m n f g) :
    vcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId m)) (F₂.slideLeftEquiv α)
        (Category.id_comp _) (Category.id_comp _) =
      F₁.slideLeftEquiv α := by
  simp only [slideLeftEquiv_apply]
  rw [← vcomp_vcomp_globular, ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
    uniqueUpToIso_hom_vcomp_counit, PseudoDoubleCategory.id_vcomp]

theorem slideRightEquiv_uniqueUpToIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (G₁ G₂ : Conjoint g) (α : Cell m n f g) :
    vcomp (G₁.slideRightEquiv α) (hcomp (cellId n) (G₁.uniqueUpToIso G₂).hom)
        (Category.comp_id _) (Category.comp_id _) =
      G₂.slideRightEquiv α := by
  simp only [slideRightEquiv_apply]
  rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    PseudoDoubleCategory.vcomp_id, G₁.unit_vcomp_uniqueUpToIso_hom]

theorem slideRightEquiv_slideLeftEquiv {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Conjoint g) (α : Cell m n f g) :
    G.slideRightEquiv (F.slideLeftEquiv α) = F.slideLeftEquiv (G.slideRightEquiv α) := by
  simp only [slideRightEquiv_apply, slideLeftEquiv_apply]
  have hmid :
      vcomp (associatorInv F.loose m (looseId b))
          (vcomp (hcomp (hcomp F.counit α) G.unit) (associator (looseId c) n G.loose)
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp F.counit (hcomp α G.unit) := by
    rw [PseudoDoubleCategory.associator_naturality F.counit α G.unit,
      ← globular_vcomp_vcomp (associatorInv F.loose m (looseId b)),
      PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp (rightUnitorInv (F.loose ⊙ m))
        (hcomp (vcomp (hcomp F.counit α) (leftUnitor n) (Category.comp_id _) (Category.comp_id _))
          G.unit) (Category.id_comp _) (Category.id_comp _)
      = vcomp (rightUnitorInv (F.loose ⊙ m))
          (vcomp (hcomp (hcomp F.counit α) G.unit) (hcomp (leftUnitor n) (cellId G.loose))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [hcomp_vcomp_idRight]
    _ = vcomp (vcomp (hcomp (cellId F.loose) (rightUnitorInv m))
            (associatorInv F.loose m (looseId b)) (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (hcomp F.counit α) G.unit)
            (vcomp (associator (looseId c) n G.loose) (leftUnitor (n ⊙ G.loose))
              (Category.id_comp _) (Category.id_comp _))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [rightUnitorInv_comp_eq, ← associator_vcomp_leftUnitor]
    _ = vcomp (hcomp (cellId F.loose) (rightUnitorInv m))
          (vcomp (hcomp F.counit (hcomp α G.unit)) (leftUnitor (n ⊙ G.loose))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [globular_vcomp_vcomp (hcomp (cellId F.loose) (rightUnitorInv m)),
            ← vcomp_globular_vcomp (hcomp (hcomp F.counit α) G.unit),
            ← PseudoDoubleCategory.vcomp_assoc (associatorInv F.loose m (looseId b))
              (vcomp (hcomp (hcomp F.counit α) G.unit) (associator (looseId c) n G.loose)
                (Category.comp_id _) (Category.id_comp _))
              (leftUnitor (n ⊙ G.loose))
              (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)
              (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
            hmid]
    _ = vcomp (hcomp F.counit (vcomp (rightUnitorInv m) (hcomp α G.unit)
            (Category.id_comp _) (Category.id_comp _)))
          (leftUnitor (n ⊙ G.loose)) (Category.comp_id _) (Category.id_comp _) := by
          rw [hcomp_idLeft_vcomp, vcomp_vcomp_globular]

end Conjoint

/-! ### Double-sliding equivalences, naturality, and unit-cell checks -/

namespace Companion

/-- First sliding bijection: `Cell m n f g ≃ Globular (m ⊙ g_!) (f_! ⊙ n)`. -/
def slideEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) : Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n) :=
  F.slideLeftEquiv.trans G.slideRightEquiv

@[simp]
theorem slideEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    F.slideEquiv G α = G.slideRightEquiv (F.slideLeftEquiv α) :=
  (rfl)

@[simp]
theorem slideEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (F.slideEquiv G).symm β = F.slideLeftEquiv.symm (G.slideRightEquiv.symm β) :=
  (rfl)

theorem slideEquiv_apply_comm {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    F.slideEquiv G α = F.slideLeftEquiv (G.slideRightEquiv α) :=
  slideRightEquiv_slideLeftEquiv F G α

/-- Naturality of `Companion.slideEquiv` in globular cells. -/
theorem slideEquiv_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g)
    (φ : Globular m' m) (ψ : Globular n n') (α : Cell m n f g) :
    F.slideEquiv G (vcomp (vcomp φ α (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp (hcomp φ (cellId G.loose)) (F.slideEquiv G α)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId F.loose) ψ) (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideEquiv_apply]
  rw [slideLeftEquiv_vcomp_right (α := vcomp φ α _ _), slideLeftEquiv_vcomp_left,
    slideRightEquiv_vcomp_right, slideRightEquiv_vcomp_left]

/-- Naturality of `(Companion.slideEquiv).symm` in globular cells. -/
theorem slideEquiv_symm_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g)
    (φ : Globular m' m) (ψ : Globular n n') (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (F.slideEquiv G).symm (vcomp (vcomp (hcomp φ (cellId G.loose)) β
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId F.loose) ψ) (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp φ ((F.slideEquiv G).symm β) (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _) := by
  apply (F.slideEquiv G).injective
  rw [Equiv.apply_symm_apply, slideEquiv_naturality, Equiv.apply_symm_apply]

theorem slideEquiv_id_apply {a b : D} {m n : Loose a b} (α : Globular m n) :
    (Companion.id a).slideEquiv (Companion.id b) α =
      vcomp (vcomp (rightUnitor m) α (Category.id_comp _) (Category.id_comp _))
        (leftUnitorInv n) (Category.comp_id _) (Category.comp_id _) := by
  rw [slideEquiv_apply_comm, slideLeftEquiv_apply, slideRightEquiv_apply]
  dsimp only [Companion.id]
  rw [← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality α,
    ← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.leftUnitorInv_naturality]

/-- Second sliding bijection: `Cell m n f g ≃ Globular m (f_! ⊙ n ⊙ g^*)`. -/
def slideConjointEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) :
    Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G.loose) :=
  F.slideLeftEquiv.trans G.slideRightEquiv

@[simp]
theorem slideConjointEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Conjoint g) (α : Cell m n f g) :
    F.slideConjointEquiv G α = G.slideRightEquiv (F.slideLeftEquiv α) :=
  (rfl)

@[simp]
theorem slideConjointEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Conjoint g)
    (β : Globular m ((F.loose ⊙ n) ⊙ G.loose)) :
    (F.slideConjointEquiv G).symm β = F.slideLeftEquiv.symm (G.slideRightEquiv.symm β) :=
  (rfl)

/-- Naturality of `Companion.slideConjointEquiv` in globular cells. -/
theorem slideConjointEquiv_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Conjoint g)
    (φ : Globular m' m) (ψ : Globular n n') (α : Cell m n f g) :
    F.slideConjointEquiv G (vcomp (vcomp φ α (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp φ (F.slideConjointEquiv G α) (Category.id_comp _) (Category.id_comp _))
        (hcomp (hcomp (cellId F.loose) ψ) (cellId G.loose))
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideConjointEquiv_apply]
  rw [slideLeftEquiv_vcomp_right (α := vcomp φ α _ _), slideLeftEquiv_vcomp_left,
    Conjoint.slideRightEquiv_vcomp_right, Conjoint.slideRightEquiv_vcomp_left]

/-- Naturality of `(Companion.slideConjointEquiv).symm` in globular cells. -/
theorem slideConjointEquiv_symm_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Conjoint g)
    (φ : Globular m' m) (ψ : Globular n n') (β : Globular m ((F.loose ⊙ n) ⊙ G.loose)) :
    (F.slideConjointEquiv G).symm (vcomp (vcomp φ β (Category.id_comp _) (Category.id_comp _))
        (hcomp (hcomp (cellId F.loose) ψ) (cellId G.loose))
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp φ ((F.slideConjointEquiv G).symm β) (Category.id_comp _) (Category.id_comp _))
        ψ (Category.comp_id _) (Category.comp_id _) := by
  apply (F.slideConjointEquiv G).injective
  rw [Equiv.apply_symm_apply, slideConjointEquiv_naturality, Equiv.apply_symm_apply]

theorem slideConjointEquiv_id_apply {a b : D} {m n : Loose a b} (α : Globular m n) :
    (Companion.id a).slideConjointEquiv (Conjoint.id b) α =
      vcomp (vcomp α (leftUnitorInv n) (Category.comp_id _) (Category.comp_id _))
        (rightUnitorInv (looseId a ⊙ n)) (Category.comp_id _) (Category.comp_id _) := by
  rw [slideConjointEquiv_apply, Conjoint.slideRightEquiv_apply, slideLeftEquiv_apply]
  dsimp only [Companion.id, Conjoint.id]
  rw [← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.leftUnitorInv_naturality α,
    ← PseudoDoubleCategory.unitCell_id b, ← PseudoDoubleCategory.rightUnitorInv_naturality]

/-- Sliding `unitCell f` along the left companion `F` yields `F.unit` followed by
`rightUnitorInv`. -/
theorem slideLeftEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    F.slideLeftEquiv (unitCell f) =
      vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideLeftEquiv_apply, leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
  exact (PseudoDoubleCategory.rightUnitorInv_naturality F.unit).symm

/-- Under the first sliding bijection, `unitCell f` corresponds to the unitor isomorphism
`looseId a ⊙ f_! ≅ f_! ⊙ looseId c`. -/
theorem slideEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    F.slideEquiv F (unitCell f) =
      vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, slideLeftEquiv_unitCell, slideRightEquiv_apply,
    hcomp_vcomp_idRight, F.hcomp_unit_counit, Globular.vcomp_assoc,
    ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.rightUnitor_naturality (rightUnitorInv F.loose),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.vcomp_id]

/-- For `m = looseId a`, `n = looseId c`, and `g = f`, the second sliding bijection sends
`unitCell f` to the unit of `f_! ⊣ f^*` up to a right unitor. -/
theorem slideConjointEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) (G : Conjoint f) :
    F.slideConjointEquiv G (unitCell f) =
      vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (rightUnitorInv F.loose) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideConjointEquiv_apply, slideLeftEquiv_unitCell, Conjoint.slideRightEquiv_apply,
    hcomp_vcomp_idRight, ← vcomp_vcomp_globular, leftUnitorInv_looseId_eq_rightUnitorInv_looseId]

end Companion

namespace Conjoint

/-- Third sliding bijection: `Cell m n f g ≃ Globular ((f^* ⊙ m) ⊙ g_!) n`. -/
def slideCompanionEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) :
    Cell m n f g ≃ Globular ((F.loose ⊙ m) ⊙ G.loose) n :=
  F.slideLeftEquiv.trans G.slideRightEquiv

@[simp]
theorem slideCompanionEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    F.slideCompanionEquiv G α = G.slideRightEquiv (F.slideLeftEquiv α) :=
  (rfl)

@[simp]
theorem slideCompanionEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Companion g)
    (β : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    (F.slideCompanionEquiv G).symm β = F.slideLeftEquiv.symm (G.slideRightEquiv.symm β) :=
  (rfl)

/-- Naturality of `Conjoint.slideCompanionEquiv` in globular cells. -/
theorem slideCompanionEquiv_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Companion g)
    (φ : Globular m' m) (ψ : Globular n n') (α : Cell m n f g) :
    F.slideCompanionEquiv G (vcomp (vcomp φ α (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp (hcomp (hcomp (cellId F.loose) φ) (cellId G.loose))
          (F.slideCompanionEquiv G α) (Category.id_comp _) (Category.id_comp _))
        ψ (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideCompanionEquiv_apply]
  rw [slideLeftEquiv_vcomp_right (α := vcomp φ α _ _), slideLeftEquiv_vcomp_left,
    Companion.slideRightEquiv_vcomp_right, Companion.slideRightEquiv_vcomp_left]

/-- Naturality of `(Conjoint.slideCompanionEquiv).symm` in globular cells. -/
theorem slideCompanionEquiv_symm_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Companion g)
    (φ : Globular m' m) (ψ : Globular n n') (β : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    (F.slideCompanionEquiv G).symm (vcomp (vcomp (hcomp (hcomp (cellId F.loose) φ)
            (cellId G.loose)) β (Category.id_comp _) (Category.id_comp _))
        ψ (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp φ ((F.slideCompanionEquiv G).symm β) (Category.id_comp _) (Category.id_comp _))
        ψ (Category.comp_id _) (Category.comp_id _) := by
  apply (F.slideCompanionEquiv G).injective
  rw [Equiv.apply_symm_apply, slideCompanionEquiv_naturality, Equiv.apply_symm_apply]

theorem slideCompanionEquiv_id_apply {a b : D} {m n : Loose a b} (α : Globular m n) :
    (Conjoint.id a).slideCompanionEquiv (Companion.id b) α =
      vcomp (rightUnitor (looseId a ⊙ m))
        (vcomp (leftUnitor m) α (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideCompanionEquiv_apply, Companion.slideRightEquiv_apply, slideLeftEquiv_apply]
  dsimp only [Conjoint.id, Companion.id]
  rw [← PseudoDoubleCategory.unitCell_id a, PseudoDoubleCategory.leftUnitor_naturality α,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality]

/-- Fourth sliding bijection: `Cell m n f g ≃ Globular (f^* ⊙ m) (n ⊙ g^*)`. -/
def slideEquiv {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) :
    Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose) :=
  F.slideLeftEquiv.trans G.slideRightEquiv

@[simp]
theorem slideEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (α : Cell m n f g) :
    F.slideEquiv G α = G.slideRightEquiv (F.slideLeftEquiv α) :=
  (rfl)

@[simp]
theorem slideEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Conjoint g)
    (β : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (F.slideEquiv G).symm β = F.slideLeftEquiv.symm (G.slideRightEquiv.symm β) :=
  (rfl)

theorem slideEquiv_apply_comm {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Conjoint g) (α : Cell m n f g) :
    F.slideEquiv G α = F.slideLeftEquiv (G.slideRightEquiv α) :=
  slideRightEquiv_slideLeftEquiv F G α

/-- Naturality of `Conjoint.slideEquiv` in globular cells. -/
theorem slideEquiv_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Conjoint g)
    (φ : Globular m' m) (ψ : Globular n n') (α : Cell m n f g) :
    F.slideEquiv G (vcomp (vcomp φ α (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp (hcomp (cellId F.loose) φ) (F.slideEquiv G α)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp ψ (cellId G.loose)) (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideEquiv_apply]
  rw [slideLeftEquiv_vcomp_right (α := vcomp φ α _ _), slideLeftEquiv_vcomp_left,
    slideRightEquiv_vcomp_right, slideRightEquiv_vcomp_left]

/-- Naturality of `(Conjoint.slideEquiv).symm` in globular cells. -/
theorem slideEquiv_symm_naturality {a b c d : D} {m' m : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (F : Conjoint f) (G : Conjoint g)
    (φ : Globular m' m) (ψ : Globular n n') (β : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (F.slideEquiv G).symm (vcomp (vcomp (hcomp (cellId F.loose) φ) β
          (Category.id_comp _) (Category.id_comp _))
        (hcomp ψ (cellId G.loose)) (Category.comp_id _) (Category.comp_id _)) =
      vcomp (vcomp φ ((F.slideEquiv G).symm β) (Category.id_comp _) (Category.id_comp _)) ψ
        (Category.comp_id _) (Category.comp_id _) := by
  apply (F.slideEquiv G).injective
  rw [Equiv.apply_symm_apply, slideEquiv_naturality, Equiv.apply_symm_apply]

theorem slideEquiv_id_apply {a b : D} {m n : Loose a b} (α : Globular m n) :
    (Conjoint.id a).slideEquiv (Conjoint.id b) α =
      vcomp (vcomp (leftUnitor m) α (Category.id_comp _) (Category.id_comp _))
        (rightUnitorInv n) (Category.comp_id _) (Category.comp_id _) := by
  rw [slideEquiv_apply_comm, slideLeftEquiv_apply, slideRightEquiv_apply]
  dsimp only [Conjoint.id]
  rw [← PseudoDoubleCategory.unitCell_id b, ← PseudoDoubleCategory.rightUnitorInv_naturality α,
    ← PseudoDoubleCategory.unitCell_id a, PseudoDoubleCategory.leftUnitor_naturality,
    ← vcomp_globular_vcomp]

end Conjoint

end

end TauCeti
