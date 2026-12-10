/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding cells across companions

In a pseudo double category `D`, companions `F : Companion f` (`f : a ⟶ c`) and
`G : Companion g` (`g : b ⟶ d`) allow tight frames to be traded for loose compositions on either
side of a cell `α : Cell m n f g`:

* `TauCeti.Companion.slideEquiv`: for companions `F : Companion f` and `G : Companion g`,
  `Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)`.

The sliding equivalence is natural in `m` and `n` with respect to globular cells and maps `unitCell`
to the composite unitor isomorphism. Compatibility with tight and loose composition lives in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Comp`, and the dual conjoint
sliding and framed mate equivalences live in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Conjoint`.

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

section CompanionSlide

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private def companionSlideFun {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) : Globular (m ⊙ G.loose) (F.loose ⊙ n) :=
  vcomp
    (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F.unit (hcomp α G.counit))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
    (hcomp (cellId F.loose) (rightUnitor n))
    (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d))

private def companionSlideInv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) : Cell m n f g :=
  vcomp
    (vcomp
      (vcomp
        (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (hcomp F.counit (cellId n)) (Category.id_comp f) (Category.comp_id g))
    (leftUnitor n) (Category.comp_id f) (Category.comp_id g)

private theorem companionSlide_left_inv_top {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m : Loose a b} {n : Loose c d}
    (α : Cell m n f g) :
    vcomp
        (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F.unit (hcomp α G.counit))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      vcomp (leftUnitorInv m)
        (hcomp F.unit (vcomp (rightUnitorInv m) (hcomp α (unitCell g))
          (Category.id_comp f) (Category.id_comp g)))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
  rw [← vcomp_globular_vcomp (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (β := leftUnitorInv (m ⊙ G.loose)) (γ := hcomp F.unit (hcomp α G.counit)),
    PseudoDoubleCategory.leftUnitorInv_naturality, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) _ (hcomp F.unit (hcomp α G.counit))
      (Category.id_comp (𝟙 a)) (Category.id_comp g) (Category.id_comp (𝟙 a)) (Category.comp_id g)
      (Category.id_comp (𝟙 a)) (Category.comp_id g) (Category.id_comp (𝟙 a)) (Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp f)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (hcomp α G.counit) (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp f) (Category.comp_id g)
      (Category.id_comp f) (Category.comp_id g) (Category.id_comp f) (Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit]

private theorem companionSlide_left_inv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) :
    companionSlideInv F G m n (companionSlideFun F G m n α) = α := by
  unfold companionSlideInv companionSlideFun
  rw [← vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (β := vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F.unit (hcomp α G.counit))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
      (γ := hcomp (cellId F.loose) (rightUnitor n)),
    companionSlide_left_inv_top,
    vcomp_vcomp_globular (α := leftUnitorInv m)
      (β := hcomp F.unit (vcomp (rightUnitorInv m) (hcomp α (unitCell g))
        (Category.id_comp f) (Category.id_comp g)))
      (γ := hcomp (cellId F.loose) (rightUnitor n))]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [← PseudoDoubleCategory.vcomp_id F.unit,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a))
        (hg := Category.comp_id f) (hh := Category.comp_id g),
      PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor α,
      PseudoDoubleCategory.vcomp_id F.unit]
  rw [globular_vcomp_vcomp (α := leftUnitorInv m) (β := hcomp F.unit α)
      (γ := hcomp F.counit (cellId n)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
      (hh := Category.comp_id g),
    F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
  exact PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor α

private theorem companionSlide_right_inv_top {a b d : D} {g : b ⟶ d}
    (G : Companion g) (m : Loose a b) :
    hcomp (cellId (looseId a))
        (hcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g)) G.counit) =
      vcomp
        (vcomp (hcomp (cellId (looseId a)) (hcomp (rightUnitorInv m) (cellId G.loose)))
          (hcomp (cellId (looseId a)) (associator m (looseId b) G.loose))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (vcomp
          (hcomp (cellId (looseId a))
            (hcomp (cellId m) (vcomp (leftUnitor G.loose) (rightUnitorInv G.loose)
              (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 d)))))
          (hcomp (cellId (looseId a)) (associatorInv m G.loose (looseId d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.id_vcomp G.counit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp g)
        (hh := Category.id_comp (𝟙 d)),
      hcomp_hcomp_eq_associator_vcomp (cellId m) G.unit G.counit, G.hcomp_unit_counit,
      PseudoDoubleCategory.vcomp_assoc (associator m (looseId b) G.loose) _
        (associatorInv m G.loose (looseId d)) (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d))]
  rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 a)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]
  simp only [PseudoDoubleCategory.vcomp_assoc_globular_left]

private theorem companionSlide_right_inv_bot {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    hcomp F.unit
        (hcomp (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d))) (cellId (looseId d))) =
      vcomp
        (vcomp
          (hcomp (cellId (looseId a)) (associator F.loose n (looseId d)))
          (vcomp (associatorInv (looseId a) F.loose (n ⊙ looseId d))
            (hcomp (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
              (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c))) (cellId (n ⊙ looseId d)))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (vcomp
          (associator F.loose (looseId c) (n ⊙ looseId d))
          (vcomp (hcomp (cellId F.loose) (associatorInv (looseId c) n (looseId d)))
            (hcomp (cellId F.loose) (hcomp (leftUnitor n) (cellId (looseId d))))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.id_vcomp (cellId (looseId d)),
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 d))
        (hh := Category.id_comp (𝟙 d)),
      hcomp_hcomp_eq_associator_vcomp F.counit (cellId n) (cellId (looseId d)),
      PseudoDoubleCategory.hcomp_cellId n (looseId d)]
  rw [← PseudoDoubleCategory.vcomp_id F.unit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a)) (hg := Category.comp_id f)
      (hh := Category.comp_id (𝟙 d)),
    ← PseudoDoubleCategory.vcomp_id F.unit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a)) (hg := Category.comp_id f)
      (hh := Category.comp_id (𝟙 d)),
    ← PseudoDoubleCategory.id_vcomp F.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp f)
      (hh := Category.comp_id (𝟙 d)),
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId (n ⊙ looseId d)),
    F.hcomp_unit_counit]
  simp only [← Globular.comp_def, Globular.comp_assoc]

private theorem companionSlide_right_inv_bicat {a b c d : D}
    (f' : Loose a c) (g' : Loose b d) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ g') (f' ⊙ n)) :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
    let m' : a' ⟶ b' := m; let n' : c' ⟶ d' := n
    let fl : a' ⟶ c' := f'; let gl : b' ⟶ d' := g'
    let β' : m' ≫ gl ⟶ fl ≫ n' := β
    let top := (𝟙 a' ◁ ((ρ_ m').inv ▷ gl) ≫ 𝟙 a' ◁ (α_ m' (𝟙 b') gl).hom) ≫
      (𝟙 a' ◁ (m' ◁ ((λ_ gl).hom ≫ (ρ_ gl).inv)) ≫ 𝟙 a' ◁ (α_ m' gl (𝟙 d')).inv)
    let bot := (𝟙 a' ◁ (α_ fl n' (𝟙 d')).hom ≫
        ((α_ (𝟙 a') fl (n' ≫ 𝟙 d')).inv ≫ ((λ_ fl).hom ≫ (ρ_ fl).inv) ▷ (n' ≫ 𝟙 d'))) ≫
      ((α_ fl (𝟙 c') (n' ≫ 𝟙 d')).hom ≫
        (fl ◁ (α_ (𝟙 c') n' (𝟙 d')).inv ≫ fl ◁ ((λ_ n').hom ▷ 𝟙 d')))
    ((λ_ (m' ≫ gl)).inv ≫ ((top ≫ (𝟙 a' ◁ (β' ▷ 𝟙 d'))) ≫ bot)) ≫
      (fl ◁ (ρ_ n').hom) = β' := by
  intro a' b' c' d' m' n' fl gl β' top bot
  have h1 : (λ_ (m' ≫ gl)).inv ≫ (top ≫ 𝟙 a' ◁ (β' ▷ 𝟙 d')) =
      (ρ_ (m' ≫ gl)).inv ≫ (β' ▷ 𝟙 d') ≫ (λ_ ((fl ≫ n') ≫ 𝟙 d')).inv := by
    dsimp only [top]
    rw [← CategoryTheory.Bicategory.whiskerLeft_comp,
      ← CategoryTheory.Bicategory.whiskerLeft_comp,
      ← CategoryTheory.Bicategory.whiskerLeft_comp,
      ← CategoryTheory.Bicategory.whiskerLeft_comp,
      (CategoryTheory.Bicategory.leftUnitor_naturality _).symm]
    bicategory
  rw [← Category.assoc, ← Category.assoc, h1]
  bicategory

private theorem companionSlide_right_inv_mid {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    hcomp F.unit
        (hcomp
          (vcomp
            (vcomp
              (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
                (Category.id_comp (𝟙 a)) (Category.id_comp g))
                β (Category.comp_id (𝟙 a)) (Category.comp_id g))
              (hcomp F.counit (cellId n)) (Category.id_comp f) (Category.comp_id g))
            (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
          G.counit) =
      vcomp
        (vcomp
          (hcomp (cellId (looseId a))
            (hcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
              (Category.id_comp (𝟙 a)) (Category.id_comp g)) G.counit))
          (hcomp (cellId (looseId a)) (hcomp β (cellId (looseId d))))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp F.unit
          (hcomp (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
            (Category.comp_id f) (Category.comp_id (𝟙 d))) (cellId (looseId d))))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  conv_lhs =>
    arg 2
    rw [vcomp_vcomp_globular (α := vcomp _ β (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (β := hcomp F.counit (cellId n)) (γ := leftUnitor n),
      ← PseudoDoubleCategory.vcomp_id G.counit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id g)
        (hh := Category.comp_id (𝟙 d)),
      ← PseudoDoubleCategory.vcomp_id G.counit,
      PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a)) (hg := Category.comp_id g)
        (hh := Category.comp_id (𝟙 d))]
  conv_lhs =>
    rw [← PseudoDoubleCategory.id_vcomp F.unit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp f)
        (hh := Category.comp_id (𝟙 d))]
    arg 1
    rw [← PseudoDoubleCategory.id_vcomp (cellId (looseId a)),
      PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
        (hg := Category.id_comp (𝟙 a)) (hh := Category.id_comp (𝟙 d))]

private theorem companionSlide_right_inv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    companionSlideFun F G m n (companionSlideInv F G m n β) = β := by
  unfold companionSlideFun companionSlideInv
  rw [companionSlide_right_inv_mid, companionSlide_right_inv_top, companionSlide_right_inv_bot]
  have hbicat := companionSlide_right_inv_bicat F.loose G.loose m n β
  simp only [LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

/-- Sliding a cell across two companions `F : Companion f` and `G : Companion g`:
`Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)`. -/
def Companion.slideEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n) where
  toFun := companionSlideFun F G m n
  invFun := companionSlideInv F G m n
  left_inv := companionSlide_left_inv F G m n
  right_inv := companionSlide_right_inv F G m n

namespace Companion

theorem slideEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) :
    slideEquiv F G m n α =
      vcomp
        (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F.unit (hcomp α G.counit))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp (cellId F.loose) (rightUnitor n))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := (rfl)

theorem slideEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideEquiv F G m n).symm β =
      vcomp
        (vcomp
          (vcomp
            (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
              (Category.id_comp (𝟙 a)) (Category.id_comp g))
            β (Category.comp_id (𝟙 a)) (Category.comp_id g))
          (hcomp F.counit (cellId n)) (Category.id_comp f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) := (rfl)

/-- Naturality of `(Companion.slideEquiv F G m n).symm` under precomposition with a globular
cell. -/
theorem slideEquiv_symm_vcomp_globular_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m m' : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideEquiv F G m' n).symm (Globular.comp (Globular.whiskerRight φ G.loose) β) =
      vcomp φ ((slideEquiv F G m n).symm β) (Category.id_comp f) (Category.id_comp g) := by
  simp only [slideEquiv_symm_apply, Globular.comp_def, Globular.whiskerRight_def]
  rw [PseudoDoubleCategory.vcomp_assoc_globular_left φ _ (leftUnitor n),
    PseudoDoubleCategory.vcomp_assoc_globular_left φ _ (hcomp F.counit (cellId n)),
    PseudoDoubleCategory.vcomp_assoc_globular_left φ _ β,
    ← vcomp_globular_vcomp (α := vcomp (rightUnitorInv m') (hcomp (cellId m') G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)) (β := hcomp φ (cellId G.loose)) (γ := β),
    vcomp_vcomp_globular (α := rightUnitorInv m') (β := hcomp (cellId m') G.unit)
      (γ := hcomp φ (cellId G.loose)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp (𝟙 b))
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id φ, ← PseudoDoubleCategory.id_vcomp G.unit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 a)) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.unitCell_id b,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m') (hcomp φ (unitCell (𝟙 b)))
      (hcomp (cellId m) G.unit) (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g),
    ← PseudoDoubleCategory.rightUnitorInv_naturality φ,
    PseudoDoubleCategory.vcomp_assoc φ (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)]

/-- Naturality of `(Companion.slideEquiv F G m n).symm` under postcomposition with a globular
cell. -/
theorem slideEquiv_symm_vcomp_globular_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) (ψ : Globular n n') :
    (slideEquiv F G m n').symm (Globular.comp β (Globular.whiskerLeft F.loose ψ)) =
      vcomp ((slideEquiv F G m n).symm β) ψ (Category.comp_id f) (Category.comp_id g) := by
  simp only [slideEquiv_symm_apply, Globular.comp_def, Globular.whiskerLeft_def]
  rw [← vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)) (β := β) (γ := hcomp (cellId F.loose) ψ),
    vcomp_globular_vcomp (α := vcomp _ β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (β := hcomp (cellId F.loose) ψ) (γ := hcomp F.counit (cellId n'))]
  conv_lhs =>
    arg 1; arg 2
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 c))
        (hh := Category.comp_id (𝟙 d)),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp ψ,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp (𝟙 c))
        (hh := Category.id_comp (𝟙 d))]
  rw [vcomp_vcomp_globular (α := vcomp _ β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (β := vcomp (hcomp F.counit (cellId n)) (hcomp (cellId (looseId c)) ψ)
        (Category.comp_id f) (Category.comp_id (𝟙 d)))
      (γ := leftUnitor n'),
    vcomp_vcomp_globular (α := hcomp F.counit (cellId n)) (β := hcomp (cellId (looseId c)) ψ)
      (γ := leftUnitor n'),
    ← PseudoDoubleCategory.unitCell_id c, PseudoDoubleCategory.leftUnitor_naturality ψ,
    ← vcomp_vcomp_globular (α := hcomp F.counit (cellId n)) (β := leftUnitor n) (γ := ψ),
    ← vcomp_vcomp_globular (α := vcomp _ β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (β := vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)))
      (γ := ψ),
    ← vcomp_vcomp_globular (α := vcomp _ β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (β := hcomp F.counit (cellId n)) (γ := leftUnitor n)]

/-- Naturality of `Companion.slideEquiv` in its top loose arrow. -/
@[simp]
theorem slideEquiv_vcomp_globular_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m m' : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideEquiv F G m' n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerRight φ G.loose) (slideEquiv F G m n α) := by
  rw [← Equiv.eq_symm_apply, slideEquiv_symm_vcomp_globular_left, Equiv.symm_apply_apply]

/-- Naturality of `Companion.slideEquiv` in its bottom loose arrow. -/
@[simp]
theorem slideEquiv_vcomp_globular_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (ψ : Globular n n') :
    slideEquiv F G m n' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideEquiv F G m n α) (Globular.whiskerLeft F.loose ψ) := by
  rw [← Equiv.eq_symm_apply, slideEquiv_symm_vcomp_globular_right, Equiv.symm_apply_apply]

/-- Changing the chosen companions in `Companion.slideEquiv` conjugates by `uniqueUpToIso`. -/
theorem slideEquiv_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) :
    slideEquiv F₂ G₂ m n α =
      Globular.comp (Globular.whiskerLeft m (G₂.uniqueUpToIso G₁).hom)
        (Globular.comp (slideEquiv F₁ G₁ m n α)
          (Globular.whiskerRight (F₁.uniqueUpToIso F₂).hom n)) := by
  rw [← Equiv.eq_symm_apply]
  simp only [slideEquiv_symm_apply, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def]
  rw [← vcomp_vcomp_globular (α := vcomp (rightUnitorInv m) (hcomp (cellId m) G₂.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (β := hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G₂.unit)
      (hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom) (g₂₃ := g) (g₁₂₃ := g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g)
      (Category.id_comp (𝟙 a)) (Category.comp_id g)
      (Category.id_comp (𝟙 a)) (Category.comp_id g)
      (Category.id_comp (𝟙 a)) (Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp (𝟙 b))
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, G₂.unit_vcomp_uniqueUpToIso_hom,
    ← vcomp_vcomp_globular (γ := hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)),
    vcomp_globular_vcomp (α := vcomp _ (slideEquiv F₁ G₁ m n α)
        (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (β := hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (γ := hcomp F₂.counit (cellId n)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 c))
      (hh := Category.comp_id (𝟙 d)),
    PseudoDoubleCategory.id_vcomp, F₁.uniqueUpToIso_hom_vcomp_counit]
  exact ((slideEquiv F₁ G₁ m n).left_inv α).symm

/-- For identity companions `Companion.id a` and `Companion.id b`, `Companion.slideEquiv`
conjugates a globular cell by the right and inverse left unitors. -/
theorem slideEquiv_globular {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideEquiv (Companion.id a) (Companion.id b) m n α =
      Globular.comp (rightUnitor m) (Globular.comp α (leftUnitorInv n)) := by
  let φ : Globular (m ⊙ (Companion.id b).loose) ((Companion.id a).loose ⊙ n) :=
    Globular.comp (rightUnitor m) (Globular.comp α (leftUnitorInv n))
  have h : ((Companion.id a).slideEquiv (Companion.id b) m n).symm φ = α := by
    dsimp only [φ]
    rw [slideEquiv_symm_apply]
    simp only [Companion.id_loose, Companion.id_unit, Companion.id_counit,
      PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id]
    let m' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := m
    let n' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := n
    let α' : m' ⟶ n' := α
    have hb :
        ((CategoryTheory.Bicategory.rightUnitor m').inv ≫
          ((CategoryTheory.Bicategory.rightUnitor m').hom ≫ α' ≫
            (CategoryTheory.Bicategory.leftUnitor n').inv)) ≫
          (CategoryTheory.Bicategory.leftUnitor n').hom = α' := by bicategory
    dsimp only [m', n', α', Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory,
      LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
    simpa only [LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
      LooseBicat.rightUnitor_inv, Globular.comp_def, PseudoDoubleCategory.vcomp_assoc_globular_left,
      PseudoDoubleCategory.vcomp_assoc_globular_right] using hb
  have he := congrArg ((Companion.id a).slideEquiv (Companion.id b) m n) h.symm
  rw [Equiv.apply_symm_apply] at he
  exact he

/-- Sliding an identity cell across identity companions gives the composite of unitors. -/
theorem slideEquiv_cellId {a b : D} (m : Loose a b) :
    slideEquiv (Companion.id a) (Companion.id b) m m (cellId m) =
      Globular.comp (rightUnitor m) (leftUnitorInv m) := by
  rw [slideEquiv_globular, ← Globular.id_def m, Globular.id_comp]

private theorem comp_leftUnitorInv_leftUnitor {a b : D} (m : Loose a b) :
    vcomp (leftUnitorInv m) (leftUnitor m)
      (Category.id_comp _) (Category.id_comp _) = cellId m := by
  let m' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := m
  have hb : (CategoryTheory.Bicategory.leftUnitor m').inv ≫
      (CategoryTheory.Bicategory.leftUnitor m').hom = 𝟙 m' := by simp
  dsimp only [m', Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
  simpa only [LooseBicat.leftUnitor_inv, LooseBicat.leftUnitor_hom, Globular.comp_def,
    ← Globular.id_def m] using hb

/-- Under `Companion.slideEquiv F F`, `unitCell f` corresponds to the composite unitor
`looseId a ⊙ F.loose ⟶ F.loose ⊙ looseId c`. -/
@[simp]
theorem slideEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    slideEquiv F F (looseId a) (looseId c) (unitCell f) =
      Globular.comp (leftUnitor F.loose) (rightUnitorInv F.loose) := by
  rw [← Equiv.eq_symm_apply]
  simp only [slideEquiv_symm_apply, Globular.comp_def]
  rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.leftUnitorInv_naturality F.unit,
    vcomp_vcomp_globular (α := F.unit) (β := leftUnitorInv F.loose)
      (γ := vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
        (Category.id_comp _) (Category.id_comp _))]
  conv_rhs =>
    arg 1; arg 1; arg 2
    rw [← vcomp_vcomp_globular (α := leftUnitorInv F.loose) (β := leftUnitor F.loose)
        (γ := rightUnitorInv F.loose),
      comp_leftUnitorInv_leftUnitor]
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc F.unit (rightUnitorInv F.loose)
      (hcomp F.counit (cellId (looseId c))) (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 c)
      (f₁₂₃ := f) (g₁₂₃ := f),
    ← PseudoDoubleCategory.unitCell_id c, ← PseudoDoubleCategory.rightUnitorInv_naturality F.counit,
    ← PseudoDoubleCategory.vcomp_assoc F.unit F.counit (rightUnitorInv (looseId c))
      (f₁₂ := f) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 c) (f₁₂₃ := f) (g₁₂₃ := f),
    F.unit_vcomp_counit, ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    PseudoDoubleCategory.vcomp_assoc (unitCell f) (leftUnitorInv (looseId c))
      (leftUnitor (looseId c)) (f₁₂ := f) (g₁₂ := f) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 c)
      (f₁₂₃ := f) (g₁₂₃ := f),
    comp_leftUnitorInv_leftUnitor, PseudoDoubleCategory.vcomp_id]

/-- The image of `unitCell f` under `Companion.slideEquiv F F` is the canonical unitor
isomorphism `(leftUnitor F.loose).trans (rightUnitor F.loose).symm` in `LooseBicat D`. -/
theorem slideEquiv_unitCell_eq_iso {a c : D} {f : a ⟶ c} (F : Companion f) :
    slideEquiv F F (looseId a) (looseId c) (unitCell f) =
      ((CategoryTheory.Bicategory.leftUnitor (a := (⟨a⟩ : LooseBicat D)) (b := ⟨c⟩)
          F.loose).trans
        (CategoryTheory.Bicategory.rightUnitor (a := (⟨a⟩ : LooseBicat D)) (b := ⟨c⟩)
          F.loose).symm).hom := by
  rw [slideEquiv_unitCell]
  simp only [Iso.trans_hom, Iso.symm_hom, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.comp₂_def]

end Companion

end CompanionSlide

end TauCeti
