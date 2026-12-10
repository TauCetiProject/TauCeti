/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding cells across companions

In a pseudo double category `D`, companions `F : Companion f` (`f : a ⟶ c`) and
`G : Companion g` (`g : b ⟶ d`) allow tight frames to be traded for loose compositions on either
side of a cell `α : Cell m n f g`:

* `TauCeti.Companion.slideEquiv`: for companions `F : Companion f` and `G : Companion g`,
  `Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)`.
* `TauCeti.Companion.bendTop` and `TauCeti.Companion.bendBot`: the unit and counit bend cells
  factoring `(Companion.slideEquiv F G m n).symm`, together with their naturality, whiskering,
  and cancellation laws.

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

namespace Companion

/-- Top bend cell trading a companion `G : Companion g` for a right loose composition
`m ⊙ G.loose`. -/
def bendTop {a b d : D} {g : b ⟶ d} (G : Companion g) (m : Loose a b) :
    Cell m (m ⊙ G.loose) (𝟙 a) g :=
  vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
    (Category.id_comp (𝟙 a)) (Category.id_comp g)

/-- Bottom bend cell trading a companion `F : Companion f` for a left loose composition
`F.loose ⊙ n`. -/
def bendBot {a c d : D} {f : a ⟶ c} (F : Companion f) (n : Loose c d) :
    Cell (F.loose ⊙ n) n f (𝟙 d) :=
  vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
    (Category.comp_id f) (Category.comp_id (𝟙 d))

/-- Definitional unfolding of `Companion.bendTop`. -/
theorem bendTop_def {a b d : D} {g : b ⟶ d} (G : Companion g) (m : Loose a b) :
    G.bendTop m = vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g) := (rfl)

/-- Definitional unfolding of `Companion.bendBot`. -/
theorem bendBot_def {a c d : D} {f : a ⟶ c} (F : Companion f) (n : Loose c d) :
    F.bendBot n = vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
      (Category.comp_id f) (Category.comp_id (𝟙 d)) := (rfl)

/-- Naturality of `Companion.bendTop` with respect to cells whose right frame is an identity. -/
theorem bendTop_vcomp_whiskerRight {a a' b d : D} {f : a' ⟶ a} {g : b ⟶ d}
    (G : Companion g) {m' : Loose a' b} {m : Loose a b} (α : Cell m' m f (𝟙 b)) :
    vcomp (G.bendTop m') (hcomp α (cellId G.loose))
        (Category.id_comp f) (Category.comp_id g) =
      vcomp α (G.bendTop m) (Category.comp_id f) (Category.id_comp g) := by
  rw [bendTop_def, bendTop_def, globular_vcomp_vcomp, hcomp_exchange, ← globular_vcomp_vcomp,
    ← unitCell_id b, ← rightUnitorInv_naturality, vcomp_globular_vcomp]

/-- Naturality of `Companion.bendBot` with respect to cells whose left frame is an identity. -/
theorem whiskerLeft_vcomp_bendBot {a c d d' : D} {f : a ⟶ c} {g : d ⟶ d'}
    (F : Companion f) {n : Loose c d} {n' : Loose c d'} (α : Cell n n' (𝟙 c) g) :
    vcomp (hcomp (cellId F.loose) α) (F.bendBot n')
        (Category.id_comp f) (Category.comp_id g) =
      vcomp (F.bendBot n) α (Category.comp_id f) (Category.id_comp g) := by
  rw [bendBot_def, bendBot_def, ← vcomp_vcomp_globular, hcomp_exchange, vcomp_vcomp_globular,
    ← unitCell_id c, leftUnitor_naturality, ← vcomp_globular_vcomp]

/-- Postcomposing `Companion.bendTop` with `uniqueUpToIso` switches the chosen companion. -/
theorem bendTop_vcomp_uniqueUpToIso_hom {a b d : D} {g : b ⟶ d}
    (G₁ G₂ : Companion g) (m : Loose a b) :
    vcomp (G₂.bendTop m) (hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom)
        (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      G₁.bendTop m := by
  rw [bendTop_def, bendTop_def, vcomp_vcomp_globular, ← hcomp_cellId_vcomp,
    G₂.unit_vcomp_uniqueUpToIso_hom]

/-- Precomposing `Companion.bendBot` with `uniqueUpToIso` switches the chosen companion. -/
theorem uniqueUpToIso_hom_vcomp_bendBot {a c d : D} {f : a ⟶ c}
    (F₁ F₂ : Companion f) (n : Loose c d) :
    vcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (F₂.bendBot n)
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      F₁.bendBot n := by
  rw [bendBot_def, bendBot_def, ← globular_vcomp_vcomp, ← hcomp_vcomp_cellId,
    F₁.uniqueUpToIso_hom_vcomp_counit]

/-- For the identity companion, `Companion.bendTop` simplifies to `rightUnitorInv`. -/
theorem id_bendTop {a b : D} (m : Loose a b) :
    (Companion.id b).bendTop m = rightUnitorInv m := by
  rw [bendTop_def, Companion.id_unit]
  simp only [Companion.id_loose, hcomp_cellId, vcomp_id]

/-- For the identity companion, `Companion.bendBot` simplifies to `leftUnitor`. -/
theorem id_bendBot {a b : D} (n : Loose a b) :
    (Companion.id a).bendBot n = leftUnitor n := by
  rw [bendBot_def, Companion.id_counit]
  simp only [Companion.id_loose, hcomp_cellId, id_vcomp]

/-- Evaluating `Companion.bendTop` at `looseId` yields the unit followed by `leftUnitorInv`. -/
theorem bendTop_looseId {a c : D} {f : a ⟶ c} (F : Companion f) :
    F.bendTop (looseId a) =
      vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f) := by
  rw [bendTop_def, ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId, ← unitCell_id a,
    ← leftUnitorInv_naturality]

/-- Evaluating `Companion.bendBot` at `looseId` yields `rightUnitor` followed by the counit. -/
theorem bendBot_looseId {a c : D} {f : a ⟶ c} (F : Companion f) :
    F.bendBot (looseId c) =
      vcomp (rightUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c)) := by
  rw [bendBot_def, leftUnitor_looseId_eq_rightUnitor_looseId, ← unitCell_id c,
    rightUnitor_naturality]

/-- Evaluating `Companion.bendTop` at a loose composite reassociates to left whiskering. -/
theorem bendTop_looseComp_vcomp_associator {a b c c' : D} {h : c ⟶ c'}
    (H : Companion h) (m₁ : Loose a b) (m₂ : Loose b c) :
    vcomp (H.bendTop (m₁ ⊙ m₂)) (associator m₁ m₂ H.loose)
        (Category.comp_id (𝟙 a)) (Category.comp_id h) =
      hcomp (cellId m₁) (H.bendTop m₂) := by
  rw [bendTop_def, bendTop_def, ← hcomp_cellId m₁ m₂, vcomp_vcomp_globular,
    associator_naturality, ← globular_vcomp_vcomp, rightUnitorInv_vcomp_associator,
    ← hcomp_cellId_vcomp]

/-- Evaluating `Companion.bendBot` at a loose composite reassociates to right whiskering. -/
theorem associator_vcomp_bendBot_looseComp {a a' b' c' : D} {f : a ⟶ a'}
    (F : Companion f) (n₁ : Loose a' b') (n₂ : Loose b' c') :
    vcomp (associator F.loose n₁ n₂) (F.bendBot (n₁ ⊙ n₂))
        (Category.id_comp f) (Category.id_comp (𝟙 c')) =
      hcomp (F.bendBot n₁) (cellId n₂) := by
  rw [bendBot_def, bendBot_def, ← globular_vcomp_vcomp, ← hcomp_cellId n₁ n₂,
    ← associator_naturality, vcomp_globular_vcomp, associator_vcomp_leftUnitor,
    ← hcomp_vcomp_cellId]

/-- A top bend and a bottom bend for the same companion composed horizontally cancel to the
inverse associator. -/
theorem hcomp_bendTop_bendBot {a b b' c' : D} {g : b ⟶ b'}
    (G : Companion g) (m₁ : Loose a b) (n₂ : Loose b' c') :
    hcomp (G.bendTop m₁) (G.bendBot n₂) = associatorInv m₁ G.loose n₂ := by
  rw [bendTop_def, bendBot_def, ← vcomp_hcomp_cellId_right, ← vcomp_hcomp_hcomp_cellId_left,
    hcomp_hcomp_eq_associator_vcomp (cellId m₁) G.unit (hcomp G.counit (cellId n₂)),
    vcomp_vcomp_globular,
    hcomp_hcomp_eq_associatorInv_vcomp G.unit G.counit (cellId n₂),
    vcomp_vcomp_globular, G.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b'' : LooseBicat D := ⟨b⟩
  let b''' : LooseBicat D := ⟨b'⟩; let c'' : LooseBicat D := ⟨c'⟩
  let m₁' : a' ⟶ b'' := m₁; let G' : b'' ⟶ b''' := G.loose; let n₂' : b''' ⟶ c'' := n₂
  have hb :
      CategoryTheory.Bicategory.whiskerRight (CategoryTheory.Bicategory.rightUnitor m₁').inv
          (G' ≫ n₂') ≫
        ((CategoryTheory.Bicategory.associator m₁' (𝟙 b'') (G' ≫ n₂')).hom ≫
          (CategoryTheory.Bicategory.whiskerLeft m₁'
            ((CategoryTheory.Bicategory.associator (𝟙 b'') G' n₂').inv ≫
              (CategoryTheory.Bicategory.whiskerRight
                ((CategoryTheory.Bicategory.leftUnitor G').hom ≫
                  (CategoryTheory.Bicategory.rightUnitor G').inv) n₂' ≫
                (CategoryTheory.Bicategory.associator G' (𝟙 b''') n₂').hom)) ≫
            (CategoryTheory.Bicategory.associator m₁' G' (𝟙 b''' ≫ n₂')).inv)) ≫
        CategoryTheory.Bicategory.whiskerLeft (m₁' ≫ G')
          (CategoryTheory.Bicategory.leftUnitor n₂').hom =
      (CategoryTheory.Bicategory.associator m₁' G' n₂').inv := by bicategory
  simp only [LooseBicat.hom_comp_def,
    LooseBicat.rightUnitor_inv, LooseBicat.leftUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    PseudoDoubleCategory.vcomp_assoc_globular_left] at hb ⊢
  exact hb

end Companion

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
    (vcomp (G.bendTop m) β (Category.comp_id (𝟙 a)) (Category.comp_id g))
    (F.bendBot n) (Category.id_comp f) (Category.comp_id g)

private theorem companionSlide_left_inv_top {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m : Loose a b} {n : Loose c d}
    (α : Cell m n f g) :
    vcomp (G.bendTop m)
        (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F.unit (hcomp α G.counit))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      vcomp (leftUnitorInv m)
        (hcomp F.unit (vcomp (rightUnitorInv m) (hcomp α (unitCell g))
          (Category.id_comp f) (Category.id_comp g)))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
  -- Whisker the top bend, interchange the pastings, then cancel the unit–counit pair.
  rw [← vcomp_globular_vcomp, PseudoDoubleCategory.leftUnitorInv_naturality,
    PseudoDoubleCategory.unitCell_id, globular_vcomp_vcomp, vcomp_hcomp_cellId_left,
    Companion.bendTop_def, globular_vcomp_vcomp, vcomp_hcomp_cellId_left, G.unit_vcomp_counit]

private theorem companionSlide_left_inv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) :
    companionSlideInv F G m n (companionSlideFun F G m n α) = α := by
  -- Separate the two bends, cancel each companion pair, and remove the identity unitors.
  unfold companionSlideInv companionSlideFun
  rw [← vcomp_vcomp_globular, companionSlide_left_inv_top, vcomp_vcomp_globular,
    vcomp_hcomp_hcomp_cellId_left, rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor,
    Companion.bendBot_def, ← vcomp_vcomp_globular, globular_vcomp_vcomp,
    vcomp_hcomp_hcomp_cellId_right, F.unit_vcomp_counit]
  exact PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor α

private theorem companionSlide_right_inv_top {a b d : D} {g : b ⟶ d}
    (G : Companion g) (m : Loose a b) :
    hcomp (cellId (looseId a)) (hcomp (G.bendTop m) G.counit) =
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
  -- Move the top bend through whiskering and reassociate to expose the companion triangle.
  conv_lhs =>
    arg 2
    rw [Companion.bendTop_def, ← vcomp_hcomp_cellId_right,
      hcomp_hcomp_eq_associator_vcomp (cellId m) G.unit G.counit, G.hcomp_unit_counit,
      vcomp_vcomp_globular]
  simp only [PseudoDoubleCategory.hcomp_cellId_vcomp,
    PseudoDoubleCategory.vcomp_assoc_globular_left]

private theorem companionSlide_right_inv_bot {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    hcomp F.unit (hcomp (F.bendBot n) (cellId (looseId d))) =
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
  -- Move the bottom bend through whiskering and cancel the companion triangle.
  conv_lhs =>
    arg 2
    rw [Companion.bendBot_def, hcomp_vcomp_cellId,
      hcomp_hcomp_eq_associator_vcomp F.counit (cellId n) (cellId (looseId d)),
      hcomp_cellId n (looseId d)]
  rw [← vcomp_hcomp_hcomp_cellId_left, ← vcomp_hcomp_hcomp_cellId_left,
    ← vcomp_hcomp_cellId_left,
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId (n ⊙ looseId d)),
    F.hcomp_unit_counit]
  simp only [← Globular.comp_def, Globular.comp_assoc]

private theorem companionSlide_right_inv_bicat (a' b' c' d' : LooseBicat D)
    (fl : a' ⟶ c') (gl : b' ⟶ d') (m' : a' ⟶ b') (n' : c' ⟶ d')
    (β' : m' ≫ gl ⟶ fl ≫ n') :
    let top := (𝟙 a' ◁ ((ρ_ m').inv ▷ gl) ≫ 𝟙 a' ◁ (α_ m' (𝟙 b') gl).hom) ≫
      (𝟙 a' ◁ (m' ◁ ((λ_ gl).hom ≫ (ρ_ gl).inv)) ≫ 𝟙 a' ◁ (α_ m' gl (𝟙 d')).inv)
    let bot := (𝟙 a' ◁ (α_ fl n' (𝟙 d')).hom ≫
        ((α_ (𝟙 a') fl (n' ≫ 𝟙 d')).inv ≫ ((λ_ fl).hom ≫ (ρ_ fl).inv) ▷ (n' ≫ 𝟙 d'))) ≫
      ((α_ fl (𝟙 c') (n' ≫ 𝟙 d')).hom ≫
        (fl ◁ (α_ (𝟙 c') n' (𝟙 d')).inv ≫ fl ◁ ((λ_ n').hom ▷ 𝟙 d')))
    ((λ_ (m' ≫ gl)).inv ≫ ((top ≫ (𝟙 a' ◁ (β' ▷ 𝟙 d'))) ≫ bot)) ≫
      (fl ◁ (ρ_ n').hom) = β' := by
  intro top bot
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
            (vcomp (G.bendTop m) β (Category.comp_id (𝟙 a)) (Category.comp_id g))
            (F.bendBot n) (Category.id_comp f) (Category.comp_id g))
          G.counit) =
      vcomp
        (vcomp
          (hcomp (cellId (looseId a)) (hcomp (G.bendTop m) G.counit))
          (hcomp (cellId (looseId a)) (hcomp β (cellId (looseId d))))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp F.unit (hcomp (F.bendBot n) (cellId (looseId d))))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  -- Interchange the two bends to isolate the globular cell between them.
  conv_lhs =>
    arg 2
    rw [← vcomp_hcomp_hcomp_cellId_right, ← vcomp_hcomp_hcomp_cellId_right]
  rw [← vcomp_hcomp_cellId_left, hcomp_cellId_vcomp]

private theorem companionSlide_right_inv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    companionSlideFun F G m n (companionSlideInv F G m n β) = β := by
  unfold companionSlideFun companionSlideInv
  rw [companionSlide_right_inv_mid, companionSlide_right_inv_top, companionSlide_right_inv_bot]
  have hbicat := companionSlide_right_inv_bicat ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F.loose G.loose m n β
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
        (vcomp (G.bendTop m) β (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (F.bendBot n) (Category.id_comp f) (Category.comp_id g) := (rfl)

/-- Naturality of `(Companion.slideEquiv F G m n).symm` under precomposition with a globular
cell. -/
theorem slideEquiv_symm_vcomp_globular_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m m' : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideEquiv F G m' n).symm (Globular.comp (Globular.whiskerRight φ G.loose) β) =
      vcomp φ ((slideEquiv F G m n).symm β) (Category.id_comp f) (Category.id_comp g) := by
  -- Move the source cell past the top bend by `bendTop_vcomp_whiskerRight`.
  simp only [slideEquiv_symm_apply, Globular.comp_def, Globular.whiskerRight_def]
  rw [← vcomp_globular_vcomp, bendTop_vcomp_whiskerRight, vcomp_globular_vcomp,
    globular_vcomp_vcomp, ← vcomp_globular_vcomp]

/-- Naturality of `(Companion.slideEquiv F G m n).symm` under postcomposition with a globular
cell. -/
theorem slideEquiv_symm_vcomp_globular_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) (ψ : Globular n n') :
    (slideEquiv F G m n').symm (Globular.comp β (Globular.whiskerLeft F.loose ψ)) =
      vcomp ((slideEquiv F G m n).symm β) ψ (Category.comp_id f) (Category.comp_id g) := by
  -- Move the target cell past the bottom bend by `whiskerLeft_vcomp_bendBot`.
  simp only [slideEquiv_symm_apply, Globular.comp_def, Globular.whiskerLeft_def]
  rw [← vcomp_vcomp_globular, vcomp_globular_vcomp, whiskerLeft_vcomp_bendBot,
    ← vcomp_vcomp_globular]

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
  rw [← vcomp_vcomp_globular, bendTop_vcomp_uniqueUpToIso_hom, ← vcomp_vcomp_globular,
    vcomp_globular_vcomp, uniqueUpToIso_hom_vcomp_bendBot]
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
    rw [slideEquiv_symm_apply, id_bendTop, id_bendBot]
    let m' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := m
    let n' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := n
    let α' : m' ⟶ n' := α
    have hb :
        ((CategoryTheory.Bicategory.rightUnitor m').inv ≫
          ((CategoryTheory.Bicategory.rightUnitor m').hom ≫ α' ≫
            (CategoryTheory.Bicategory.leftUnitor n').inv)) ≫
          (CategoryTheory.Bicategory.leftUnitor n').hom = α' := by bicategory
    dsimp only [m', n', α'] at hb
    simpa only [Companion.id_loose, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
      LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
      Globular.comp_def, PseudoDoubleCategory.vcomp_assoc_globular_left,
      PseudoDoubleCategory.vcomp_assoc_globular_right] using hb
  have he := congrArg ((Companion.id a).slideEquiv (Companion.id b) m n) h.symm
  rw [Equiv.apply_symm_apply] at he
  exact he

/-- Sliding an identity cell across identity companions gives the composite of unitors. -/
theorem slideEquiv_cellId {a b : D} (m : Loose a b) :
    slideEquiv (Companion.id a) (Companion.id b) m m (cellId m) =
      Globular.comp (rightUnitor m) (leftUnitorInv m) := by
  rw [slideEquiv_globular, ← Globular.id_def m, Globular.id_comp]

/-- Under `Companion.slideEquiv F F`, `unitCell f` corresponds to the composite unitor
`looseId a ⊙ F.loose ⟶ F.loose ⊙ looseId c`. -/
@[simp]
theorem slideEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    slideEquiv F F (looseId a) (looseId c) (unitCell f) =
      Globular.comp (leftUnitor F.loose) (rightUnitorInv F.loose) := by
  -- Evaluate both bends at `looseId`, cancel the unitors, then cancel the unit–counit pair.
  rw [← Equiv.eq_symm_apply]
  simp only [slideEquiv_symm_apply, Globular.comp_def]
  rw [bendTop_looseId, bendBot_looseId, vcomp_vcomp_globular]
  conv_rhs =>
    arg 1; arg 2
    rw [← vcomp_vcomp_globular, PseudoDoubleCategory.leftUnitorInv_vcomp]
  rw [PseudoDoubleCategory.id_vcomp, vcomp_globular_vcomp]
  conv_rhs =>
    arg 2
    rw [← globular_vcomp_vcomp, PseudoDoubleCategory.rightUnitorInv_vcomp,
      PseudoDoubleCategory.id_vcomp]
  rw [F.unit_vcomp_counit]

end Companion

end CompanionSlide

end TauCeti
