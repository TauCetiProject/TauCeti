/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Square

/-!
# Pasting companion and conjoint slides

Companion and conjoint sliding respect tight and loose pasting of cells. Tight pasting becomes
horizontal pasting of squares in the loose bicategory; loose pasting becomes vertical pasting.
For conjoints, the composite loose arrows appear in contravariant order. The tight-pasting laws
include canonical comparisons with independently chosen companions or conjoints.
`TauCeti.slideCompanionEquiv_globular` describes sliding along arbitrary identity companions,
inserting the canonical comparisons `Companion.idIso`.

These laws supply the sliding step when deriving pasting formulas for `TauCeti.framedMateEquiv`
in `TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate`: conjoint sliding is the first
step of that correspondence, followed by Mathlib's mate bijection. The conjoint proofs use the
companion laws in the loose opposite, sharing their coherence argument.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Proposition 5.5 and Appendix C (arXiv numbering).
-/

public section

universe u v

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped CategoryTheory.Bicategory

section Composition

universe w x

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

open PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

-- In this section, the instance-unfolding `dsimp only` steps identify `LooseBicat` homs with
-- `LooseHom`, whose morphisms are `Globular` cells. The hom-category `CategoryStruct.comp`
-- projection is `Globular.comp`; the bicategory `toCategoryStruct.comp` projection is loose
-- composition `⊙`. Unfolding these projections and the local arrow abbreviations aligns the
-- dependent cell boundaries before applying the sliding lemmas and the named coherence bridges.

/-- Sliding along arbitrary identity companions inserts their canonical comparisons. -/
theorem slideCompanionEquiv_globular {a b : D} {m n : Loose a b}
    (F₀ : Companion (𝟙 a)) (G₀ : Companion (𝟙 b)) (φ : Globular m n) :
    let a' : LooseBicat D := ⟨a⟩
    let b' : LooseBicat D := ⟨b⟩
    let m' : a' ⟶ b' := m
    let n' : a' ⟶ b' := n
    let f₀ : a' ⟶ a' := F₀.loose
    let g₀ : b' ⟶ b' := G₀.loose
    (slideCompanionEquiv F₀ G₀ φ : m' ≫ g₀ ⟶ f₀ ≫ n') =
      m' ◁ (Companion.idIso G₀).hom ≫ (ρ_ m').hom ≫ φ ≫ (λ_ n').inv ≫
        (Companion.idIso F₀).inv ▷ n' := by
  intro a' b' m' n'
  have hs := slideCompanionEquiv_id_globular φ
  rw [slideCompanionEquiv_congr (Companion.id a) F₀ (Companion.id b) G₀ φ, hs,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a', b', m', n']
  simp only [Companion.id_loose, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def, Companion.idIso_hom,
    Companion.idIso_inv, Companion.uniqueUpToIso_inv]
  simp only [PseudoDoubleCategory.globular_vcomp_vcomp]

private theorem slideCompanionEquiv_restriction_slide {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    vcomp (slideCompanionEquiv F G α)
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.id_comp (𝟙 d)))
      (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (hcomp α G.counit) (rightUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  rw [← Restriction.ofCompanionLeft_cell]
  exact slideCompanionEquiv_vcomp_ofCompanionLeft_cell F G α

private theorem slideCompanionEquiv_vcomp_comp_hcomm {a c d e e' : D}
    {n : Loose c d} {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G' : Companion g') (β : Cell n p f' g') :
    vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
        (vcomp (hcomp F.counit (cellId (F'.loose ⊙ p))) (leftUnitor (F'.loose ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 e')))
        (Category.id_comp f) (Category.id_comp (𝟙 e')) =
      vcomp
        (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose))
          (Category.comp_id f) (Category.id_comp (𝟙 e')))
        (slideCompanionEquiv F' G' β) (Category.comp_id f) (Category.id_comp (𝟙 e')) := by
  rw [← Restriction.ofCompanionLeft_cell, ← Restriction.ofCompanionLeft_cell]
  exact Restriction.hcomp_vcomp_ofCompanionLeft_cell F (slideCompanionEquiv F' G' β)

private theorem slideCompanionEquiv_vcomp_comp_rhs {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    vcomp
        (vcomp (associatorInv m G.loose G'.loose)
          (vcomp (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
            (vcomp (associator F.loose n G'.loose)
              (vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
                (associatorInv F.loose F'.loose p)
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp F') p).cell
        (Category.id_comp (f ≫ f')) (Category.id_comp (𝟙 e')) =
      vcomp (hcomp (vcomp α β rfl rfl) (G.comp G').counit) (rightUnitor p)
        (Category.comp_id (f ≫ f')) (Category.comp_id (𝟙 e')) := by
  -- Test the pasted square against the composite restriction cell. Absorb the two
  -- companion counits in order, then use the triangle identity to join the right frames.
  rw [Restriction.ofCompanionLeft_cell]
  dsimp only [Companion.comp]
  iterate 4 rw [PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [Restriction.associatorInv_vcomp_ofCompanionLeft_comp F F' p,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β)) _ _
      (f₁₂ := f) (g₁₂ := 𝟙 e'),
    slideCompanionEquiv_vcomp_comp_hcomm F F' G' β,
    PseudoDoubleCategory.vcomp_assoc _ (slideCompanionEquiv F' G' β) _
      (f₂₃ := f') (g₂₃ := 𝟙 e'),
    slideCompanionEquiv_restriction_slide F' G' β,
    ← PseudoDoubleCategory.vcomp_assoc (associator F.loose n G'.loose) _ _
      (f₁₂ := f) (g₁₂ := 𝟙 e'),
    Restriction.associator_vcomp_ofCompanionLeft F n G'.loose,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
      (hcomp _ (cellId G'.loose)) _ (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 d))
      (hh := Category.id_comp (𝟙 e')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide F G α,
    hcomp_vcomp_cellId (Category.comp_id f) (hcomp α G.counit) (rightUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose G'.loose)
      (vcomp (hcomp (hcomp α G.counit) (cellId G'.loose))
        (hcomp (rightUnitor n) (cellId G'.loose)) _ _)
      _ (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose G'.loose)
      (hcomp (hcomp α G.counit) (cellId G'.loose))
      (hcomp (rightUnitor n) (cellId G'.loose)) (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId G'.loose),
    PseudoDoubleCategory.vcomp_assoc (hcomp α (hcomp G.counit (cellId G'.loose)))
      (associatorInv n (looseId d) G'.loose) (hcomp (rightUnitor n) (cellId G'.loose))
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e'),
    PseudoDoubleCategory.triangle_assoc_comp_right,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 e')),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp α _) (hcomp β G'.counit) (rightUnitor p)
      (f₁₂ := f ≫ f') (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := rfl) (hh := Category.comp_id (𝟙 e')),
    ← Companion.comp_counit G G']

/-- Sliding a tight composite along composite companions is horizontal pasting of squares. -/
theorem slideCompanionEquiv_vcomp_comp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a' ⟶ b' := m; let n₁ : c' ⟶ d' := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : a' ⟶ c' := F.loose; let fl' : c' ⟶ e₀ := F'.loose
    let gl : b' ⟶ d' := G.loose; let gl' : d' ⟶ e₀' := G'.loose
    slideCompanionEquiv (F.comp F') (G.comp G') (vcomp α β rfl rfl) =
      Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
        (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
        (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) := by
  intro a' b' c' d' e₀ e₀' m₁ n₁ p₁ fl fl' gl gl'
  have hh :
      (Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) :
        Globular (m ⊙ (G.loose ⊙ G'.loose)) ((F.loose ⊙ F'.loose) ⊙ p)) =
        vcomp (associatorInv m G.loose G'.loose)
          (vcomp (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
            (vcomp (associator F.loose n G'.loose)
              (vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
                (associatorInv F.loose F'.loose p)
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [Bicategory.leftAdjointSquare.hcomp, LooseBicat.hom_comp_def,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
      LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      m₁, n₁, p₁]
  refine (slideCompanionEquiv_eq_iff (F.comp F') (G.comp G') _ _).mpr ?_
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct, m₁, n₁, p₁, fl, fl', gl, gl']
  rw [hh]
  exact slideCompanionEquiv_vcomp_comp_rhs F F' G G' α β

/-- Sliding a tight composite along arbitrary companions inserts the companion comparisons. -/
theorem slideCompanionEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (F'' : Companion (f ≫ f'))
    (G : Companion g) (G' : Companion g') (G'' : Companion (g ≫ g'))
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a' ⟶ b' := m; let n₁ : c' ⟶ d' := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : a' ⟶ c' := F.loose; let fl' : c' ⟶ e₀ := F'.loose; let fl'' : a' ⟶ e₀ := F''.loose
    let gl : b' ⟶ d' := G.loose; let gl' : d' ⟶ e₀' := G'.loose; let gl'' : b' ⟶ e₀' := G''.loose
    (slideCompanionEquiv F'' G'' (vcomp α β rfl rfl) : m₁ ≫ gl'' ⟶ fl'' ≫ p₁) =
      m₁ ◁ ((Companion.compIso G'' G G').hom : gl'' ⟶ gl ≫ gl') ≫
        Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) ≫
        ((Companion.compIso F'' F F').inv : fl ≫ fl' ⟶ fl'') ▷ p₁ := by
  intro a' b' c' d' e₀ e₀' m₁ n₁ p₁ fl fl' fl'' gl gl' gl''
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a', b', c', d', e₀, e₀', m₁, n₁, p₁, fl, fl', fl'', gl, gl', gl'']
  have hs := slideCompanionEquiv_vcomp_comp F F' G G' α β
  rw [slideCompanionEquiv_congr (F.comp F') F'' (G.comp G') G'' (vcomp α β rfl rfl), hs,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  simp only [Companion.compIso_hom, Companion.compIso_inv, Companion.uniqueUpToIso_inv,
    Companion.comp_loose, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]

private theorem slideCompanionEquiv_hcomp_rhs {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp
        (vcomp (associator m m' H.loose)
          (vcomp (hcomp (cellId m) (slideCompanionEquiv G H β))
            (vcomp (associatorInv m G.loose n')
              (vcomp (hcomp (slideCompanionEquiv F G α) (cellId n'))
                (associator F.loose n n')
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft F (n ⊙ n')).cell
        (Category.id_comp f) (Category.id_comp (𝟙 c')) =
      vcomp (hcomp (hcomp α β) H.counit) (rightUnitor (n ⊙ n'))
        (Category.comp_id f) (Category.comp_id (𝟙 c')) := by
  -- Test against the left restriction cell and absorb the two slides from left to right.
  -- Naturality moves the associators across the counits; the triangle removes the middle unit.
  rw [Restriction.ofCompanionLeft_cell]
  iterate 4 rw [PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [Restriction.associator_vcomp_ofCompanionLeft F n n',
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b'))
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide F G α,
    hcomp_vcomp_cellId (Category.comp_id f) (hcomp α G.counit) (rightUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose n')
      (hcomp (hcomp α G.counit) (cellId n')) (hcomp (rightUnitor n) (cellId n'))
      (f₁₂ := f) (g₁₂ := 𝟙 c'),
    ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId n'),
    PseudoDoubleCategory.vcomp_assoc (hcomp α (hcomp G.counit (cellId n')))
      (associatorInv n (looseId b') n') (hcomp (rightUnitor n) (cellId n'))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.triangle_assoc_comp_right,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide G H β,
    hcomp_vcomp_right α (hcomp β H.counit) (rightUnitor n') (Category.comp_id (𝟙 c')),
    ← PseudoDoubleCategory.vcomp_assoc (associator m m' H.loose)
      (hcomp α (hcomp β H.counit)) (hcomp (cellId n) (rightUnitor n'))
      (f₁₂ := f) (g₁₂ := 𝟙 c'),
    ← PseudoDoubleCategory.associator_naturality α β H.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp α β) H.counit)
      (associator n n' (looseId c')) (hcomp (cellId n) (rightUnitor n'))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 c'),
    associator_vcomp_whiskerLeft_rightUnitor]

/-- Sliding a loose composite is vertical pasting of the corresponding squares. -/
theorem slideCompanionEquiv_hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩; let c₀ : LooseBicat D := ⟨c⟩
    let a₀' : LooseBicat D := ⟨a'⟩; let b₀' : LooseBicat D := ⟨b'⟩; let c₀' : LooseBicat D := ⟨c'⟩
    let m₁ : a₀ ⟶ b₀ := m; let m₁' : b₀ ⟶ c₀ := m'
    let n₁ : a₀' ⟶ b₀' := n; let n₁' : b₀' ⟶ c₀' := n'
    let fl : a₀ ⟶ a₀' := F.loose; let gl : b₀ ⟶ b₀' := G.loose; let hl : c₀ ⟶ c₀' := H.loose
    slideCompanionEquiv F H (hcomp α β) =
      Bicategory.leftAdjointSquare.vcomp (B := LooseBicat D)
        (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
        (slideCompanionEquiv G H β : m₁' ≫ hl ⟶ gl ≫ n₁') := by
  intro a₀ b₀ c₀ a₀' b₀' c₀' m₁ m₁' n₁ n₁' fl gl hl
  have hv :
      (Bicategory.leftAdjointSquare.vcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv G H β : m₁' ≫ hl ⟶ gl ≫ n₁') :
        Globular ((m ⊙ m') ⊙ H.loose) (F.loose ⊙ (n ⊙ n'))) =
        vcomp (associator m m' H.loose)
          (vcomp (hcomp (cellId m) (slideCompanionEquiv G H β))
            (vcomp (associatorInv m G.loose n')
              (vcomp (hcomp (slideCompanionEquiv F G α) (cellId n'))
                (associator F.loose n n')
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [Bicategory.leftAdjointSquare.vcomp, LooseBicat.hom_comp_def,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
      LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      m₁, m₁', n₁, n₁']
  refine (slideCompanionEquiv_eq_iff F H (hcomp α β) _).mpr ?_
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct, m₁, m₁', n₁, n₁', fl, gl, hl]
  rw [hv]
  exact slideCompanionEquiv_hcomp_rhs F G H α β

end Composition

section Conjoint

universe w x

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

open scoped PseudoDoubleCategoryStruct

-- Transport through chosen companion data before taking an ordinary equality: their loose
-- projections occur in the result type, so rewriting the companion records directly is dependent.
private theorem unlop_slideCompanionEquiv_of_eq {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (F₀ : Companion (LooseOp.lopHom f)) (G₀ : Companion (LooseOp.lopHom g))
    (hF : F₀ = (Companion.looseOpEquivConjoint f).symm F)
    (hG : G₀ = (Companion.looseOpEquivConjoint g).symm G) (α : Cell m n f g) :
    HEq (LooseOp.Cell.unlop (slideCompanionEquiv G₀ F₀ (LooseOp.lopCell α)))
      (slideConjointEquiv F G α) := by
  subst F₀ G₀
  rw [LooseOp.lopCell_unlop (LooseOp.Cell.lop α)]
  exact heq_of_eq (slideConjointEquiv_eq_unlop_slideCompanionEquiv F G α).symm

/-- Sliding a tight composite along composite conjoints is horizontal pasting of squares
between the contravariantly composed loose arrows. The composite conjoints are transported
along the specified output-frame equalities. -/
theorem slideConjointEquiv_vcomp_comp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩
    let c₀ : LooseBicat D := ⟨c⟩; let d₀ : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a₀ ⟶ b₀ := m; let n₁ : c₀ ⟶ d₀ := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : c₀ ⟶ a₀ := F.loose; let fl' : e₀ ⟶ c₀ := F'.loose
    let gl : d₀ ⟶ b₀ := G.loose; let gl' : e₀' ⟶ d₀ := G'.loose
    slideConjointEquiv ((F.comp F').cast hf) ((G.comp G').cast hg) (vcomp α β hf hg) =
      Bicategory.rightAdjointSquare.hcomp (B := LooseBicat D)
        (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
        (slideConjointEquiv F' G' β : fl' ≫ n₁ ⟶ p₁ ≫ gl') := by
  intro a₀ b₀ c₀ d₀ e₀ e₀' _ _ _ _ _ _ _
  rw [← PseudoDoubleCategory.cast_vcomp α β rfl rfl hf hg, slideConjointEquiv_cast]
  -- Fix the codomain before dualizing: the raw unlop projection retains opposite frame indices.
  have hs := congrArg
    (fun z ↦ (LooseOp.Cell.unlop z :
      Globular ((F.comp F').loose ⊙ m) (p ⊙ (G.comp G').loose)))
    (slideCompanionEquiv_vcomp_comp
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint g').symm G')
      ((Companion.looseOpEquivConjoint f).symm F)
      ((Companion.looseOpEquivConjoint f').symm F')
      (LooseOp.lopCell α) (LooseOp.lopCell β))
  -- The opposite tight composite is definitionally `lopHom (f ≫ f')` (and similarly for g).
  -- Its frame witnesses `congrArg lopHom rfl` reduce to `rfl`; `erw` unfolds these wrappers
  -- during matching, whereas plain `rw` does not find the pasted cell at reducible transparency.
  erw [← LooseOp.lopCell_vcomp α β rfl rfl] at hs
  simp only [LooseOp.unlop_leftAdjointSquare_hcomp] at hs
  -- `Companion.comp` and `Conjoint.comp` have dual loose arrows and unit pastings under
  -- `Companion.looseOpEquivConjoint`; the inverse equivalence applies `lop` to each field.
  -- Extensionality therefore needs only the definitionally equal loose arrows and units.
  have hdualComp {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Conjoint f) (G : Conjoint g) :
      ((Companion.looseOpEquivConjoint f).symm F).comp
          ((Companion.looseOpEquivConjoint g).symm G) =
        (Companion.looseOpEquivConjoint (f ≫ g)).symm (F.comp G) :=
    Companion.ext_of_unit rfl HEq.rfl
  refine (eq_of_heq (unlop_slideCompanionEquiv_of_eq (F.comp F') (G.comp G') _ _
    (hdualComp F F')
    (hdualComp G G') (vcomp α β rfl rfl))).symm.trans
      (hs.trans ?_)
  congr 1
  · exact eq_of_heq (unlop_slideCompanionEquiv_of_eq F G _ _ rfl rfl α)
  · exact eq_of_heq (unlop_slideCompanionEquiv_of_eq F' G' _ _ rfl rfl β)

/-- Sliding a tight composite along arbitrary conjoints inserts their canonical comparison
isomorphisms on the left and right boundaries, after transporting the composite conjoints
along the specified output-frame equalities. -/
theorem slideConjointEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (F'' : Conjoint f'')
    (G : Conjoint g) (G' : Conjoint g') (G'' : Conjoint g'')
    (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩
    let c₀ : LooseBicat D := ⟨c⟩; let d₀ : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a₀ ⟶ b₀ := m; let n₁ : c₀ ⟶ d₀ := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : c₀ ⟶ a₀ := F.loose; let fl' : e₀ ⟶ c₀ := F'.loose
    let fl'' : e₀ ⟶ a₀ := F''.loose
    let gl : d₀ ⟶ b₀ := G.loose; let gl' : e₀' ⟶ d₀ := G'.loose
    let gl'' : e₀' ⟶ b₀ := G''.loose
    (slideConjointEquiv F'' G'' (vcomp α β hf hg) : fl'' ≫ m₁ ⟶ p₁ ≫ gl'') =
      ((F''.uniqueUpToIso ((F.comp F').cast hf)).hom : fl'' ⟶ fl' ≫ fl) ▷ m₁ ≫
        Bicategory.rightAdjointSquare.hcomp (B := LooseBicat D)
          (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
          (slideConjointEquiv F' G' β : fl' ≫ n₁ ⟶ p₁ ≫ gl') ≫
        p₁ ◁ ((((G.comp G').cast hg).uniqueUpToIso G'').hom : gl' ≫ gl ⟶ gl'') := by
  intro a₀ b₀ c₀ d₀ e₀ e₀' m₁ n₁ p₁ _ _ _ _ _ _
  rw [slideConjointEquiv_congr ((F.comp F').cast hf) F'' ((G.comp G').cast hg) G''
    (vcomp α β hf hg), slideConjointEquiv_vcomp_comp]
  simp only [LooseBicat.comp₂_def, Conjoint.comp_loose, Conjoint.cast_loose,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, m₁, p₁]

/-- Sliding a loose composite along conjoints is vertical pasting of the resulting squares. -/
theorem slideConjointEquiv_hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩; let c₀ : LooseBicat D := ⟨c⟩
    let a₀' : LooseBicat D := ⟨a'⟩; let b₀' : LooseBicat D := ⟨b'⟩; let c₀' : LooseBicat D := ⟨c'⟩
    let m₁ : a₀ ⟶ b₀ := m; let m₁' : b₀ ⟶ c₀ := m'
    let n₁ : a₀' ⟶ b₀' := n; let n₁' : b₀' ⟶ c₀' := n'
    let fl : a₀' ⟶ a₀ := F.loose; let gl : b₀' ⟶ b₀ := G.loose; let hl : c₀' ⟶ c₀ := H.loose
    slideConjointEquiv F H (hcomp α β) =
      Bicategory.rightAdjointSquare.vcomp (B := LooseBicat D)
        (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
        (slideConjointEquiv G H β : gl ≫ m₁' ⟶ n₁' ≫ hl) := by
  intro a₀ b₀ c₀ a₀' b₀' c₀' _ _ _ _ _ _ _
  have hs := congrArg
    (fun z ↦ (LooseOp.Cell.unlop z : Globular (F.loose ⊙ (m ⊙ m')) ((n ⊙ n') ⊙ H.loose)))
    (slideCompanionEquiv_hcomp
      ((Companion.looseOpEquivConjoint h).symm H)
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F)
      (LooseOp.lopCell β) (LooseOp.lopCell α))
  rw [← LooseOp.lopCell_hcomp β α] at hs
  dsimp only [Companion.looseOpEquivConjoint_symm_loose, LooseOp.unlop_lopLoose] at hs
  simp only [LooseOp.unlop_leftAdjointSquare_vcomp] at hs
  refine (eq_of_heq (unlop_slideCompanionEquiv_of_eq F H _ _ rfl rfl (hcomp α β))).symm.trans
    (hs.trans ?_)
  congr 1
  · exact eq_of_heq (unlop_slideCompanionEquiv_of_eq F G _ _ rfl rfl α)
  · exact eq_of_heq (unlop_slideCompanionEquiv_of_eq G H _ _ rfl rfl β)

end Conjoint

end TauCeti
