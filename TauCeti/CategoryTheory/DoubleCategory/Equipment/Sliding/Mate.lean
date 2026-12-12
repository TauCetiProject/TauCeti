/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Adjunction
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunction Interrelations and the Framed Mate Correspondence

This module relates the four sliding bijections constructed in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic` via the companion–conjoint
adjunctions `Companion.adjunction` in `LooseBicat D`, verifies the `unitCell` adjunction unit and
counit checks, and develops the framed mate correspondence `TauCeti.framedMateEquiv`:

```
Cell m n f g  ≃  Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')
```

Here `F' : Conjoint f` and `G' : Conjoint g` are chosen conjoints of the tight sides, and
`m'` and `n'` are chosen right adjoints with adjunctions `adjM : m ⊣ m'` and `adjN : n ⊣ n'`
in `LooseBicat D`. The bijection is obtained by composing `slideConjointEquiv F' G'` with
`Bicategory.mateEquiv adjN adjM`. We also
establish its specialization to `Bicategory.conjugateEquiv` on identity tight boundaries with the
canonical `Conjoint.id` choices, frame
congruence, `cast` invariance, and comparison with `slideCompanionEquiv`.

The companion and conjoint pasting laws in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Pasting` supply the sliding step in
pasting formulas for this framed mate correspondence.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped CategoryTheory.Bicategory

universe v u

section

variable {D : Type u} [Category.{v, u} D] [PseudoDoubleCategory D]

/-! ### Interrelations among the four sliding bijections -/

section Interrelations

/-- Sliding with companion on the left and conjoint on the right is `homEquiv₂` of sliding with
two companions under `G.adjunction G'`. -/
theorem slideRestrictionEquiv_eq_homEquiv₂ {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g) (G' : Conjoint g)
    (α : Cell m n f g) :
    slideRestrictionEquiv F G' α =
      (G.adjunction G').homEquiv₂ (slideCompanionEquiv F G α) := by
  refine (slideRestrictionEquiv_eq_iff F G' α _).mpr ?_
  rw [Restriction.ofCompanionConjoint_cell]
  refine (PseudoDoubleCategory.vcomp_assoc ((G.adjunction G').homEquiv₂ (slideCompanionEquiv F G α))
      (Restriction.ofConjointRight (F.loose ⊙ n) G').cell
      (Restriction.ofCompanionLeft F n).cell (f₁₂ := 𝟙 a) (g₁₂ := g)
      (f₂₃ := f) (g₂₃ := g)).symm.trans ?_
  rw [Restriction.homEquiv₂_vcomp_ofConjointRight_cell]
  exact (slideCompanionEquiv_symm_apply F G _).symm.trans
    ((slideCompanionEquiv F G).symm_apply_apply α)

/-- Sliding with conjoint on the left and companion on the right is `homEquiv₁` of sliding with
two companions under `F.adjunction F'`, precomposed with the associator. -/
theorem slideExtensionEquiv_eq_associator_comp_homEquiv₁ {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (F' : Conjoint f) (G : Companion g)
    (α : Cell m n f g) :
    slideExtensionEquiv F' G α =
      Globular.comp (associator F'.loose m G.loose)
        ((F.adjunction F').homEquiv₁ (slideCompanionEquiv F G α)) := by
  refine (slideExtensionEquiv_eq_iff F' G α _).mpr ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointCompanion F' m G).cell
      (associator F'.loose m G.loose)
      ((F.adjunction F').homEquiv₁ (slideCompanionEquiv F G α))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)).symm.trans ?_
  rw [Extension.ofConjointCompanion_cell_vcomp_associator]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight m G).cell
      (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
      ((F.adjunction F').homEquiv₁ (slideCompanionEquiv F G α))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d)).trans ?_
  refine (congrArg (vcomp (Extension.ofCompanionRight m G).cell ·
      (Category.id_comp f) (Category.comp_id g))
    (Extension.ofConjointLeft_cell_vcomp_homEquiv₁ F F' _)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight m G).cell
      (slideCompanionEquiv F G α) (Restriction.ofCompanionLeft F n).cell
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d)).symm.trans ?_
  exact (slideCompanionEquiv_symm_apply F G _).symm.trans
    ((slideCompanionEquiv F G).symm_apply_apply α)

/-- Sliding with two conjoints is `homEquiv₁` of `slideRestrictionEquiv` composed with the
associator. -/
theorem slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv_comp_associator {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F : Companion f) (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      (F.adjunction F').homEquiv₁
        (Globular.comp (slideRestrictionEquiv F G' α) (associator F.loose n G'.loose)) := by
  refine ((slideConjointEquiv F' G').eq_symm_apply).mp (Eq.symm ?_)
  rw [slideConjointEquiv_symm_apply]
  refine (congrArg (vcomp · (Restriction.ofConjointRight n G').cell
      (Category.comp_id f) (Category.id_comp g))
    (Extension.ofConjointLeft_cell_vcomp_homEquiv₁ F F' _)).trans ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc _ (Restriction.ofCompanionLeft F (n ⊙ G'.loose)).cell
      (Restriction.ofConjointRight n G').cell (f₁₂ := f) (g₁₂ := 𝟙 b)
      (f₂₃ := f) (g₂₃ := g)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left (slideRestrictionEquiv F G' α)
      (associator F.loose n G'.loose) _ _ _ _ _).trans ?_
  refine (congrArg (vcomp (slideRestrictionEquiv F G' α) ·
      (Category.id_comp f) (Category.id_comp g))
    (Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell
      F n G')).trans ?_
  rw [← Restriction.ofCompanionConjoint_cell, slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell]

/-- Sliding with two conjoints is the mate of sliding with two companions under the
companion–conjoint adjunctions in `LooseBicat D`. -/
theorem slideConjointEquiv_eq_mateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d}
    (F : Companion f) (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      Bicategory.mateEquiv (F.adjunction F') (G.adjunction G') (slideCompanionEquiv F G α) := by
  rw [slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv_comp_associator F F' G' α,
    slideRestrictionEquiv_eq_homEquiv₂ F G G' α, Bicategory.mateEquiv_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, Globular.comp_def]

/-- Sliding with two conjoints is `homEquiv₂` of `slideExtensionEquiv` under `G.adjunction G'`. -/
theorem slideConjointEquiv_eq_homEquiv₂_slideExtensionEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F' : Conjoint f) (G : Companion g) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α = (G.adjunction G').homEquiv₂ (slideExtensionEquiv F' G α) := by
  refine ((slideConjointEquiv F' G').eq_symm_apply).mp (Eq.symm ?_)
  rw [slideConjointEquiv_symm_apply]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' m).cell
      ((G.adjunction G').homEquiv₂ (slideExtensionEquiv F' G α))
      (Restriction.ofConjointRight n G').cell (f₁₂ := f) (g₁₂ := 𝟙 b)
      (f₂₃ := 𝟙 c) (g₂₃ := g)).trans ?_
  refine (congrArg (vcomp (Extension.ofConjointLeft F' m).cell ·
      (Category.comp_id f) (Category.id_comp g))
    (Restriction.homEquiv₂_vcomp_ofConjointRight_cell G G' _)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' m).cell
      (Extension.ofCompanionRight (F'.loose ⊙ m) G).cell (slideExtensionEquiv F' G α)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g)).symm.trans ?_
  exact (congrArg (vcomp · (slideExtensionEquiv F' G α) (Category.comp_id f) (Category.comp_id g))
    (Extension.ofConjointLeft_cell_vcomp_ofCompanionRight_cell F' m G)).trans
    (Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv F' G α)

end Interrelations

/-! ### Unit cell adjunction checks -/

/-- Under `slideRestrictionEquiv F F'`, `unitCell f` corresponds to the unit of `F.adjunction F'`
up to right unitor whiskering. -/
@[simp]
theorem slideRestrictionEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) :
    slideRestrictionEquiv F F' (unitCell f) =
      Globular.comp (F.adjunction F').unit
        (Globular.whiskerRight (rightUnitorInv F.loose) F'.loose) := by
  rw [slideRestrictionEquiv_eq_homEquiv₂ F F F' (unitCell f), slideCompanionEquiv_unitCell,
    Companion.uniqueUpToIso_self, CellIso.refl_hom, ← Globular.id_def,
    Globular.id_comp, Bicategory.Adjunction.homEquiv₂_apply]
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : a' ⟶ c' := F.loose; let g' : c' ⟶ a' := F'.loose
  let η : (𝟙 a' : a' ⟶ a') ⟶ f' ≫ g' := (F.adjunction F').unit
  have hbicat :
      (ρ_ (𝟙 a')).inv ≫ ((𝟙 a') ◁ η ≫ (α_ (𝟙 a') f' g').inv ≫
          ((λ_ f').hom ≫ (ρ_ f').inv) ▷ g') =
        η ≫ (ρ_ f').inv ▷ g' := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def,
    a', c', f', g', η] at hbicat ⊢
  exact hbicat

/-- Under `slideExtensionEquiv F' F`, `unitCell f` corresponds to the counit of `F.adjunction F'`
up to right unitor whiskering. -/
@[simp]
theorem slideExtensionEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) :
    slideExtensionEquiv F' F (unitCell f) =
      Globular.comp (Globular.whiskerRight (rightUnitor F'.loose) F.loose)
        (F.adjunction F').counit := by
  rw [slideExtensionEquiv_eq_unop_slideRestrictionEquiv]
  have h := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_unitCell ((Companion.tightOpEquivConjoint f).symm F')
      ((Conjoint.tightOpEquivCompanion f).symm F))
  simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
    TightOp.unop_rightUnitorInv] at h
  rw [Companion.adjunction_tightOp, TightOp.mapAdjunction_co_unit] at h
  exact h

/-! ### The framed mate correspondence -/

section FramedMate

/-- The framed mate correspondence between cells `Cell m n f g` and globular cells
`Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')` obtained from conjoint sliding followed by
the mate bijection in `LooseBicat D`. Here `F'` and `G'` are chosen conjoints of `f` and `g`,
and `m'` and `n'` are chosen right adjoints of `m` and `n`, with the specified adjunctions
`adjM` and `adjN`. -/
def framedMateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n') :
    Cell m n f g ≃ Globular (n' ⊙ F'.loose) (G'.loose ⊙ m') :=
  (slideConjointEquiv F' G').trans (Bicategory.mateEquiv adjN adjM)

theorem framedMateEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F' G' adjM adjN α =
      Bicategory.mateEquiv adjN adjM (slideConjointEquiv F' G' α) := (rfl)

theorem framedMateEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (β : Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')) :
    (framedMateEquiv F' G' adjM adjN).symm β =
      (slideConjointEquiv F' G').symm ((Bicategory.mateEquiv adjN adjM).symm β) := (rfl)

/-- On identity tight boundaries with the canonical `Conjoint.id` choices, the framed mate
correspondence specializes to `Bicategory.conjugateEquiv` up to unitors. For other conjoint
choices, use `framedMateEquiv_congr`. -/
theorem framedMateEquiv_id_globular {a b : D}
    {m : Loose a b} {m' : Loose b a} {n : Loose a b} {n' : Loose b a}
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) n n')
    (α : Globular m n) :
    framedMateEquiv (Conjoint.id a) (Conjoint.id b) adjM adjN α =
      Globular.comp (rightUnitor n')
        (Globular.comp (Bicategory.conjugateEquiv adjN adjM α) (leftUnitorInv m')) := by
  rw [framedMateEquiv_apply, slideConjointEquiv_id_globular, Bicategory.conjugateEquiv_apply]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let m₁ : a' ⟶ b' := m; let m₁' : b' ⟶ a' := m'
  let n₁ : a' ⟶ b' := n; let n₁' : b' ⟶ a' := n'
  let adjM' : m₁ ⊣ m₁' := adjM; let adjN' : n₁ ⊣ n₁' := adjN
  let α' : m₁ ⟶ n₁ := α
  -- After expanding conjugateEquiv, its outer unitors cancel. State that cancellation
  -- in LooseBicat, then translate both sides with the explicit bridge lemmas below.
  have hm : Bicategory.mateEquiv adjN' adjM' ((λ_ m₁).hom ≫ α' ≫ (ρ_ n₁).inv) =
      (ρ_ n₁').hom ≫ ((ρ_ n₁').inv ≫
        Bicategory.mateEquiv adjN' adjM' ((λ_ m₁).hom ≫ α' ≫ (ρ_ n₁).inv) ≫ (λ_ m₁').hom) ≫
      (λ_ m₁').inv := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv, Globular.comp_def]
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv, a', b', m₁, m₁', n₁, n₁',
    adjM', adjN', α'] at hm
  exact hm

/-- Changing the chosen conjoints conjugates the framed mate by their canonical
comparison isomorphisms. -/
theorem framedMateEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F₂' G₂' adjM adjN α =
      Globular.comp (Globular.whiskerLeft n' (F₁'.uniqueUpToIso F₂').inv)
        (Globular.comp (framedMateEquiv F₁' G₁' adjM adjN α)
          (Globular.whiskerRight (G₁'.uniqueUpToIso G₂').hom m')) := by
  rw [framedMateEquiv_apply, framedMateEquiv_apply, slideConjointEquiv_congr F₁' F₂' G₁' G₂' α,
    Conjoint.uniqueUpToIso_inv]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let f₁ : c' ⟶ a' := F₁'.loose; let f₂ : c' ⟶ a' := F₂'.loose
  let g₁ : d' ⟶ b' := G₁'.loose; let g₂ : d' ⟶ b' := G₂'.loose
  let m₀ : a' ⟶ b' := m; let m₀' : b' ⟶ a' := m'
  let n₀ : c' ⟶ d' := n; let n₀' : d' ⟶ c' := n'
  let adjM' : m₀ ⊣ m₀' := adjM; let adjN' : n₀ ⊣ n₀' := adjN
  let x : f₂ ⟶ f₁ := (F₂'.uniqueUpToIso F₁').hom
  let y : g₁ ⟶ g₂ := (G₁'.uniqueUpToIso G₂').hom
  let φ : f₁ ≫ m₀ ⟶ n₀ ≫ g₁ := slideConjointEquiv F₁' G₁' α
  have hm :
      Bicategory.mateEquiv adjN' adjM' (x ▷ m₀ ≫ φ ≫ n₀ ◁ y) =
        n₀' ◁ x ≫ Bicategory.mateEquiv adjN' adjM' φ ≫ y ▷ m₀' := by
    rw [← Category.assoc, Bicategory.Adjunction.mateEquiv_comp_whiskerLeft,
      Bicategory.Adjunction.mateEquiv_whiskerRight_comp, Category.assoc]
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def, a', b', c', d',
    f₁, f₂, g₁, g₂, m₀, m₀', n₀, n₀', adjM', adjN', x, y, φ] at hm ⊢
  exact hm

/-- Transporting the cell and both chosen conjoints by the same tight-boundary equalities
leaves the framed mate unchanged. -/
theorem framedMateEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    framedMateEquiv (F'.cast hf) (G'.cast hg) adjM adjN (α.cast hf hg) =
      framedMateEquiv F' G' adjM adjN α := by
  subst hf hg
  simp only [framedMateEquiv_apply, slideConjointEquiv_cast]
  -- For reflexive tight-boundary casts, Conjoint.cast leaves its loose-arrow projection
  -- definitionally unchanged, so the implicit endpoints of mateEquiv agree.
  rfl

/-- When both companions and conjoints are present, the framed mate equals the conjugate
of `slideCompanionEquiv` under the composite companion–conjoint and loose adjunctions. -/
theorem framedMateEquiv_eq_conjugateEquiv_slideCompanionEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F : Companion f) (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F' G' adjM adjN α =
      Bicategory.conjugateEquiv ((F.adjunction F').comp adjN) (adjM.comp (G.adjunction G'))
        (slideCompanionEquiv F G α) := by
  rw [framedMateEquiv_apply, slideConjointEquiv_eq_mateEquiv F F' G G' α,
    Bicategory.iterated_mateEquiv_conjugateEquiv]

end FramedMate

end

end TauCeti
