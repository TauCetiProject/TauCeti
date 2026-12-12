/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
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

Companion sliding also respects identities and pasting: `TauCeti.slideCompanionEquiv_globular`
describes identity tight boundaries, while `TauCeti.slideCompanionEquiv_vcomp_comp` and
`TauCeti.slideCompanionEquiv_vcomp` send tight composites to `Bicategory.leftAdjointSquare.hcomp`
in `LooseBicat D`. The lemma `TauCeti.slideCompanionEquiv_hcomp` sends loose composites to
`Bicategory.leftAdjointSquare.vcomp`.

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

end TauCeti
