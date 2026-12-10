/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunction Interrelations and the Framed Mate Correspondence

This module relates the four sliding bijections constructed in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic` via the companion–conjoint
adjunctions `Companion.adjunction` in `LooseBicat D`, verifies the `unitCell` adjunction unit and
counit checks, and develops the framed mate correspondence `TauCeti.framedMateEquiv`:

```
Cell m n f g  ≃  Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')
```

obtained by composing `slideConjointEquiv F' G'` with `Bicategory.mateEquiv adjN adjM`. We also
establish its specialization to `Bicategory.conjugateEquiv` on identity tight boundaries, frame
congruence, `cast` invariance, and comparison with `slideCompanionEquiv`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped CategoryTheory.Bicategory

universe v u

section

variable {D : Type u} [Category.{v, u} D] [PseudoDoubleCategory D]

/-! ### Interrelations among the four sliding bijections -/

section Interrelations

private theorem adjunction_unit_vcomp_hcomp_counit {b d : D} {g : b ⟶ d}
    (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv (looseId b)) (hcomp G.unit G'.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)))
        (hcomp (cellId G.loose) G'.counit) (Category.id_comp (𝟙 b)) (Category.id_comp g) =
      vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id g) := by
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId b)) (hcomp G.unit G'.unit)
      (hcomp (cellId G.loose) G'.counit) (f₂₃ := 𝟙 b) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 b)) (hg := Category.comp_id g)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id G.unit, G'.unit_vcomp_counit,
    ← PseudoDoubleCategory.rightUnitorInv_naturality G.unit]

private theorem whiskerLeft_rightUnitorInv_vcomp_associatorInv_rightUnitor {a b d : D}
    (m : Loose a b) (g : Loose b d) :
    vcomp (hcomp (cellId m) (rightUnitorInv g))
        (vcomp (associatorInv m g (looseId d)) (rightUnitor (m ⊙ g))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (m ⊙ g) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let d' : LooseBicat D := ⟨d⟩
  let m' : a' ⟶ b' := m; let g' : b' ⟶ d' := g
  have h : m' ◁ (ρ_ g').inv ≫ (α_ m' g' (𝟙 d')).inv ≫ (ρ_ (m' ≫ g')).hom = 𝟙 (m' ≫ g') := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def, LooseBicat.rightUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    Globular.whiskerLeft_def, a', b', d', m', g'] at h
  exact h

private theorem adjunction_unit_vcomp_ofConjointRight_cell {a b d : D} {g : b ⟶ d}
    (m : Loose a b) (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv m)
          (vcomp (hcomp (cellId m) (G.adjunction G').unit) (associatorInv m G.loose G'.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofConjointRight (m ⊙ G.loose) G').cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      (Extension.ofCompanionRight m G).cell := by
  change vcomp
      (vcomp (rightUnitorInv m)
        (vcomp (hcomp (cellId m) (G.adjunction G').unit) (associatorInv m G.loose G'.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (hcomp (cellId (m ⊙ G.loose)) G'.counit) (rightUnitor (m ⊙ G.loose))
        (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (Category.id_comp (𝟙 a)) (Category.id_comp g) =
    vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) (Category.id_comp (𝟙 a)) (Category.id_comp g)
  rw [Companion.adjunction_unit,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (m ⊙ G.loose)) G'.counit)
      (rightUnitor (m ⊙ G.loose)) (f₁₂ := 𝟙 a) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) _ (hcomp (cellId (m ⊙ G.loose)) G'.counit)
      (f₂₃ := 𝟙 a) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) _) (associatorInv m G.loose G'.loose)
      (hcomp (cellId (m ⊙ G.loose)) G'.counit) (f₂₃ := 𝟙 a) (g₂₃ := g),
    ← PseudoDoubleCategory.hcomp_cellId m G.loose,
    ← PseudoDoubleCategory.associatorInv_naturality (cellId m) (cellId G.loose) G'.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) _)
      (hcomp (cellId m) (hcomp (cellId G.loose) G'.counit))
      (associatorInv m G.loose (looseId d)) (f₁₂ := 𝟙 a) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp, adjunction_unit_vcomp_hcomp_counit]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id (cellId m),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id g)]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) _ (rightUnitor (m ⊙ G.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G.unit)
      (hcomp (cellId m) (rightUnitorInv G.loose)) (associatorInv m G.loose (looseId d))
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G.unit) _ (rightUnitor (m ⊙ G.loose))
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) (rightUnitorInv G.loose))
      (associatorInv m G.loose (looseId d)) (rightUnitor (m ⊙ G.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    whiskerLeft_rightUnitorInv_vcomp_associatorInv_rightUnitor,
    PseudoDoubleCategory.vcomp_id]

private theorem hcomp_unit_vcomp_adjunction_counit {a c : D} {f : a ⟶ c}
    (F : Companion f) (F' : Conjoint f) :
    vcomp (hcomp F'.unit (cellId F.loose))
        (vcomp (hcomp F'.counit F.counit) (rightUnitor (looseId c))
          (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 c)))
        (Category.comp_id f) (Category.comp_id (𝟙 c)) =
      vcomp (leftUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 c)) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId F.loose))
      (hcomp F'.counit F.counit) (rightUnitor (looseId c))
      (f₁₂ := f) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp f)
      (hh := Category.id_comp (𝟙 c)),
    F'.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitor_naturality F.counit]

private theorem leftUnitorInv_associatorInv_vcomp_whiskerRight_leftUnitor {a c d : D}
    (f : Loose a c) (p : Loose c d) :
    vcomp
        (vcomp (leftUnitorInv (f ⊙ p)) (associatorInv (looseId a) f p)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp (leftUnitor f) (cellId p))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (f ⊙ p) := by
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let f' : a' ⟶ c' := f; let p' : c' ⟶ d' := p
  have h : ((λ_ (f' ≫ p')).inv ≫ (α_ (𝟙 a') f' p').inv) ≫ (λ_ f').hom ▷ p' = 𝟙 (f' ≫ p') := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.associator_inv, LooseBicat.whiskerRight_def,
    Globular.whiskerRight_def, a', c', d', f', p'] at h
  exact h

private theorem ofConjointLeft_cell_vcomp_adjunction_counit {a c d : D} {f : a ⟶ c}
    (F : Companion f) (F' : Conjoint f) (p : Loose c d) :
    vcomp (Extension.ofConjointLeft F' (F.loose ⊙ p)).cell
        (vcomp (associatorInv F'.loose F.loose p)
          (vcomp (hcomp (F.adjunction F').counit (cellId p)) (leftUnitor p)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id f) (Category.comp_id (𝟙 d)) =
      (Restriction.ofCompanionLeft F p).cell := by
  have hleft :
      vcomp (hcomp (leftUnitor F.loose) (cellId p)) (hcomp F.counit (cellId p))
          (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        hcomp (vcomp (leftUnitor F.loose) F.counit
            (Category.id_comp f) (Category.id_comp (𝟙 c))) (cellId p) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
        (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
      PseudoDoubleCategory.vcomp_id]
  rw [Extension.ofConjointLeft_cell, Restriction.ofCompanionLeft_cell, Companion.adjunction_counit]
  change vcomp (vcomp (leftUnitorInv (F.loose ⊙ p)) (hcomp F'.unit (cellId (F.loose ⊙ p)))
      (Category.id_comp f) (Category.id_comp (𝟙 d))) _
    (Category.comp_id f) (Category.comp_id (𝟙 d)) = _
  refine (PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (hcomp F'.unit (cellId (F.loose ⊙ p))) _ (f₁₂ := f) (g₁₂ := 𝟙 d)
      (f₂₃ := f) (g₂₃ := 𝟙 d)).trans ?_
  refine (congrArg (vcomp (leftUnitorInv (F.loose ⊙ p)) ·
      (Category.id_comp f) (Category.id_comp (𝟙 d)))
    (PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId (F.loose ⊙ p)))
      (associatorInv F'.loose F.loose p) _
      (f₁₂ := f) (g₁₂ := 𝟙 d) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)).symm).trans ?_
  rw [← PseudoDoubleCategory.hcomp_cellId F.loose p,
    PseudoDoubleCategory.associatorInv_naturality F'.unit (cellId F.loose) (cellId p),
    PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) F.loose p) _ _
      (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F'.unit (cellId F.loose)) (cellId p))
      (hcomp _ (cellId p)) (leftUnitor p) (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp, hcomp_unit_vcomp_adjunction_counit, ← hleft,
    PseudoDoubleCategory.vcomp_assoc (hcomp (leftUnitor F.loose) (cellId p))
      (hcomp F.counit (cellId p)) (leftUnitor p) (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) F.loose p)
      (hcomp (leftUnitor F.loose) (cellId p)) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (vcomp (associatorInv (looseId a) F.loose p) (hcomp (leftUnitor F.loose) (cellId p))
        (Category.id_comp _) (Category.id_comp _))
      _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ p))
      (associatorInv (looseId a) F.loose p) (hcomp (leftUnitor F.loose) (cellId p))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d)]
  exact (congrArg (vcomp · (vcomp (hcomp F.counit (cellId p)) (leftUnitor p)
        (Category.comp_id f) (Category.id_comp (𝟙 d)))
      (Category.id_comp f) (Category.id_comp (𝟙 d)))
    (leftUnitorInv_associatorInv_vcomp_whiskerRight_leftUnitor F.loose p)).trans
    (PseudoDoubleCategory.id_vcomp _)

private theorem leftUnitorInv_rightUnitorInv_vcomp_associator {a b : D} (m : Loose a b) :
    vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (associator (looseId a) m (looseId b))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
      vcomp (rightUnitorInv m) (leftUnitorInv (m ⊙ looseId b))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let m' : a' ⟶ b' := m
  have h :
      ((λ_ m').inv ≫ (ρ_ (𝟙 a' ≫ m')).inv) ≫ (α_ (𝟙 a') m' (𝟙 b')).hom =
        (ρ_ m').inv ≫ (λ_ (m' ≫ 𝟙 b')).inv := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, a', b', m'] at h
  exact h

private theorem ofConjointCompanion_cell_vcomp_associator {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (m : Loose a b) (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' m G).cell (associator F'.loose m G.loose)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (Extension.ofCompanionRight m G).cell
        (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
        (Category.id_comp f) (Category.comp_id g) := by
  have hsplit :
      hcomp F'.unit (hcomp (cellId m) G.unit) =
        vcomp (hcomp (unitCell (𝟙 a)) (hcomp (cellId m) G.unit))
          (hcomp F'.unit (cellId (m ⊙ G.loose)))
          (Category.id_comp f) (Category.comp_id g) := by
    have h := (PseudoDoubleCategory.interchange (unitCell (𝟙 a)) F'.unit
      (hcomp (cellId m) G.unit) (cellId (m ⊙ G.loose))
      (Category.id_comp f) (Category.id_comp (𝟙 a)) (Category.comp_id g)).symm
    rw [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.vcomp_id, ← PseudoDoubleCategory.unitCell_id a] at h
    exact h.symm
  rw [Extension.ofConjointCompanion_cell_eq, Extension.ofCompanionRight_cell,
    Extension.ofConjointLeft_cell]
  change vcomp
      (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F'.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g))
      (associator F'.loose m G.loose) (Category.comp_id f) (Category.comp_id g) =
    vcomp
      (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F'.unit (cellId (m ⊙ G.loose)))
        (Category.id_comp f) (Category.id_comp (𝟙 d)))
      (Category.id_comp f) (Category.comp_id g)
  rw [PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (hcomp (hcomp F'.unit (cellId m)) G.unit) (associator F'.loose m G.loose)
      (f₂₃ := f) (g₂₃ := g),
    PseudoDoubleCategory.associator_naturality F'.unit (cellId m) G.unit,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (associator (looseId a) m (looseId b))
      (hcomp F'.unit (hcomp (cellId m) G.unit)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    leftUnitorInv_rightUnitorInv_vcomp_associator m,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (leftUnitorInv (m ⊙ looseId b))
      (hcomp F'.unit (hcomp (cellId m) G.unit)) (f₂₃ := f) (g₂₃ := g),
    hsplit,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (m ⊙ looseId b))
      (hcomp (unitCell (𝟙 a)) (hcomp (cellId m) G.unit))
      (hcomp F'.unit (cellId (m ⊙ G.loose))) (f₁₂ := 𝟙 a) (g₁₂ := g),
    ← PseudoDoubleCategory.leftUnitorInv_naturality (hcomp (cellId m) G.unit),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G.unit)
      (leftUnitorInv (m ⊙ G.loose)) (hcomp F'.unit (cellId (m ⊙ G.loose)))
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G.unit) _
      (f₁₂ := 𝟙 a) (g₁₂ := g)]

private theorem homEquiv₂_vcomp_ofConjointRight_cell {a b d : D} {g : b ⟶ d}
    {p : Loose a b} {q : Loose a d} (G : Companion g) (G' : Conjoint g)
    (β : Globular (p ⊙ G.loose) q) :
    vcomp ((G.adjunction G').homEquiv₂ β) (Restriction.ofConjointRight q G').cell
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      vcomp (Extension.ofCompanionRight p G).cell β
        (Category.id_comp (𝟙 a)) (Category.comp_id g) := by
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  change vcomp
      (vcomp (rightUnitorInv p)
        (vcomp (hcomp (cellId p) (G.adjunction G').unit)
          (vcomp (associatorInv p G.loose G'.loose) (hcomp β (cellId G'.loose))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofConjointRight q G').cell
      (Category.id_comp (𝟙 a)) (Category.id_comp g) = _
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId p) (G.adjunction G').unit)
      (associatorInv p G.loose G'.loose) (hcomp β (cellId G'.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv p) _ (hcomp β (cellId G'.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
  refine (PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv p)
        (vcomp (hcomp (cellId p) (G.adjunction G').unit) (associatorInv p G.loose G'.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp β (cellId G'.loose)) (Restriction.ofConjointRight q G').cell
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := g)).trans ?_
  rw [Restriction.hcomp_vcomp_ofConjointRight_cell β G']
  refine (PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv p) (vcomp (hcomp (cellId p) (G.adjunction G').unit)
        (associatorInv p G.loose G'.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Restriction.ofConjointRight (p ⊙ G.loose) G').cell β
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g)).symm.trans ?_
  exact congrArg (vcomp · β (Category.id_comp (𝟙 a)) (Category.comp_id g))
    (adjunction_unit_vcomp_ofConjointRight_cell p G G')

private theorem ofConjointLeft_cell_vcomp_homEquiv₁ {a c e : D} {f : a ⟶ c}
    {p : Loose a e} {q : Loose c e} (F : Companion f) (F' : Conjoint f)
    (β : Globular p (F.loose ⊙ q)) :
    vcomp (Extension.ofConjointLeft F' p).cell ((F.adjunction F').homEquiv₁ β)
        (Category.comp_id f) (Category.id_comp (𝟙 e)) =
      vcomp β (Restriction.ofCompanionLeft F q).cell
        (Category.id_comp f) (Category.comp_id (𝟙 e)) := by
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let e' : LooseBicat D := ⟨e⟩
  let p' : a' ⟶ e' := p; let f' : a' ⟶ c' := F.loose; let q' : c' ⟶ e' := q
  have hhe := Bicategory.Adjunction.homEquiv₁_apply (F.adjunction F') (β : p' ⟶ f' ≫ q')
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] at hhe
  refine (congrArg (vcomp (Extension.ofConjointLeft F' p).cell ·
      (Category.comp_id f) (Category.id_comp (𝟙 e))) hhe).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' p).cell
      (hcomp (cellId F'.loose) β) _ (f₁₂ := f) (g₁₂ := 𝟙 e) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e)).symm.trans ?_
  rw [Extension.ofConjointLeft_cell_vcomp_hcomp]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left β
      (Extension.ofConjointLeft F' (F.loose ⊙ q)).cell _ _ _ _ _).trans ?_
  refine (congrArg (vcomp β · (Category.id_comp f) (Category.comp_id (𝟙 e)))
    (ofConjointLeft_cell_vcomp_adjunction_counit F F' q)).trans rfl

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
  rw [homEquiv₂_vcomp_ofConjointRight_cell]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight m G).cell
      (slideCompanionEquiv F G α) (Restriction.ofCompanionLeft F n).cell
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d)).trans ?_
  refine (congrArg (vcomp (Extension.ofCompanionRight m G).cell ·
      (Category.id_comp f) (Category.comp_id g))
    (slideCompanionEquiv_vcomp_ofCompanionLeft F G α)).trans ?_
  exact Extension.ofCompanionRight_cell_vcomp_hcomp_counit G α

/-- Sliding with conjoint on the left and companion on the right is `homEquiv₁` of sliding with
two companions under `F.adjunction F'`, precomposed with the associator. -/
theorem slideExtensionEquiv_eq_homEquiv₁ {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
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
  rw [ofConjointCompanion_cell_vcomp_associator]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight m G).cell
      (Extension.ofConjointLeft F' (m ⊙ G.loose)).cell
      ((F.adjunction F').homEquiv₁ (slideCompanionEquiv F G α))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d)).trans ?_
  refine (congrArg (vcomp (Extension.ofCompanionRight m G).cell ·
      (Category.id_comp f) (Category.comp_id g))
    (ofConjointLeft_cell_vcomp_homEquiv₁ F F' _)).trans ?_
  refine (congrArg (vcomp (Extension.ofCompanionRight m G).cell ·
      (Category.id_comp f) (Category.comp_id g))
    (slideCompanionEquiv_vcomp_ofCompanionLeft F G α)).trans ?_
  exact Extension.ofCompanionRight_cell_vcomp_hcomp_counit G α

/-- Sliding with two conjoints is `homEquiv₁` of `slideRestrictionEquiv` composed with the
associator. -/
theorem slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F : Companion f) (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      (F.adjunction F').homEquiv₁
        (Globular.comp (slideRestrictionEquiv F G' α) (associator F.loose n G'.loose)) := by
  refine ((slideConjointEquiv F' G').eq_symm_apply).mp (Eq.symm ?_)
  rw [slideConjointEquiv_symm_apply]
  refine (congrArg (vcomp · (Restriction.ofConjointRight n G').cell
      (Category.comp_id f) (Category.id_comp g))
    (ofConjointLeft_cell_vcomp_homEquiv₁ F F' _)).trans ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc _ (Restriction.ofCompanionLeft F (n ⊙ G'.loose)).cell
      (Restriction.ofConjointRight n G').cell (f₁₂ := f) (g₁₂ := 𝟙 b)
      (f₂₃ := f) (g₂₃ := g)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left (slideRestrictionEquiv F G' α)
      (associator F.loose n G'.loose) _ _ _ _ _).trans ?_
  refine (congrArg (vcomp (slideRestrictionEquiv F G' α) ·
      (Category.id_comp f) (Category.id_comp g))
    (Restriction.associator_vcomp_ofCompanionLeft_ofConjointRight F n G')).trans ?_
  rw [← Restriction.ofCompanionConjoint_cell, slideRestrictionEquiv_vcomp_cell]

/-- Sliding with two conjoints is the mate of sliding with two companions under the
companion–conjoint adjunctions in `LooseBicat D`. -/
theorem slideConjointEquiv_eq_mateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d}
    (F : Companion f) (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      Bicategory.mateEquiv (F.adjunction F') (G.adjunction G') (slideCompanionEquiv F G α) := by
  rw [slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv F F' G' α,
    slideRestrictionEquiv_eq_homEquiv₂ F G G' α, Bicategory.mateEquiv_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, Globular.comp_def]

private theorem ofConjointLeft_vcomp_ofCompanionRight_cell {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (m : Loose a b) (G : Companion g) :
    vcomp (Extension.ofConjointLeft F' m).cell
        (Extension.ofCompanionRight (F'.loose ⊙ m) G).cell
        (Category.comp_id f) (Category.id_comp g) =
      (Extension.ofConjointCompanion F' m G).cell := by
  refine Eq.trans ?_ (Extension.ofConjointCompanion_cell_eq F' m G).symm
  change vcomp
      (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
        (Category.id_comp f) (Category.id_comp (𝟙 b)))
      (vcomp (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
        (Category.id_comp (𝟙 c)) (Category.id_comp g))
      (Category.comp_id f) (Category.id_comp g) = _
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (hcomp F'.unit (cellId m)) _
      (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId m))
      (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
      (f₁₂ := f) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_naturality (hcomp F'.unit (cellId m)),
    PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a ⊙ m))
      (hcomp (hcomp F'.unit (cellId m)) (cellId (looseId b)))
      (hcomp (cellId (F'.loose ⊙ m)) G.unit) (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 b))
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g)]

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
    (homEquiv₂_vcomp_ofConjointRight_cell G G' _)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' m).cell
      (Extension.ofCompanionRight (F'.loose ⊙ m) G).cell (slideExtensionEquiv F' G α)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g)).symm.trans ?_
  exact (congrArg (vcomp · (slideExtensionEquiv F' G α) (Category.comp_id f) (Category.comp_id g))
    (ofConjointLeft_vcomp_ofCompanionRight_cell F' m G)).trans
    (cell_vcomp_slideExtensionEquiv F' G α)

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
    Bicategory.Adjunction.homEquiv₂_apply]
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
  rw [slideExtensionEquiv_eq_homEquiv₁ F F' F (unitCell f), slideCompanionEquiv_unitCell,
    Bicategory.Adjunction.homEquiv₁_apply]
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : a' ⟶ c' := F.loose; let g' : c' ⟶ a' := F'.loose
  let ε : g' ≫ f' ⟶ (𝟙 c' : c' ⟶ c') := (F.adjunction F').counit
  have hbicat :
      (α_ g' (𝟙 a') f').hom ≫ g' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ g' f' (𝟙 c')).inv ≫
          ε ▷ (𝟙 c') ≫ (λ_ (𝟙 c')).hom =
        (ρ_ g').hom ▷ f' ≫ ε := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerRight_def, a', c', f', g', ε] at hbicat ⊢
  exact hbicat

/-! ### The framed mate correspondence -/

section FramedMate

/-- The framed mate correspondence between cells `Cell m n f g` and globular cells
`Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')` obtained from conjoint sliding followed by
the mate bijection in `LooseBicat D`. -/
def framedMateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n') :
    Cell m n f g ≃ Globular (n' ⊙ F'.loose) (G'.loose ⊙ m') :=
  (slideConjointEquiv F' G').trans (Bicategory.mateEquiv adjN adjM)

@[simp]
theorem framedMateEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F' G' adjM adjN α =
      Bicategory.mateEquiv adjN adjM (slideConjointEquiv F' G' α) := rfl

@[simp]
theorem framedMateEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (F' : Conjoint f) (G' : Conjoint g)
    (adjM : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adjN : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (β : Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')) :
    (framedMateEquiv F' G' adjM adjN).symm β =
      (slideConjointEquiv F' G').symm ((Bicategory.mateEquiv adjN adjM).symm β) := rfl

/-- On identity tight boundaries, the framed mate correspondence specializes to conjugation
`Bicategory.conjugateEquiv` up to unitors. -/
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
    simp only [Bicategory.mateEquiv_apply']
    calc
      𝟙 _ ⊗≫ n₀' ◁ f₂ ◁ adjM'.unit ⊗≫ n₀' ◁ (x ▷ m₀ ≫ φ ≫ n₀ ◁ y) ▷ m₀' ⊗≫
          adjN'.counit ▷ g₂ ▷ m₀' ⊗≫ 𝟙 _
        = 𝟙 _ ⊗≫ n₀' ◁ (f₂ ◁ adjM'.unit ≫ x ▷ (m₀ ≫ m₀')) ⊗≫ n₀' ◁ φ ▷ m₀' ⊗≫
            ((n₀' ≫ n₀) ◁ y ≫ adjN'.counit ▷ g₂) ▷ m₀' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ n₀' ◁ (x ▷ 𝟙 a' ≫ f₁ ◁ adjM'.unit) ⊗≫ n₀' ◁ φ ▷ m₀' ⊗≫
            (adjN'.counit ▷ g₁ ≫ 𝟙 d' ◁ y) ▷ m₀' ⊗≫ 𝟙 _ := by
          rw [Bicategory.whisker_exchange x adjM'.unit, Bicategory.whisker_exchange adjN'.counit y]
      _ = n₀' ◁ x ≫ (𝟙 _ ⊗≫ n₀' ◁ f₁ ◁ adjM'.unit ⊗≫ n₀' ◁ φ ▷ m₀' ⊗≫
            adjN'.counit ▷ g₁ ▷ m₀' ⊗≫ 𝟙 _) ≫ y ▷ m₀' := by bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def, a', b', c', d',
    f₁, f₂, g₁, g₂, m₀, m₀', n₀, n₀', adjM', adjN', x, y, φ] at hm ⊢
  exact hm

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
