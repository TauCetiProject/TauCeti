/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Comp
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Framed mates via conjoint sliding

This module constructs the framed mate correspondence obtained by sliding a cell along
conjoint frames (`Conjoint.slideEquiv`) and passing to mates in the loose bicategory
`LooseBicat D` (`CategoryTheory.Bicategory.mateEquiv`), proves its compatibility with tight
and loose composition (`vcomp` and `hcomp`), and relates its identity-frame specialization
to `CategoryTheory.Bicategory.conjugateEquiv`.

## Main declarations

* `TauCeti.Conjoint.framedMateEquiv`: equivalence
  `Cell m n f g ≃ Globular (n' ⊙ F.loose) (G.loose ⊙ m')` for conjoints `F : Conjoint f`,
  `G : Conjoint g` and loose adjunctions `m ⊣ m'`, `n ⊣ n'` in `LooseBicat D`.
* `TauCeti.Conjoint.framedMateEquiv_comp_vcomp`: compatibility with `vcomp`.
* `TauCeti.Conjoint.framedMateEquiv_hcomp`: compatibility with `hcomp`.
* `TauCeti.Conjoint.conjugateEquiv_eq_framedMateEquiv_id` and
  `TauCeti.Conjoint.framedMateEquiv_id`: relation to `CategoryTheory.Bicategory.conjugateEquiv`
  when `F = Conjoint.id a` and `G = Conjoint.id b`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

@[expose] public section

namespace Conjoint

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The framed mate equivalence between `Cell m n f g` and `Globular (n' ⊙ F.loose) (G.loose ⊙ m')`
obtained by sliding along the conjoints `F` and `G` and applying `Bicategory.mateEquiv` for
loose adjunctions `m ⊣ m'` and `n ⊣ n'` in `LooseBicat D`. -/
def framedMateEquiv {a b c d : D} {m : Loose a b} {n : Loose c d}
    {m' : Loose b a} {n' : Loose d c} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n') :
    Cell m n f g ≃ Globular (n' ⊙ F.loose) (G.loose ⊙ m') :=
  (F.slideEquiv G).trans
    (Bicategory.mateEquiv adj_n adj_m
      (g := (F.loose : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩))
      (h := (G.loose : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩)))

@[simp]
theorem framedMateEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {m' : Loose b a} {n' : Loose d c} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    F.framedMateEquiv G adj_m adj_n α =
      Bicategory.mateEquiv adj_n adj_m
        (g := (F.loose : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩))
        (h := (G.loose : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩))
        (F.slideEquiv G α) :=
  (rfl)

@[simp]
theorem framedMateEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {m' : Loose b a} {n' : Loose d c} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (β : Globular (n' ⊙ F.loose) (G.loose ⊙ m')) :
    (F.framedMateEquiv G adj_m adj_n).symm β =
      (F.slideEquiv G).symm
        ((Bicategory.mateEquiv adj_n adj_m
          (g := (F.loose : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩))
          (h := (G.loose : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩))).symm β) :=
  (rfl)

/-- Compatibility of `Conjoint.framedMateEquiv` with tight composition (`vcomp`). -/
theorem framedMateEquiv_comp_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {m' : Loose b a} {n' : Loose d c} {p' : Loose e' e}
    {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Conjoint g) (G' : Conjoint g')
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (adj_p : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨e⟩) (b := ⟨e'⟩) p p')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').framedMateEquiv (G.comp G') adj_m adj_p (vcomp α β rfl rfl) =
      vcomp (associatorInv p' F'.loose F.loose)
        (vcomp (hcomp (F'.framedMateEquiv G' adj_n adj_p β) (cellId F.loose))
          (vcomp (associator G'.loose n' F.loose)
            (vcomp (hcomp (cellId G'.loose) (F.framedMateEquiv G adj_m adj_n α))
              (associatorInv G'.loose G.loose m')
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [framedMateEquiv_apply, slideEquiv_comp_vcomp]
  have hmate := Bicategory.mateEquiv_vcomp adj_p adj_n adj_m
    (g₁ := (F'.loose : (⟨e⟩ : LooseBicat D) ⟶ ⟨c⟩))
    (g₂ := (F.loose : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩))
    (h₁ := (G'.loose : (⟨e'⟩ : LooseBicat D) ⟶ ⟨d⟩))
    (h₂ := (G.loose : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩))
    (F'.slideEquiv G' β) (F.slideEquiv G α)
  simp only [Bicategory.leftAdjointSquare.vcomp, Bicategory.rightAdjointSquare.vcomp,
    LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hmate
  exact hmate

/-- Compatibility of `Conjoint.framedMateEquiv` with loose composition (`hcomp`). -/
theorem framedMateEquiv_hcomp {a b c a' b' c' : D}
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    {m₁' : Loose b a} {m₂' : Loose c b} {n₁' : Loose b' a'} {n₂' : Loose c' b'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    (adj_m₁ : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m₁ m₁')
    (adj_m₂ : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨c⟩) m₂ m₂')
    (adj_n₁ : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a'⟩) (b := ⟨b'⟩) n₁ n₁')
    (adj_n₂ : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨b'⟩) (b := ⟨c'⟩) n₂ n₂')
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h) :
    F.framedMateEquiv H (adj_m₁.comp adj_m₂) (adj_n₁.comp adj_n₂) (hcomp α β) =
      vcomp (associator n₂' n₁' F.loose)
        (vcomp (hcomp (cellId n₂') (F.framedMateEquiv G adj_m₁ adj_n₁ α))
          (vcomp (associatorInv n₂' G.loose m₁')
            (vcomp (hcomp (G.framedMateEquiv H adj_m₂ adj_n₂ β) (cellId m₁'))
              (associator H.loose m₂' m₁')
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [framedMateEquiv_apply, slideEquiv_hcomp (G := G)]
  have hmate := Bicategory.mateEquiv_hcomp adj_n₁ adj_m₁ adj_n₂ adj_m₂
    (g := (F.loose : (⟨a'⟩ : LooseBicat D) ⟶ ⟨a⟩))
    (h := (G.loose : (⟨b'⟩ : LooseBicat D) ⟶ ⟨b⟩))
    (k := (H.loose : (⟨c'⟩ : LooseBicat D) ⟶ ⟨c⟩))
    (F.slideEquiv G α) (G.slideEquiv H β)
  simp only [Bicategory.leftAdjointSquare.hcomp, Bicategory.rightAdjointSquare.hcomp,
    LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hmate
  exact hmate

/-- Under identity conjoint frames `Conjoint.id a` and `Conjoint.id b`,
`Bicategory.conjugateEquiv adj_n adj_m α` agrees with `framedMateEquiv` up to unitors. -/
theorem conjugateEquiv_eq_framedMateEquiv_id {a b : D} {m n : Loose a b}
    {m' n' : Loose b a}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) n n')
    (α : Globular m n) :
    Bicategory.conjugateEquiv adj_n adj_m α =
      vcomp (rightUnitorInv n')
        (vcomp ((Conjoint.id a).framedMateEquiv (Conjoint.id b) adj_m adj_n α)
          (leftUnitor m') (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hslide : (Conjoint.id a).slideEquiv (Conjoint.id b) α =
      vcomp (leftUnitor m) (vcomp α (rightUnitorInv n) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [slideEquiv_id_apply, Globular.vcomp_assoc]
  have hconj := Bicategory.conjugateEquiv_apply adj_n adj_m α
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv] at hconj
  rw [hconj, framedMateEquiv_apply]
  change vcomp (rightUnitorInv n')
      (vcomp (Bicategory.mateEquiv adj_n adj_m
          (g := (looseId a : (⟨a⟩ : LooseBicat D) ⟶ ⟨a⟩))
          (h := (looseId b : (⟨b⟩ : LooseBicat D) ⟶ ⟨b⟩))
          (vcomp (leftUnitor m)
            (vcomp α (rightUnitorInv n) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _)))
        (leftUnitor m') (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) =
    vcomp (rightUnitorInv n')
      (vcomp (Bicategory.mateEquiv adj_n adj_m
          (g := (looseId a : (⟨a⟩ : LooseBicat D) ⟶ ⟨a⟩))
          (h := (looseId b : (⟨b⟩ : LooseBicat D) ⟶ ⟨b⟩))
          ((Conjoint.id a).slideEquiv (Conjoint.id b) α))
        (leftUnitor m') (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _)
  rw [hslide]

/-- Identity-frame specialization of `Conjoint.framedMateEquiv` in terms of
`Bicategory.conjugateEquiv`. -/
theorem framedMateEquiv_id {a b : D} {m n : Loose a b} {m' n' : Loose b a}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) n n')
    (α : Globular m n) :
    (Conjoint.id a).framedMateEquiv (Conjoint.id b) adj_m adj_n α =
      vcomp (rightUnitor n')
        (vcomp (Bicategory.conjugateEquiv adj_n adj_m α)
          (leftUnitorInv m') (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  let x : Globular (n' ⊙ looseId a) (looseId b ⊙ m') :=
    (Conjoint.id a).framedMateEquiv (Conjoint.id b) adj_m adj_n α
  change x = _
  rw [conjugateEquiv_eq_framedMateEquiv_id]
  change x = vcomp (rightUnitor n') (vcomp (vcomp (rightUnitorInv n')
    (vcomp x (leftUnitor m') (Category.comp_id _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)) (leftUnitorInv m')
    (Category.comp_id _) (Category.comp_id _)) (Category.id_comp _) (Category.id_comp _)
  rw [Globular.vcomp_assoc (rightUnitorInv n'), Globular.vcomp_assoc x,
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.vcomp_id,
    ← Globular.vcomp_assoc, PseudoDoubleCategory.rightUnitor_vcomp_inv,
    PseudoDoubleCategory.id_vcomp]

end Conjoint

end

end TauCeti
