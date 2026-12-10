/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Naturality
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Framed mate correspondence for equipments

In a pseudo double category equipped with conjoints, sliding cells against conjoints turns general
squares into globular squares in `LooseBicat D`. Composing `TauCeti.slideConjoints` with the
bicategorical mates equivalence `CategoryTheory.Bicategory.mateEquiv` gives the framed mate
correspondence `TauCeti.framedMateEquiv`: for loose adjunctions `m ⊣ m'` and `n ⊣ n'` in
`LooseBicat D`, cells `Cell m n f g` correspond bijectively to globular cells
`n' ⊙ F'.loose ⇒ G'.loose ⊙ m'`.

## Main definitions and results

* `TauCeti.framedMateEquiv`: the framed mate equivalence between `Cell m n f g` and
  `Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')`.
* `TauCeti.framedMateEquiv_id`, `TauCeti.conjugateEquiv_eq_framedMateEquiv_id`: at identity
  conjoints, `framedMateEquiv` reduces up to unitors to `Bicategory.conjugateEquiv`.
* `TauCeti.framedMateEquiv_unitCell`: image of `unitCell f` under identity adjunctions.
* `TauCeti.framedMateEquiv_vcomp_left`, `TauCeti.framedMateEquiv_vcomp_right`: globular
  naturality in the horizontal `1`-cells via `Bicategory.conjugateEquiv`.
* `TauCeti.framedMateEquiv_cast`, `TauCeti.framedMateEquiv_uniqueUpToIso`: compatibility with
  transport along tight equalities and canonical conjoint isomorphisms.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The framed mate equivalence between cells `Cell m n f g` and globular cells
`Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')` obtained by sliding along conjoints `F'` and `G'` and
taking bicategorical mates in `LooseBicat D`. -/
@[expose] def framedMateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g)
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n') :
    Cell m n f g ≃ Globular (n' ⊙ F'.loose) (G'.loose ⊙ m') :=
  (slideConjoints F' G' m n).trans (Bicategory.mateEquiv adj_n adj_m)

/-- Applying `framedMateEquiv` is `Bicategory.mateEquiv adj_n adj_m` applied to `slideConjoints`. -/
theorem framedMateEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g)
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F' G' adj_m adj_n α =
      Bicategory.mateEquiv adj_n adj_m (slideConjoints F' G' m n α) :=
  rfl

/-- The inverse of `framedMateEquiv` composes `(Bicategory.mateEquiv adj_n adj_m).symm` with
`(slideConjoints F' G' m n).symm`. -/
@[simp]
theorem framedMateEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g)
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (γ : Globular (n' ⊙ F'.loose) (G'.loose ⊙ m')) :
    (framedMateEquiv F' G' adj_m adj_n).symm γ =
      (slideConjoints F' G' m n).symm ((Bicategory.mateEquiv adj_n adj_m).symm γ) :=
  rfl

/-- At identity conjoints, `framedMateEquiv` agrees with `Bicategory.conjugateEquiv` conjugated by
the unitors of `LooseBicat D`. -/
theorem framedMateEquiv_id {a b : D} {m n : Loose a b} {m' n' : Loose b a}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) n n')
    (α : Globular m n) :
    framedMateEquiv (Conjoint.id a) (Conjoint.id b) adj_m adj_n α =
      Globular.comp (rightUnitor n')
        (Globular.comp (Bicategory.conjugateEquiv adj_n adj_m α) (leftUnitorInv m')) := by
  have hb : ∀ {x y : LooseBicat D} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x}
      (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (σ : l₂ ⟶ l₁),
      Bicategory.mateEquiv adj₁ adj₂ ((λ_ l₂).hom ≫ σ ≫ (ρ_ l₁).inv) =
        (ρ_ r₁).hom ≫ Bicategory.conjugateEquiv adj₁ adj₂ σ ≫ (λ_ r₂).inv := by
    intro _ _ _ _ _ _ _ _ _
    rw [Bicategory.conjugateEquiv_apply]
    bicategory
  have h := hb adj_n adj_m α
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv] at h
  rw [framedMateEquiv_apply, slideConjoints_id]
  simp only [Globular.comp_def]
  convert h using 0
  exact Iff.rfl

/-- `Bicategory.conjugateEquiv` recovered from `framedMateEquiv` at identity conjoints. -/
theorem conjugateEquiv_eq_framedMateEquiv_id {a b : D} {m n : Loose a b} {m' n' : Loose b a}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) n n')
    (α : Globular m n) :
    Bicategory.conjugateEquiv adj_n adj_m α =
      Globular.comp (rightUnitorInv n')
        (Globular.comp (framedMateEquiv (Conjoint.id a) (Conjoint.id b) adj_m adj_n α)
          (leftUnitor m')) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let m₁ : a' ⟶ b' := m; let n₁ : a' ⟶ b' := n
  have h := Bicategory.conjugateEquiv_apply adj_n adj_m (α : m₁ ⟶ n₁)
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv] at h
  rw [framedMateEquiv_apply, slideConjoints_id]
  simp only [Conjoint.id_loose, Globular.comp_def]
  convert h using 0

/-- Under `framedMateEquiv` at identity adjunctions, `unitCell f` corresponds to the unitor
isomorphism `looseId c ⊙ F'.loose ≅ F'.loose ⊙ looseId a`. -/
@[simp]
theorem framedMateEquiv_unitCell {a c : D} {f : a ⟶ c} (F' : Conjoint f) :
    framedMateEquiv F' F' (Bicategory.Adjunction.id (⟨a⟩ : LooseBicat D))
        (Bicategory.Adjunction.id (⟨c⟩ : LooseBicat D)) (unitCell f) =
      Globular.comp (leftUnitor F'.loose) (rightUnitorInv F'.loose) := by
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : c' ⟶ a' := F'.loose
  have h := Bicategory.mateEquiv_adjunction_id (B := LooseBicat D) (σ := 𝟙 f')
  simp only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    PseudoDoubleCategory.id_vcomp] at h
  rw [framedMateEquiv_apply, Globular.comp_def]
  refine Eq.trans ?_ h
  congr 1
  have hs := slideConjoints_unitCell F'
  rw [Globular.comp_def] at hs
  exact (by convert hs)

/-- `framedMateEquiv` sends globular precomposition on the left to post-whiskering with the
bicategorical conjugate. -/
theorem framedMateEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g)
    {m₁ m₂ : Loose a b} {m₁' m₂' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m1 : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m₁ m₁')
    (adj_m2 : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m₂ m₂')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (φ : Globular m₁ m₂) (α : Cell m₂ n f g) :
    framedMateEquiv F' G' adj_m1 adj_n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (framedMateEquiv F' G' adj_m2 adj_n α)
        (hcomp (cellId G'.loose) (Bicategory.conjugateEquiv adj_m2 adj_m1 φ)) := by
  have hm := Bicategory.mateEquiv_conjugateEquiv_vcomp adj_n adj_m2 adj_m1
    (slideConjoints F' G' m₂ n α) φ
  simpa only [framedMateEquiv_apply, slideConjoints_vcomp_left,
    Bicategory.leftAdjointSquareConjugate.vcomp, Bicategory.rightAdjointSquareConjugate.vcomp,
    LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def,
    ← Globular.comp_def] using hm

/-- `framedMateEquiv` sends globular postcomposition on the right to pre-whiskering with the
bicategorical conjugate. -/
theorem framedMateEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g)
    {m : Loose a b} {m' : Loose b a} {n₁ n₂ : Loose c d} {n₁' n₂' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n1 : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n₁ n₁')
    (adj_n2 : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n₂ n₂')
    (α : Cell m n₁ f g) (ψ : Globular n₁ n₂) :
    framedMateEquiv F' G' adj_m adj_n2 (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (hcomp (Bicategory.conjugateEquiv adj_n2 adj_n1 ψ) (cellId F'.loose))
        (framedMateEquiv F' G' adj_m adj_n1 α) := by
  have hm := Bicategory.conjugateEquiv_mateEquiv_vcomp adj_n2 adj_n1 adj_m
    ψ (slideConjoints F' G' m n₁ α)
  simpa only [framedMateEquiv_apply, slideConjoints_vcomp_right,
    Bicategory.leftAdjointConjugateSquare.vcomp, Bicategory.rightAdjointConjugateSquare.vcomp,
    LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, Globular.whiskerRight_def,
    ← Globular.comp_def] using hm

/-- Transporting `framedMateEquiv` along tight equalities acts trivially on the resulting globular
cell. -/
theorem framedMateEquiv_cast {a b c d : D} {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (F' : Conjoint f₁) (G' : Conjoint g₁)
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f₁ g₁) :
    framedMateEquiv (F'.cast hf) (G'.cast hg) adj_m adj_n (α.cast hf hg) =
      framedMateEquiv F' G' adj_m adj_n α := by
  subst hf; subst hg
  simp only [framedMateEquiv_apply, slideConjoints_cast]
  congr 1

/-- Changing conjoints along `Conjoint.uniqueUpToIso` conjugates `framedMateEquiv` by the
corresponding canonical globular isomorphisms. -/
theorem framedMateEquiv_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    {m : Loose a b} {m' : Loose b a} {n : Loose c d} {n' : Loose d c}
    (adj_m : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) m m')
    (adj_n : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨d⟩) n n')
    (α : Cell m n f g) :
    framedMateEquiv F₂' G₂' adj_m adj_n α =
      Globular.comp (hcomp (cellId n') (F₁'.uniqueUpToIso F₂').inv)
        (Globular.comp (framedMateEquiv F₁' G₁' adj_m adj_n α)
          (hcomp (G₁'.uniqueUpToIso G₂').hom (cellId m'))) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let n'' : c' ⟶ d' := n
  let g₁' : d' ⟶ b' := G₁'.loose; let g₂' : d' ⟶ b' := G₂'.loose
  let f₁' : c' ⟶ a' := F₁'.loose; let f₂' : c' ⟶ a' := F₂'.loose
  rw [framedMateEquiv_apply, slideConjoints_uniqueUpToIso F₁' F₂' G₁' G₂' m n α]
  have hw := adj_n.mateEquiv_whiskerRight_comp adj_m
    ((F₁'.uniqueUpToIso F₂').inv : f₂' ⟶ f₁')
    ((slideConjoints F₁' G₁' m n α) ≫
      (n'' ◁ ((G₁'.uniqueUpToIso G₂').hom : g₁' ⟶ g₂')))
  have hc := adj_n.mateEquiv_comp_whiskerLeft adj_m
    (slideConjoints F₁' G₁' m n α) ((G₁'.uniqueUpToIso G₂').hom : g₁' ⟶ g₂')
  dsimp only [a', b', c', d', n'', g₁', g₂', f₁', f₂'] at hw hc
  simpa only [framedMateEquiv_apply, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    Globular.comp_def] using hw.trans (by
      simpa only [framedMateEquiv_apply, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
        Globular.comp_def] using congrArg
          (fun x => Globular.comp (hcomp (cellId n') (F₁'.uniqueUpToIso F₂').inv) x)
          (by simpa only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
            LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
            Globular.comp_def] using hc))

end

end TauCeti
