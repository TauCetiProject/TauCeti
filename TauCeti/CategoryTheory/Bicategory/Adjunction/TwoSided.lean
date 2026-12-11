/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic

/-!
# Two-sided adjunctions on hom-categories

Given adjunctions `f ⊣ g` and `h ⊣ k` in a bicategory, the functor sending `m` to
`(g ≫ m) ≫ h` is left adjoint to the functor sending `n` to `(f ≫ n) ≫ k`.
These are the two-sided extension and restriction formulas for loose arrows in an equipment.
Both composites are left associated; the associator identifies the right adjoint of the
composite of the precomposition and postcomposition adjunctions with this restriction functor.

The hom-set correspondence slides across both adjunctions. Its unit and counit are given
explicitly in terms of the original units, counits, and bicategorical coherence isomorphisms.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §5.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}
  {f : a ⟶ c} {g : c ⟶ a} {h : b ⟶ d} {k : d ⟶ b}

/-- Two adjunctions induce the adjunction `(g ≫ −) ≫ h ⊣ (f ≫ −) ≫ k` on hom-categories. -/
def twoSided (adj₁ : f ⊣ g) (adj₂ : h ⊣ k) :
    CategoryTheory.Adjunction
      (Bicategory.precomp b g ⋙ Bicategory.postcomp c h)
      (Bicategory.precomp d f ⋙ Bicategory.postcomp a k) :=
  ((adj₁.precomp b).comp (adj₂.postcomp c)).ofNatIsoRight
    (associatorNatIsoMiddle f k).symm

/-- The two-sided hom-equivalence slides across the right-hand adjunction, then the left,
and reassociates the resulting restriction. -/
@[simp]
theorem twoSided_homEquiv (adj₁ : f ⊣ g) (adj₂ : h ⊣ k) (m : a ⟶ b) (n : c ⟶ d) :
    (adj₁.twoSided adj₂).homEquiv m n =
      (adj₂.homEquiv₂.trans adj₁.homEquiv₁.symm).trans
        (Iso.homCongr (Iso.refl m) (α_ f n k).symm) := by
  ext θ
  unfold twoSided
  -- Transport identifies precomposing/postcomposing object maps with precomp/postcomp;
  -- rw cannot match these semireducible functor indices at implicit transparency.
  erw [CategoryTheory.Adjunction.homEquiv_ofNatIsoRight_apply,
    CategoryTheory.Adjunction.comp_homEquiv]
  simp only [precomp_homEquiv, postcomp_homEquiv, Iso.symm_hom]
  -- Normalize object maps also in the equivalence coercion's typeclass arguments.
  dsimp +instances only [Functor.comp_obj, Bicategory.precomp, Bicategory.postcomp,
    Bicategory.precomposing, Bicategory.postcomposing] at θ ⊢
  simp +instances only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Iso.symm_hom, associatorNatIsoMiddle_inv_app]

/-- The two-sided unit inserts the left unit and then the right unit. -/
@[simp]
theorem twoSided_unit_app (adj₁ : f ⊣ g) (adj₂ : h ⊣ k) (m : a ⟶ b) :
    (adj₁.twoSided adj₂).unit.app m =
      (λ_ m).inv ≫ adj₁.unit ▷ m ≫ (α_ f g m).hom ≫
        f ◁ ((ρ_ (g ≫ m)).inv ≫ (g ≫ m) ◁ adj₂.unit ≫ (α_ (g ≫ m) h k).inv) ≫
          (α_ f ((g ≫ m) ≫ h) k).inv := by
  rw [← CategoryTheory.Adjunction.homEquiv_id, twoSided_homEquiv]
  dsimp +instances only [Functor.comp_obj, Bicategory.precomp, Bicategory.postcomp]
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
    homEquiv₁_symm_apply, homEquiv₂_apply, id_whiskerRight, Category.comp_id,
    Category.id_comp, Category.assoc]

/-- The two-sided counit removes the left counit and then the right counit. -/
@[simp]
theorem twoSided_counit_app (adj₁ : f ⊣ g) (adj₂ : h ⊣ k) (n : c ⟶ d) :
    (adj₁.twoSided adj₂).counit.app n =
      (g ◁ (α_ f n k).hom ≫ (α_ g f (n ≫ k)).inv ≫
        adj₁.counit ▷ (n ≫ k) ≫ (λ_ (n ≫ k)).hom) ▷ h ≫
          (α_ n k h).hom ≫ n ◁ adj₂.counit ≫ (ρ_ n).hom := by
  rw [← CategoryTheory.Adjunction.homEquiv_symm_id, twoSided_homEquiv]
  dsimp +instances only [Functor.comp_obj, Bicategory.precomp, Bicategory.postcomp]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Iso.homCongr_symm, Iso.homCongr_apply,
    Iso.symm_symm_eq, Iso.symm_inv, Iso.refl_hom, homEquiv₁_apply, homEquiv₂_symm_apply,
    Category.id_comp]

end CategoryTheory.Bicategory.Adjunction
