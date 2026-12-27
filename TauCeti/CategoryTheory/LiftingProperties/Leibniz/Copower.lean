/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.LiftingProperties.Leibniz.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Products.Copower
public import TauCeti.CategoryTheory.Types.WeakFactorizationSystem

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The copower is a Leibniz two-variable adjunction

Let `C` be a category with coproducts indexed by types in `Type v`, its hom universe. The copower
`(S, X) ↦ ∐ (fun _ : S ↦ X)`, Mathlib's `CategoryTheory.Limits.sigmaConst` read as a bifunctor
`Type v ⥤ C ⥤ C`, is the left adjoint of an adjunction of two variables with the hom functor
`coyoneda` as right adjoint (`CategoryTheory.Limits.sigmaConstAdjunction₂`), which needs only these
coproducts. If `C` also has products indexed by types in `Type v`, the copower is moreover the left
adjoint of an adjunction of two variables with the power `CategoryTheory.Limits.piConst`
(`CategoryTheory.Limits.sigmaConstFlipAdjunction₂`). For every class of morphisms `R` of `C`:

* the Leibniz cotensor of the hom functor sends a morphism with the left lifting property against
  `R` and a morphism of `R` to a surjection (`CategoryTheory.Limits.isRightLeibniz_coyoneda`): for
  `f₁ : A ⟶ B` with the left lifting property against `f₃ : X ⟶ Y`, every commutative square from
  `f₁` to `f₃` has a diagonal, which is to say that `(B ⟶ X)` maps onto the set of these squares;
* hence the Leibniz tensor of the copower sends an injection and a morphism with the left lifting
  property against `R` to a morphism with the left lifting property against `R`
  (`CategoryTheory.Limits.isLeftLeibniz_sigmaConst_flip`); in particular, for a weak factorization
  system `(L, R)` on `C`, it sends an injection and a morphism of `L` to a morphism of `L`
  (`CategoryTheory.Limits.isLeftLeibniz_sigmaConst_flip_of_wfs`);
* if `(L, R)` is a weak factorization system on `C` and `C` has products and pushouts, the Leibniz
  cotensor of the power sends an injection and a morphism of `R` to a morphism of `R`
  (`CategoryTheory.Limits.isRightLeibniz_piConst_flip`).

The first two items need only the coproducts of `C`. So, for the weak factorization system of
injections and surjections on `Type v` and any weak factorization system `(L, R)` on `C`, when `C`
also has products and pushouts, the copower is a Leibniz two-variable adjunction: the three
conditions of `CategoryTheory.ParametrizedAdjunction.isLeftLeibniz_tfae` all hold, the power's
condition being the one that needs the products and pushouts.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Lemma 3.13.
-/

public section

universe v u

namespace CategoryTheory.Limits

open MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- The Leibniz cotensor of the hom functor `coyoneda` sends a morphism with the left lifting
property against `R` and a morphism of `R` to a surjection: for `f₁ : A ⟶ B` with the left lifting
property against `f₃ : X ⟶ Y`, the map from `B ⟶ X` to the commutative squares from `f₁` to `f₃`
is surjective. -/
lemma isRightLeibniz_coyoneda (R : MorphismProperty C) :
    (coyoneda : Cᵒᵖ ⥤ C ⥤ Type v).IsRightLeibniz R.llp R (epimorphisms (Type v)) where
  mem_π A B f₁ X Y f₃ sq hf₁ hf₃ := by
    rw [epimorphisms.iff, epi_iff_surjective]
    intro z
    have := hf₁ _ hf₃
    have csq : CommSq (sq.fst z) f₁ f₃ (sq.snd z) :=
      ⟨by simpa using ConcreteCategory.congr_hom sq.isPullback.w z⟩
    refine ⟨csq.lift, Types.ext_of_isPullback sq.isPullback ?_ ?_⟩
    · rw [← ConcreteCategory.comp_apply, sq.π_fst]
      simp
    · rw [← ConcreteCategory.comp_apply, sq.π_snd]
      simp

/-- The Leibniz tensor of the copower `(S, X) ↦ ∐ (fun _ : S ↦ X)` sends an injection and a
morphism with the left lifting property against `R` to a morphism with the left lifting property
against `R`. -/
lemma isLeftLeibniz_sigmaConst_flip [HasCoproducts.{v} C] (R : MorphismProperty C) :
    (sigmaConst.flip : Type v ⥤ C ⥤ C).IsLeftLeibniz (monomorphisms (Type v)) R.llp R.llp := by
  rw [Functor.isLeftLeibniz_flip_iff]
  exact (sigmaConstAdjunction₂ (C := C)).isLeftLeibniz_llp
    ((isRightLeibniz_coyoneda R).mono le_rfl le_rfl
      (rlp_eq_of_wfs (monomorphisms (Type v)) (epimorphisms (Type v))).ge)

/-- For a weak factorization system `(L, R)` on `C`, the Leibniz tensor of the copower
`(S, X) ↦ ∐ (fun _ : S ↦ X)` sends an injection and a morphism of `L` to a morphism of `L`. -/
lemma isLeftLeibniz_sigmaConst_flip_of_wfs [HasCoproducts.{v} C] (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] :
    (sigmaConst.flip : Type v ⥤ C ⥤ C).IsLeftLeibniz (monomorphisms (Type v)) L L := by
  rw [← llp_eq_of_wfs L R]
  exact isLeftLeibniz_sigmaConst_flip R

/-- For a weak factorization system `(L, R)` on `C`, the Leibniz cotensor of the power
`(S, Y) ↦ ∏ᶜ (fun _ : S ↦ Y)` sends an injection and a morphism of `R` to a morphism of `R`. -/
lemma isRightLeibniz_piConst_flip [HasCoproducts.{v} C] [HasProducts.{v} C] [HasPushouts C]
    (L R : MorphismProperty C) [IsWeakFactorizationSystem L R] :
    (piConst.flip : (Type v)ᵒᵖ ⥤ C ⥤ C).IsRightLeibniz (monomorphisms (Type v)) R R := by
  have := (sigmaConstFlipAdjunction₂ (C := C)).isRightLeibniz_rlp (isLeftLeibniz_sigmaConst_flip R)
  rwa [llp_eq_of_wfs L R, rlp_eq_of_wfs L R] at this

end CategoryTheory.Limits
