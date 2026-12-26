/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective

/-!
# Exact module categories

This file supplies the additional equivalence, explicit presentation and weak-dual API for
the canonical exact-module class in `TauCeti.CategoryTheory.Monoidal.Action.Projective`.
The class means that acting by a projective object gives a projective object. The canonical
module already owns the regular-action instance, enough-projectives and projective/injective
results; they are not redeclared here.

* `TauCeti.isExactModule_iff_preservesProjectiveObjects` and `TauCeti.isExactModule_iff`:
  the class is equivalent to preservation instances or the objectwise EGNO condition.
* `TauCeti.IsExactModule.of_forall_projective`: an action on a category where every object is
  projective is exact.
* `TauCeti.IsExactModule.of_equivalence` and `TauCeti.IsExactModule.iff_of_equivalence`:
  exactness is invariant under left-linear equivalences.
* `TauCeti.IsExactModule.projectivePresentation`: a presentation of the tensor unit yields an
  explicit projective presentation of `m` when `actionRight C m` preserves epimorphisms.
  Its object and morphism projections are simp lemmas.
* `TauCeti.IsExactModule.injective_actionObj_of_projective_rightDual`: if `P` and `Pᘁ` have
  right duals and `Pᘁ` is projective, then `P ⊙ₗ X` is injective for an abelian exact module
  category, without assuming rigidity or enough projectives for `C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.5,
  Definition 7.5.1, Exercise 7.5.2 and Example 7.5.5, and §7.6, Lemma 7.6.1,
  Lemma 7.6.3 and Corollary 7.6.4.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti

universe v₁ v₂ v₃ u₁ u₂ u₃

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]

/-- A module category is exact if and only if each functor `actionRight C m` preserves projective
objects. -/
theorem isExactModule_iff_preservesProjectiveObjects : IsExactModule C M ↔
    ∀ m : M, (actionRight C m).PreservesProjectiveObjects where
  mp h m := ⟨fun {P} hP ↦ by
    let := hP
    exact h.projective_actionObj P m⟩
  mpr h := ⟨fun P _ m ↦ (h m).projective_obj inferInstance⟩

/-- The defining condition for an exact module category, in the form of [EGNO, Definition 7.5.1]. -/
theorem isExactModule_iff : IsExactModule C M ↔
    ∀ (P : C) (m : M), Projective P → Projective (P ⊙ₗ m) where
  mp h P m hP := by
    let := hP
    exact h.projective_actionObj P m
  mpr h := ⟨fun P _ m ↦ h P m inferInstance⟩

variable {C M}

/-- A module category in which every object is projective is exact. -/
theorem IsExactModule.of_forall_projective (h : ∀ m : M, Projective m) : IsExactModule C M :=
  ⟨fun P _ m ↦ h (P ⊙ₗ m)⟩

variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Exactness of module categories is invariant under equivalences whose functor is left-linear. -/
theorem IsExactModule.of_equivalence (e : M ≌ N) [e.functor.LeftLinear C]
    (h : IsExactModule C M) : IsExactModule C N := by
  -- Compare the action on `n` with the image of the action on `e.inverse n` using
  -- left-linearity and the counit of the equivalence.
  refine (isExactModule_iff C N).2 fun P n hP ↦
    Projective.of_iso
      ((Functor.LeftLinear.μₗIso e.functor P (e.inverse.obj n)).symm ≪≫
        (actionLeft N P).mapIso (e.counitIso.app n))
      ((e.map_projective_iff _).2 ((isExactModule_iff C M).1 h P _ hP))

/-- Exactness of module categories is invariant under equivalences whose functor is
left-linear. -/
theorem IsExactModule.iff_of_equivalence (e : M ≌ N) [e.functor.LeftLinear C] :
    IsExactModule C M ↔ IsExactModule C N :=
  letI : e.symm.functor.LeftLinear C := e.inverseLeftLinear C
  ⟨of_equivalence e, of_equivalence e.symm⟩

section EnoughProjectives

variable (h : IsExactModule C M)
include h

/-- In an exact module category whose action is epimorphism-preserving in the variable of `C`, a
projective presentation `π : P₀ ⟶ 𝟙_ C` of the unit gives a projective presentation
`P₀ ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m` of every object `m`. -/
noncomputable def IsExactModule.projectivePresentation (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] : ProjectivePresentation m where
  p := π.p ⊙ₗ m
  projective := h.projective_actionObj π.p m
  f := π.f ⊵ₗ m ≫ (λₗ m).hom
  epi := by
    -- The map of `actionRight C m` is left action on morphisms by definition.
    have : Epi (π.f ⊵ₗ m) := (actionRight C m).map_epi π.f
    infer_instance

/-- The projective object of `IsExactModule.projectivePresentation` is `P₀ ⊙ₗ m`. -/
@[simp] theorem IsExactModule.projectivePresentation_p (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).p = π.p ⊙ₗ m := (rfl)

/-- After identifying its source, the presentation map is the original presentation acting on
`m`, followed by the unitor. -/
@[simp] theorem IsExactModule.projectivePresentation_f (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).f =
      eqToHom (h.projectivePresentation_p π m) ≫ π.f ⊵ₗ m ≫ (λₗ m).hom := by
  -- The projection equality is reflexivity locally; the transport is therefore the identity.
  change π.f ⊵ₗ m ≫ (λₗ m).hom =
    eqToHom (rfl : π.p ⊙ₗ m = π.p ⊙ₗ m) ≫ π.f ⊵ₗ m ≫ (λₗ m).hom
  rw [eqToHom_refl, Category.id_comp]

end EnoughProjectives

section QuasiFrobenius

open Limits

variable [Abelian M]

/-- If `P` and `Pᘁ` have right duals and `Pᘁ` is projective, then `P ⊙ₗ X` is injective in
an abelian exact module category. The proof follows [EGNO, Lemma 7.6.3]. -/
theorem IsExactModule.injective_actionObj_of_projective_rightDual
    (h : IsExactModule C M) (P : C) [HasRightDual P] [HasRightDual Pᘁ]
    [Projective Pᘁ] (X : M) : Injective (P ⊙ₗ X) where
  factors {A B} g f _ := by
    -- Acting by `Pᘁ` preserves the short exact sequence associated to `f`. Its cokernel term
    -- is projective by exactness, so the sequence splits and adjunction extends `g` along `f`.
    -- `actionLeft M Pᘁ` is exact: it is a left and a right adjoint, by
    -- `isLeftAdjoint_actionLeft` and `isRightAdjoint_actionLeft`.
    let adj := actionLeftAdjunction (M := M) P Pᘁ
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f) }
    have hS' := hS.map_of_exact (actionLeft M Pᘁ)
    -- The third mapped object is `Pᘁ ⊙ₗ cokernel f` by the action-object definitions.
    have : Projective (S.map (actionLeft M Pᘁ)).X₃ :=
      h.projective_actionObj Pᘁ (cokernel f)
    let r := hS'.splittingOfProjective.r
    have hr : (actionLeft M Pᘁ).map f ≫ r = 𝟙 _ := hS'.splittingOfProjective.f_r
    refine ⟨adj.homEquiv B X (r ≫ (adj.homEquiv A X).symm g),
      (adj.homEquiv_naturality_left f _).symm.trans ?_⟩
    rw [← Category.assoc, hr, Category.id_comp]
    exact (adj.homEquiv A X).apply_symm_apply g

end QuasiFrobenius

end TauCeti
