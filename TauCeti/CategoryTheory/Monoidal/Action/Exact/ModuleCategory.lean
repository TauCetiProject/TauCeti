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
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective

/-!
# Exact module categories

A category `M` with a left action of a monoidal category `C` is an *exact module category*
(`TauCeti.IsExactModule C M`) if `P ⊙ₗ m` is projective for every projective object `P` of `C` and
every object `m` of `M`.

* `TauCeti.IsExactModule.of_forall_projective`: a module category in which every object is
  projective, for instance a semisimple one, is exact.
* `TauCeti.IsExactModule.of_equivalence` and `TauCeti.IsExactModule.iff_of_equivalence`:
  exactness is invariant under equivalences of categories whose functor is left-linear, that is,
  under module equivalences.
* `TauCeti.IsExactModule.self`: a right rigid monoidal category is an exact module category over
  itself.
* `TauCeti.IsExactModule.projectivePresentation` and `TauCeti.IsExactModule.enoughProjectives`: if
  the action preserves epimorphisms in the variable of `C`, a projective presentation
  `P₀ ⟶ 𝟙_ C` of the unit gives the projective presentation `P₀ ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m` of each
  object, so an exact module category over a category with enough projectives has enough
  projectives.
* `TauCeti.IsExactModule.injective_actionObj_of_projective_rightDual` and
  `TauCeti.IsExactModule.injective_actionObj`: for an abelian exact module category, `P ⊙ₗ X` is
  injective when `Pᘁ` is projective; in particular, this holds for projective `P` when `C` is
  rigid with enough projectives.
* `TauCeti.IsExactModule.injective_of_projective`,
  `TauCeti.IsExactModule.projective_of_injective` and
  `TauCeti.IsExactModule.projective_iff_injective`: an object `X` is projective if and only if it is
  injective whenever `actionRight C X` preserves both epimorphisms and monomorphisms.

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

/-- A module category `M` over `C` is exact if `P ⊙ₗ m` is projective for every projective object
`P` of `C` and every object `m` of `M`. -/
def IsExactModule : Prop :=
  ∀ m : M, (actionRight C m).PreservesProjectiveObjects

/-- A module category is exact if and only if each functor `actionRight C m` preserves projective
objects. -/
theorem isExactModule_iff_preservesProjectiveObjects : IsExactModule C M ↔
    ∀ m : M, (actionRight C m).PreservesProjectiveObjects :=
  Iff.rfl

/-- The defining condition for an exact module category, in the form of [EGNO, Definition 7.5.1]. -/
theorem isExactModule_iff : IsExactModule C M ↔
    ∀ (P : C) (m : M), Projective P → Projective (P ⊙ₗ m) where
  mp h P m hP := by
    let := h m
    exact (actionRight C m).projective_obj_of_projective hP
  mpr h m := ⟨fun {P} hP ↦ h P m hP⟩

variable {C M}

/-- A module category in which every object is projective is exact. -/
theorem IsExactModule.of_forall_projective (h : ∀ m : M, Projective m) : IsExactModule C M :=
  fun _ ↦ ⟨fun _ ↦ h _⟩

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

variable (C) in
/-- A right rigid monoidal category is an exact module category over itself. -/
theorem IsExactModule.self [RightRigidCategory C] : IsExactModule C C :=
  (isExactModule_iff C C).2 fun P X _ ↦ projective_tensorObj_left P X

section EnoughProjectives

variable (h : IsExactModule C M)
include h

/-- In an exact module category whose action is epimorphism-preserving in the variable of `C`, a
projective presentation `π : P₀ ⟶ 𝟙_ C` of the unit gives a projective presentation
`P₀ ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m` of every object `m`. -/
noncomputable def IsExactModule.projectivePresentation (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] : ProjectivePresentation m where
  p := π.p ⊙ₗ m
  projective := by
    let := h m
    exact (actionRight C m).projective_obj π.p
  f := π.f ⊵ₗ m ≫ (λₗ m).hom
  epi := by
    -- The map of `actionRight C m` is left action on morphisms by definition.
    have : Epi (π.f ⊵ₗ m) := (actionRight C m).map_epi π.f
    infer_instance

/-- The projective object of `IsExactModule.projectivePresentation` is `P₀ ⊙ₗ m`. -/
@[simp] theorem IsExactModule.projectivePresentation_p (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).p = π.p ⊙ₗ m := (rfl)

/-- After identifying the source via `IsExactModule.projectivePresentation_p`, the presentation map
is `π.f ⊵ₗ m` followed by the left unitor of the action. -/
@[simp] theorem IsExactModule.projectivePresentation_f (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).f =
      eqToHom (h.projectivePresentation_p π m) ≫ π.f ⊵ₗ m ≫ (λₗ m).hom := by
  exact (Category.id_comp (π.f ⊵ₗ m ≫ (λₗ m).hom)).symm

/-- An exact module category over a monoidal category with enough projectives, whose action
preserves epimorphisms in the variable of `C`, has enough projectives. -/
theorem IsExactModule.enoughProjectives [EnoughProjectives C]
    [∀ m : M, (actionRight C m).PreservesEpimorphisms] : EnoughProjectives M where
  presentation m := ⟨h.projectivePresentation (EnoughProjectives.presentation (𝟙_ C)).some m⟩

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
    let := h (cokernel f)
    have : Projective (S.map (actionLeft M Pᘁ)).X₃ :=
      (actionRight C (cokernel f)).projective_obj Pᘁ
    let r := hS'.splittingOfProjective.r
    have hr : (actionLeft M Pᘁ).map f ≫ r = 𝟙 _ := hS'.splittingOfProjective.f_r
    refine ⟨adj.homEquiv B X (r ≫ (adj.homEquiv A X).symm g),
      (adj.homEquiv_naturality_left f _).symm.trans ?_⟩
    rw [← Category.assoc, hr, Category.id_comp]
    exact (adj.homEquiv A X).apply_symm_apply g

variable [RigidCategory C] [EnoughProjectives C]

/-- In an abelian exact module category over a rigid monoidal category with enough projectives,
the action of a projective object on any object is injective [EGNO, Lemma 7.6.3]. -/
theorem IsExactModule.injective_actionObj (h : IsExactModule C M) (P : C) [Projective P]
    (X : M) : Injective (P ⊙ₗ X) :=
  haveI : Projective Pᘁ :=
    (projective_rightDual_iff P).2 (RigidCategory.injective_of_projective P)
  h.injective_actionObj_of_projective_rightDual P X

/-- In an abelian exact module category over a rigid monoidal category with enough projectives,
a projective object `X` is injective if `actionRight C X` preserves epimorphisms. -/
theorem IsExactModule.injective_of_projective (h : IsExactModule C M)
    (X : M) [(actionRight C X).PreservesEpimorphisms] [Projective X] : Injective X := by
  -- A projective `X` is a retract of the projective presentation `P₀ ⊙ₗ X ⟶ X`.
  let π := (EnoughProjectives.presentation (𝟙_ C)).some
  let hInjective : Injective (h.projectivePresentation π X).p := h.injective_actionObj π.p X
  exact Retract.injective (i := hInjective)
    ⟨Projective.factorThru (𝟙 X) (h.projectivePresentation π X).f,
    (h.projectivePresentation π X).f, Projective.factorThru_comp _ _⟩

omit [Abelian M] in
/-- In an exact module category over a rigid monoidal category with enough projectives, an injective
object `X` is projective if `actionRight C X` preserves monomorphisms. -/
theorem IsExactModule.projective_of_injective (h : IsExactModule C M)
    (X : M) [(actionRight C X).PreservesMonomorphisms] [Injective X] : Projective X := by
  -- Embed the unit into a projective `Q`; then `X` is a retract of the projective `Q ⊙ₗ X`.
  obtain ⟨Q, i, _, _⟩ := RigidCategory.exists_mono_projective (𝟙_ C)
  -- The map of `actionRight C X` is left action on morphisms by definition.
  have : Mono (i ⊵ₗ X) := (actionRight C X).map_mono i
  let := h X
  have : Projective (Q ⊙ₗ X) := (actionRight C X).projective_obj Q
  exact Retract.projective ⟨(λₗ X).inv ≫ i ⊵ₗ X,
    Injective.factorThru (𝟙 X) ((λₗ X).inv ≫ i ⊵ₗ X), Injective.comp_factorThru _ _⟩

/-- In an abelian exact module category over a rigid monoidal category with enough projectives,
an object `X` is projective if and only if it is injective when `actionRight C X` preserves
epimorphisms and monomorphisms [EGNO, Corollary 7.6.4]. -/
theorem IsExactModule.projective_iff_injective (h : IsExactModule C M)
    (X : M) [(actionRight C X).PreservesEpimorphisms]
    [(actionRight C X).PreservesMonomorphisms] :
    Projective X ↔ Injective X :=
  ⟨fun _ ↦ h.injective_of_projective X, fun _ ↦ h.projective_of_injective X⟩

end QuasiFrobenius

end TauCeti
