/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective

/-!
# Exact module categories

A category `M` with a left action of a monoidal category `C` is an *exact module category*
(`TauCeti.IsExactModule C M`) if `P ⊙ₗ m` is projective for every projective object `P` of `C` and
every object `m` of `M`.

* `TauCeti.projective_actionObj_of_projective`: over any monoidal category, `X ⊙ₗ Q` is projective
  whenever `Q` is projective, `X` has a left dual and the action of that dual preserves
  epimorphisms; over a left rigid monoidal category this holds for every `X`
  (`TauCeti.projective_actionObj`).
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

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.5,
  Definition 7.5.1, Exercise 7.5.2 and Example 7.5.5, and §7.6, Lemma 7.6.1.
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
  ∀ (P : C) (m : M), Projective P → Projective (P ⊙ₗ m)

variable {C M}

/-- In an exact module category, the action of a projective object on any object is projective. -/
theorem IsExactModule.projective_actionObj (h : IsExactModule C M) (P : C) [Projective P]
    (m : M) : Projective (P ⊙ₗ m) :=
  h P m ‹_›

/-- If `X` has a left dual whose action preserves epimorphisms, then the action of `X` preserves
projective objects: it is left adjoint to the action of `ᘁX`. -/
theorem projective_actionObj_of_projective (X : C) [HasLeftDual X]
    [(actionLeft M (ᘁX)).PreservesEpimorphisms] (Q : M) [Projective Q] :
    Projective (X ⊙ₗ Q) :=
  (actionLeftAdjunction (M := M) (ᘁX) X).map_projective Q ‹_›

/-- Over a left rigid monoidal category, the action of any object preserves projective objects
[EGNO, Exercise 7.5.2]. -/
theorem projective_actionObj [LeftRigidCategory C] (X : C) (Q : M) [Projective Q] :
    Projective (X ⊙ₗ Q) :=
  haveI : (actionLeft M (ᘁX)).IsLeftAdjoint :=
    (actionLeftAdjunction (M := M) (ᘁ(ᘁX)) (ᘁX)).isLeftAdjoint
  projective_actionObj_of_projective X Q

/-- A module category in which every object is projective is exact. -/
theorem IsExactModule.of_forall_projective (h : ∀ m : M, Projective m) : IsExactModule C M :=
  fun _ _ _ ↦ h _

variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Exactness of module categories is invariant under equivalences whose functor is left-linear:
`P ⊙ₗ n ≅ e.functor (P ⊙ₗ e.inverse n)` up to the counit of `e`. -/
theorem IsExactModule.of_equivalence (e : M ≌ N) [e.functor.LeftLinear C]
    (h : IsExactModule C M) : IsExactModule C N := fun P n hP ↦
  Projective.of_iso
    ((Functor.LeftLinear.μₗIso e.functor P (e.inverse.obj n)).symm ≪≫
      (actionLeft N P).mapIso (e.counitIso.app n))
    ((e.map_projective_iff _).2 (h P _ hP))

/-- Exactness of module categories is invariant under equivalences whose functor is
left-linear. -/
theorem IsExactModule.iff_of_equivalence (e : M ≌ N) [e.functor.LeftLinear C] :
    IsExactModule C M ↔ IsExactModule C N :=
  letI : e.symm.functor.LeftLinear C := e.inverseLeftLinear C
  ⟨of_equivalence e, of_equivalence e.symm⟩

variable (C) in
/-- A right rigid monoidal category is an exact module category over itself. -/
theorem IsExactModule.self [RightRigidCategory C] : IsExactModule C C := fun P X _ ↦
  projective_tensorObj_left P X

section EnoughProjectives

variable (h : IsExactModule C M)
include h

/-- In an exact module category whose action is epimorphism-preserving in the variable of `C`, a
projective presentation `π : P₀ ⟶ 𝟙_ C` of the unit gives a projective presentation
`P₀ ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m` of every object `m`. -/
@[expose] noncomputable def IsExactModule.projectivePresentation (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] : ProjectivePresentation m where
  p := π.p ⊙ₗ m
  projective := h.projective_actionObj π.p m
  f := π.f ⊵ₗ m ≫ (λₗ m).hom
  epi := by
    have : Epi (π.f ⊵ₗ m) := inferInstanceAs (Epi ((actionRight C m).map π.f))
    infer_instance

/-- The projective object of `IsExactModule.projectivePresentation` is `P₀ ⊙ₗ m`. -/
@[simp] theorem IsExactModule.projectivePresentation_p (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).p = π.p ⊙ₗ m := (rfl)

/-- The epimorphism of `IsExactModule.projectivePresentation` is `π ⊙ₗ m` followed by the left
unitor of the action. -/
@[simp] theorem IsExactModule.projectivePresentation_f (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (h.projectivePresentation π m).f = π.f ⊵ₗ m ≫ (λₗ m).hom := (rfl)

/-- An exact module category over a monoidal category with enough projectives, whose action
preserves epimorphisms in the variable of `C`, has enough projectives. -/
theorem IsExactModule.enoughProjectives [EnoughProjectives C]
    [∀ m : M, (actionRight C m).PreservesEpimorphisms] : EnoughProjectives M where
  presentation m := ⟨h.projectivePresentation (EnoughProjectives.presentation (𝟙_ C)).some m⟩

end EnoughProjectives

end TauCeti
