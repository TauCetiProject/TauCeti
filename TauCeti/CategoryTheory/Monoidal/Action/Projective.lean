/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Exact module categories

A left action of a monoidal category `C` on a category `M` is *exact* if `P ⊙ₗ m` is projective
for every projective object `P` of `C` and every object `m` of `M`. This is the projectivity
condition defining exact module categories over finite tensor categories; it is a property of the
action, unrelated to exactness of the action functors.

This file introduces the class `TauCeti.IsExactModule` and proves the basic facts about projective
and injective objects of an exact module category over a rigid monoidal category.

* The regular action of a rigid monoidal category on itself is exact
  (`TauCeti.IsExactModule.self`), because projective objects form a tensor ideal.
* For an exact action of a rigid monoidal category on an abelian category, the action of a
  projective object sends monomorphisms and epimorphisms to split ones
  (`TauCeti.IsExactModule.isSplitMono_actionHomRight`,
  `TauCeti.IsExactModule.isSplitEpi_actionHomRight`).
* Consequently `I ⊙ₗ m` is injective whenever `I` is injective
  (`TauCeti.IsExactModule.injective_actionObj`): the functor `I ⊙ₗ -` is right adjoint to
  `Iᘁ ⊙ₗ -`, and `Iᘁ` is projective, so `Iᘁ ⊙ₗ -` sends each monomorphism to a split
  monomorphism.
* If `C` has enough projectives and the action is right exact in the `C` variable, every object
  `m` is a quotient of the projective object `P ⊙ₗ m`, where `P` is a projective object mapping
  onto the unit; so `M` has enough projectives (`TauCeti.IsExactModule.enoughProjectives`).
  Dually, if `C` is moreover rigid, `M` is abelian and the action is left exact in the `C`
  variable, `M` has enough injectives (`TauCeti.IsExactModule.enoughInjectives`).
* Consequently, over a rigid monoidal category with enough projectives, an object of an exact
  module category is projective if and only if it is injective
  (`TauCeti.IsExactModule.projective_iff_injective`), extending the quasi-Frobenius property
  `TauCeti.RigidCategory.projective_iff_injective` of the regular action.

The exactness assumptions in the `C` variable are stated for the single object `m` concerned, as
`(actionRight C m).PreservesEpimorphisms` and `(actionRight C m).PreservesMonomorphisms`. They
cannot be dropped: in characteristic two, let the representations of the cyclic group of order
two act on modules over the path algebra of the quiver `1 → 2` through the semisimplification
functor to vector spaces, which kills projective representations. This action is exact, but the
path algebra has a projective module that is not injective and an injective module that is not
projective; the action functors of nonzero modules do not preserve the epimorphism from the
regular representation onto the trivial one, nor the monomorphism in the other direction.

## Main declarations

* `TauCeti.IsExactModule`: the action of `C` on `M` sends projective objects of `C` to projective
  objects of `M`;
* `TauCeti.IsExactModule.self`: the regular action of a rigid monoidal category is exact;
* `TauCeti.IsExactModule.isSplitMono_actionHomRight` and
  `TauCeti.IsExactModule.isSplitEpi_actionHomRight`: projective objects act by split-exact
  functors;
* `TauCeti.IsExactModule.injective_actionObj`: over a rigid monoidal category, `I ⊙ₗ m` is
  injective for every injective object `I`;
* `TauCeti.IsExactModule.exists_epi_actionObj` and `TauCeti.IsExactModule.exists_mono_actionObj`:
  every object is a quotient of a projective action object and a subobject of an injective action
  object;
* `TauCeti.IsExactModule.enoughProjectives` and `TauCeti.IsExactModule.enoughInjectives`;
* `TauCeti.IsExactModule.injective_of_projective`, `TauCeti.IsExactModule.projective_of_injective`
  and `TauCeti.IsExactModule.projective_iff_injective`.

## Implementation notes

The structural results are theorems rather than instances: their conclusions mention only `M`,
so instance search could not determine the acting category `C`. The class field is not an
instance either, for the reason explained in `TauCeti.CategoryTheory.Monoidal.Rigid.Projective`:
instances producing `Projective` from a `Projective` hypothesis make failing searches time out.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.5.1,
  Lemma 7.6.1, Lemma 7.6.3 and Corollary 7.6.4
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]

/-- A left action of a monoidal category `C` on a category `M` is *exact* if `P ⊙ₗ m` is
projective for every projective object `P` of `C` and every object `m` of `M`. Over a finite
tensor category, a finite module category with this property is an exact module category. -/
class IsExactModule : Prop where
  /-- The action of a projective object of `C` on any object of `M` is projective. -/
  projective_actionObj (P : C) [Projective P] (m : M) : Projective (P ⊙ₗ m)

namespace IsExactModule

/-- The regular left action of a rigid monoidal category on itself is exact: `P ⊗ X` is
projective whenever `P` is. -/
instance self [RigidCategory C] : IsExactModule C C where
  projective_actionObj P _ X := projective_tensorObj_left P X

variable {C M}

section Injective

variable [RigidCategory C] [Abelian M] [IsExactModule C M]

/-- In an exact module category over a rigid monoidal category, the action of a projective object
sends every monomorphism to a split monomorphism: its cokernel is the action of the projective
object on the cokernel of the original monomorphism, which is projective. -/
theorem isSplitMono_actionHomRight (P : C) [Projective P] {a b : M} (f : a ⟶ b) [Mono f] :
    IsSplitMono (P ⊴ₗ f) := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f, mono_f := ‹_› }
  have : Projective ((ShortComplex.cokernelSequence f).map
      (MonoidalLeftAction.actionLeft M P)).X₃ := projective_actionObj P (cokernel f)
  exact (hS.map_of_exact (MonoidalLeftAction.actionLeft M P)).splittingOfProjective.isSplitMono_f

omit [Abelian M] in
/-- In an exact module category over a rigid monoidal category, the action of a projective object
sends every epimorphism to a split epimorphism, since its target is projective. -/
theorem isSplitEpi_actionHomRight (P : C) [Projective P] {b c : M} (g : b ⟶ c) [Epi g] :
    IsSplitEpi (P ⊴ₗ g) := by
  have : Projective (P ⊙ₗ c) := projective_actionObj P c
  have : Epi (P ⊴ₗ g) := (MonoidalLeftAction.actionLeft M P).map_epi g
  exact ⟨⟨Projective.factorThru (𝟙 _) (P ⊴ₗ g), Projective.factorThru_comp _ _⟩⟩

/-- In an exact module category over a rigid monoidal category, `I ⊙ₗ m` is injective for every
injective object `I` of `C` and every object `m`. -/
theorem injective_actionObj (I : C) [Injective I] (m : M) : Injective (I ⊙ₗ m) := by
  let F := MonoidalLeftAction.actionLeft M Iᘁ
  let adj : F ⊣ MonoidalLeftAction.actionLeft M I := MonoidalLeftAction.actionLeftAdjunction I Iᘁ
  -- The goal is restated with `I ⊙ₗ m` written as an object of the right adjoint of `adj`.
  suffices Injective ((MonoidalLeftAction.actionLeft M I).obj m) from this
  refine ⟨fun {a b} g f _ ↦ ?_⟩
  have : Projective Iᘁ := (projective_rightDual_iff I).2 ‹_›
  obtain ⟨⟨r, hr⟩⟩ := isSplitMono_actionHomRight (M := M) Iᘁ f
  -- `r` is retyped so that its source and target are objects of `F`.
  let r' : F.obj b ⟶ F.obj a := r
  have hr' : F.map f ≫ r' = 𝟙 _ := hr
  refine ⟨adj.homEquiv _ _ (r' ≫ (adj.homEquiv _ _).symm g), (adj.homEquiv _ _).symm.injective ?_⟩
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, reassoc_of% hr']

end Injective

section Enough

variable [IsExactModule C M]

/-- In an exact module category over a monoidal category with enough projectives, every object
`m` whose action functor preserves epimorphisms is a quotient of `P ⊙ₗ m` for a projective object
`P` of `C`, and `P ⊙ₗ m` is projective. -/
theorem exists_epi_actionObj [EnoughProjectives C] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    ∃ (P : C) (f : P ⊙ₗ m ⟶ m), Projective P ∧ Projective (P ⊙ₗ m) ∧ Epi f := by
  have hπ : Epi (Projective.π (𝟙_ C) ⊵ₗ m) :=
    (MonoidalLeftAction.actionRight C m).map_epi (Projective.π (𝟙_ C))
  exact ⟨_, (Projective.π (𝟙_ C) ⊵ₗ m) ≫ (λₗ m).hom, inferInstance, projective_actionObj _ _,
    epi_comp _ _⟩

/-- In an exact module category over a rigid monoidal category with enough projectives, every
object `m` whose action functor preserves monomorphisms is a subobject of `I ⊙ₗ m` for an injective
object `I` of `C`, and `I ⊙ₗ m` is both projective and injective. -/
theorem exists_mono_actionObj [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    ∃ (I : C) (f : m ⟶ I ⊙ₗ m), Injective I ∧ Projective (I ⊙ₗ m) ∧ Injective (I ⊙ₗ m) ∧
      Mono f := by
  have hι : Mono (Injective.ι (𝟙_ C) ⊵ₗ m) :=
    (MonoidalLeftAction.actionRight C m).map_mono (Injective.ι (𝟙_ C))
  have : Projective (Injective.under (𝟙_ C)) :=
    RigidCategory.projective_of_injective (Injective.under (𝟙_ C))
  exact ⟨_, (λₗ m).inv ≫ (Injective.ι (𝟙_ C) ⊵ₗ m), inferInstance, projective_actionObj _ _,
    injective_actionObj _ _, mono_comp _ _⟩

variable (C M)

/-- An exact module category over a monoidal category with enough projectives has enough
projectives, provided that the action is right exact in the `C` variable. -/
theorem enoughProjectives [EnoughProjectives C]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    EnoughProjectives M where
  presentation m := by
    obtain ⟨_, f, _, hP, _⟩ := exists_epi_actionObj (C := C) m
    exact ⟨{ p := _, projective := hP, f := f }⟩

/-- An exact module category over a rigid monoidal category with enough projectives has enough
injectives, provided that the action is left exact in the `C` variable. -/
theorem enoughInjectives [RigidCategory C] [EnoughProjectives C] [Abelian M]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    EnoughInjectives M where
  presentation m := by
    obtain ⟨_, f, _, _, hI, _⟩ := exists_mono_actionObj (C := C) m
    exact ⟨{ J := _, injective := hI, f := f }⟩

variable {M}

/-- In an exact module category over a rigid monoidal category with enough projectives, a
projective object whose action functor preserves epimorphisms is injective: it is a retract of
the injective object `P ⊙ₗ m` of which it is a quotient. -/
theorem injective_of_projective [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [Projective m] [(MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] : Injective m := by
  obtain ⟨P, f, _, _, _⟩ := exists_epi_actionObj (C := C) m
  have : Injective P := RigidCategory.injective_of_projective P
  have : Injective (P ⊙ₗ m) := injective_actionObj P m
  exact Retract.injective ⟨Projective.factorThru (𝟙 m) f, f, Projective.factorThru_comp _ _⟩

/-- In an exact module category over a rigid monoidal category with enough projectives, an
injective object whose action functor preserves monomorphisms is projective: it is a retract of
the projective object `I ⊙ₗ m` into which it embeds. -/
theorem projective_of_injective [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [Injective m] [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    Projective m := by
  obtain ⟨I, f, _, _, _, _⟩ := exists_mono_actionObj (C := C) m
  exact Retract.projective ⟨f, Injective.factorThru (𝟙 m) f, Injective.comp_factorThru _ _⟩

/-- An exact module category over a rigid monoidal category with enough projectives is
quasi-Frobenius: an object `m` whose action functor `actionRight C m` preserves epimorphisms and
monomorphisms is projective if and only if it is injective. -/
theorem projective_iff_injective [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesEpimorphisms]
    [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    Projective m ↔ Injective m :=
  ⟨fun _ ↦ injective_of_projective C m, fun _ ↦ projective_of_injective C m⟩

end Enough

end IsExactModule

end TauCeti
