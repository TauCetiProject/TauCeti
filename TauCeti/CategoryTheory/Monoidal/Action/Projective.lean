/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Finite.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import TauCeti.CategoryTheory.Adjunction.Injective
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Exact module categories

A left action of a monoidal category `C` on a category `M` is *exact* if `P ⊙ₗ m` is projective
for every projective object `P` of `C` and every object `m` of `M`. This is the projectivity
condition defining exact module categories over finite tensor categories; it is a property of the
action, unrelated to exactness of the action functors.

This file introduces the class `TauCeti.IsExactModule`, its two defining-condition
characterizations, and invariance under left-linear equivalences. It gives an explicit projective
presentation from any projective presentation of the tensor unit and proves the structural
projective and injective results of an exact module category.

* The regular action of a right rigid monoidal category on itself is exact
  (`TauCeti.IsExactModule.self`), because tensoring on the right with a dualizable object
  preserves projective objects.
* For an exact action on an abelian category, the action of a projective object having both duals
  sends monomorphisms and epimorphisms to split ones
  (`TauCeti.IsExactModule.isSplitMono_actionHomRight`,
  `TauCeti.IsExactModule.isSplitEpi_actionHomRight`).
* In an abelian exact module category, `P ⊙ₗ m` is injective when `P` and `Pᘁ` have right duals
  and `Pᘁ` is projective (`TauCeti.IsExactModule.injective_actionObj_of_projective_rightDual`):
  `P ⊙ₗ -` is right adjoint to `Pᘁ ⊙ₗ -`, which sends monomorphisms to split monomorphisms.
* Consequently `I ⊙ₗ m` is injective whenever `I` is injective
  (`TauCeti.IsExactModule.injective_actionObj`): the functor `I ⊙ₗ -` is right adjoint to
  `Iᘁ ⊙ₗ -`, and `Iᘁ` is projective, so `Iᘁ ⊙ₗ -` sends each monomorphism to a split
  monomorphism.
* If `C` has enough projectives and the functors `actionRight C m` preserve epimorphisms, every
  object `m` is a quotient of the projective object `P ⊙ₗ m`, where `P` is a projective object
  mapping onto the unit; so `M` has enough projectives
  (`TauCeti.IsExactModule.enoughProjectives`). Dually, if `C` is moreover rigid, `M` is abelian
  and the functors `actionRight C m` preserve monomorphisms, `M` has enough injectives
  (`TauCeti.IsExactModule.enoughInjectives`).
* Consequently, for an exact action of a rigid monoidal category with enough projectives on an
  abelian category `M`, an object `m` whose action functor `actionRight C m` preserves
  epimorphisms and monomorphisms is projective if and only if it is injective
  (`TauCeti.IsExactModule.projective_iff_injective`), extending the quasi-Frobenius property
  `TauCeti.RigidCategory.projective_iff_injective` of the regular action.
* A lax left-linear additive functor `F` out of an exact module category over a rigid monoidal
  category with enough projectives is exact, provided that the functors `actionRight C n` of the
  target preserve epimorphisms (`TauCeti.IsExactModule.shortExact_map_of_laxLeftLinear`,
  `TauCeti.IsExactModule.preservesFiniteLimits_of_laxLeftLinear`,
  `TauCeti.IsExactModule.preservesFiniteColimits_of_laxLeftLinear`). For a short exact sequence `S`
  and a projective object `P` mapping onto the unit, `P ⊙ₗ S` splits because `P ⊙ₗ S.X₃` is
  projective, so `F` sends it to a split short exact sequence, which the lineators identify with
  `P ⊙ₗ F(S)`. The functor `P ⊙ₗ -` of the target is exact, and it is faithful
  (`CategoryTheory.MonoidalCategory.MonoidalLeftAction.faithful_actionLeft_of_epi`), so it reflects
  short exact sequences. Between finite linear categories such a linear functor therefore has a
  right adjoint (`TauCeti.IsExactModule.isLeftAdjoint_of_laxLeftLinear`); when `F` is left-linear,
  this right adjoint is again left-linear by `CategoryTheory.Adjunction.rightAdjointLeftLinear`.

For a single object `m`, the assumptions on the `C` variable are only made for that object, as
`(actionRight C m).PreservesEpimorphisms` and `(actionRight C m).PreservesMonomorphisms`. They
cannot be dropped: in characteristic two, let the representations of the cyclic group of order
two act on modules over the path algebra of the quiver `1 → 2` through the semisimplification
functor to vector spaces, which kills projective representations. This action is exact, but the
path algebra has a projective module that is not injective and an injective module that is not
projective; the action functors of nonzero modules do not preserve the epimorphism from the
regular representation onto the trivial one, nor the monomorphism in the other direction.

Likewise the exactness of module functors needs the assumption on the target: in characteristic
two, the semisimplification functor from the representations of the cyclic group of order two to
vector spaces is a module functor out of the regular, exact, module category, but it is not exact,
since it kills the regular representation and not the trivial one.

## Main declarations

* `TauCeti.IsExactModule`: the action of `C` on `M` sends projective objects of `C` to projective
  objects of `M`;
* `TauCeti.isExactModule_iff` and `TauCeti.isExactModule_iff_preservesProjectiveObjects`:
  the objectwise projectivity condition and Mathlib preservation instances characterize the class;
* `TauCeti.IsExactModule.of_forall_projective`, `TauCeti.IsExactModule.of_equivalence` and
  `TauCeti.IsExactModule.iff_of_equivalence`;
* `TauCeti.IsExactModule.self`: the regular action of a right rigid monoidal category is exact;
* `TauCeti.IsExactModule.isSplitMono_actionHomRight` and
  `TauCeti.IsExactModule.isSplitEpi_actionHomRight`: projective objects with duals act by
  functors sending monomorphisms and epimorphisms to split ones;
* `TauCeti.IsExactModule.projectivePresentation`: an opaque projective presentation from any
  presentation of the tensor unit, with public object and morphism projection simp lemmas;
* `TauCeti.IsExactModule.injective_actionObj_of_projective_rightDual`: `P ⊙ₗ m` is injective
  when `P` and `Pᘁ` have right duals and `Pᘁ` is projective, with `M` abelian;
* `TauCeti.IsExactModule.injective_actionObj`: over a rigid monoidal category, `I ⊙ₗ m` is
  injective for every injective object `I`;
* `TauCeti.IsExactModule.exists_epi_actionObj` and `TauCeti.IsExactModule.exists_mono_actionObj`:
  every object is a quotient of a projective action object and a subobject of an injective action
  object;
* `TauCeti.IsExactModule.exists_mono_projective_actionObj`: every object whose action functor
  preserves monomorphisms embeds in a projective action object, without assuming `M` abelian;
* `TauCeti.IsExactModule.enoughProjectives` and `TauCeti.IsExactModule.enoughInjectives`;
* `TauCeti.IsExactModule.injective_of_projective`, `TauCeti.IsExactModule.projective_of_injective`
  and `TauCeti.IsExactModule.projective_iff_injective`;
* `TauCeti.IsExactModule.shortExact_map_of_laxLeftLinear`,
  `TauCeti.IsExactModule.preservesFiniteLimits_of_laxLeftLinear` and
  `TauCeti.IsExactModule.preservesFiniteColimits_of_laxLeftLinear`: lax left-linear additive
  functors out of an exact module category over a rigid monoidal category with enough projectives
  are exact, provided that the functors `actionRight C n` of the target preserve epimorphisms;
* `TauCeti.IsExactModule.isLeftAdjoint_of_laxLeftLinear`: under the same hypotheses, a `k`-linear
  such functor between finite linear categories has a right adjoint.

## Implementation notes

The structural results are theorems rather than instances, for two different reasons. The
conclusions of `TauCeti.IsExactModule.enoughProjectives`, `TauCeti.IsExactModule.enoughInjectives`,
`TauCeti.IsExactModule.injective_of_projective` and `TauCeti.IsExactModule.projective_of_injective`
mention only `M`, so instance search could not determine the acting category `C`; the same holds
for `TauCeti.IsExactModule.projective_iff_injective`. The class field,
`TauCeti.IsExactModule.injective_actionObj` and the splitting lemmas
`TauCeti.IsExactModule.isSplitMono_actionHomRight` and
`TauCeti.IsExactModule.isSplitEpi_actionHomRight` do name an object of `C`, but they ask for a
projective or injective factor; as explained in `TauCeti.CategoryTheory.Monoidal.Rigid.Projective`,
instances with such hypotheses make failing searches time out instead of failing.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.5.1,
  the observation after Exercise 7.5.2, Example 7.5.5, Lemma 7.6.1, Lemma 7.6.3,
  Corollary 7.6.4 and Proposition 7.6.9
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]

/-- A left action of a monoidal category `C` on a category `M` is *exact* if `P ⊙ₗ m` is
projective for every projective object `P` of `C` and every object `m` of `M`. Over a finite
tensor category, a finite module category with this property is an exact module category. -/
class IsExactModule : Prop where
  /-- The action of a projective object of `C` on any object of `M` is projective. -/
  projective_actionObj (P : C) [Projective P] (m : M) : Projective (P ⊙ₗ m)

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

namespace IsExactModule

/-- The regular left action of a right rigid monoidal category on itself is exact: `P ⊗ X` is
projective whenever `P` is. -/
instance self [RightRigidCategory C] : IsExactModule C C where
  projective_actionObj P _ X := projective_tensorObj_left P X

variable {C M}

section Equivalence

/-- An action on a category in which every object is projective is exact. This isolates the
projectivity observation after [EGNO, Exercise 7.5.2]. -/
theorem of_forall_projective (h : ∀ m : M, Projective m) : IsExactModule C M :=
  ⟨fun P _ m ↦ h (P ⊙ₗ m)⟩

variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Exactness of module categories is invariant under equivalences whose functor is left-linear. -/
theorem of_equivalence (e : M ≌ N) [e.functor.LeftLinear C]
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
theorem iff_of_equivalence (e : M ≌ N) [e.functor.LeftLinear C] :
    IsExactModule C M ↔ IsExactModule C N :=
  letI : e.symm.functor.LeftLinear C := e.inverseLeftLinear C
  ⟨of_equivalence e, of_equivalence e.symm⟩

end Equivalence

section Injective

variable [IsExactModule C M]

/-- In an exact module category, the action of a projective object having a left and a right dual
sends every monomorphism to a split monomorphism: its cokernel is the action of the projective
object on the cokernel of the original monomorphism, which is projective. -/
theorem isSplitMono_actionHomRight [Abelian M] (P : C) [Projective P] [HasLeftDual P]
    [HasRightDual P] {a b : M} (f : a ⟶ b) [Mono f] : IsSplitMono (P ⊴ₗ f) := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f, mono_f := ‹_› }
  -- The third mapped object is `P ⊙ₗ cokernel f` by the action-object definitions.
  have : Projective ((ShortComplex.cokernelSequence f).map
      (MonoidalLeftAction.actionLeft M P)).X₃ := projective_actionObj P (cokernel f)
  exact (hS.map_of_exact (MonoidalLeftAction.actionLeft M P)).splittingOfProjective.isSplitMono_f

/-- In an exact module category, the action of a projective object having a left dual sends every
epimorphism to a split epimorphism, since the target is projective. -/
theorem isSplitEpi_actionHomRight (P : C) [Projective P] [HasLeftDual P] {b c : M} (g : b ⟶ c)
    [Epi g] : IsSplitEpi (P ⊴ₗ g) := by
  have : Projective (P ⊙ₗ c) := projective_actionObj P c
  -- The map of `actionLeft M P` is right action on morphisms by definition.
  have : Epi (P ⊴ₗ g) := (MonoidalLeftAction.actionLeft M P).map_epi g
  exact ⟨⟨Projective.factorThru (𝟙 _) (P ⊴ₗ g), Projective.factorThru_comp _ _⟩⟩

/-- If `P` and its right dual have right duals and the right dual is projective, then
`P ⊙ₗ m` is injective in an abelian exact module category. This isolates the dual-object
hypotheses in the argument of [EGNO, Lemma 7.6.3]. -/
theorem injective_actionObj_of_projective_rightDual [Abelian M] (P : C) [HasRightDual P]
    [HasRightDual Pᘁ] [Projective Pᘁ] (m : M) : Injective (P ⊙ₗ m) :=
  (MonoidalLeftAction.actionLeftAdjunction (M := M) P Pᘁ).injective_obj_of_isSplitMono_map
    (fun _ _ f _ ↦ isSplitMono_actionHomRight Pᘁ f) m

/-- In an exact module category over a rigid monoidal category, `I ⊙ₗ m` is injective for every
injective object `I` of `C` and every object `m`. -/
theorem injective_actionObj [RigidCategory C] [Abelian M] (I : C) [Injective I] (m : M) :
    Injective (I ⊙ₗ m) :=
  have : Projective Iᘁ := (projective_rightDual_iff I).2 ‹_›
  injective_actionObj_of_projective_rightDual I m

end Injective

section Enough

variable [IsExactModule C M]

/-- In an exact module category whose action is epimorphism-preserving in the variable of `C`, a
projective presentation `π : P₀ ⟶ 𝟙_ C` of the unit gives a projective presentation
`P₀ ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m` of every object `m`. -/
noncomputable def projectivePresentation (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] : ProjectivePresentation m where
  p := π.p ⊙ₗ m
  projective := projective_actionObj π.p m
  f := π.f ⊵ₗ m ≫ (λₗ m).hom
  epi := by
    -- The map of `actionRight C m` is left action on morphisms by definition.
    have : Epi (π.f ⊵ₗ m) := (actionRight C m).map_epi π.f
    infer_instance

/-- The projective object of `projectivePresentation` is `P₀ ⊙ₗ m`. -/
@[simp] theorem projectivePresentation_p (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (projectivePresentation π m).p = π.p ⊙ₗ m := (rfl)

/-- After identifying its source, the presentation map is the original presentation acting on
`m`, followed by the unitor. -/
@[simp] theorem projectivePresentation_f (π : ProjectivePresentation (𝟙_ C))
    (m : M) [(actionRight C m).PreservesEpimorphisms] :
    (projectivePresentation π m).f =
      eqToHom (projectivePresentation_p π m) ≫ π.f ⊵ₗ m ≫ (λₗ m).hom := by
  -- The projection equality is reflexivity locally; the transport is therefore the identity.
  change π.f ⊵ₗ m ≫ (λₗ m).hom =
    eqToHom (rfl : π.p ⊙ₗ m = π.p ⊙ₗ m) ≫ π.f ⊵ₗ m ≫ (λₗ m).hom
  rw [eqToHom_refl, Category.id_comp]

/-- In an exact module category over a monoidal category with enough projectives, every object
`m` whose action functor preserves epimorphisms is a quotient of `P ⊙ₗ m` for a projective object
`P` of `C`, and `P ⊙ₗ m` is projective. -/
theorem exists_epi_actionObj [EnoughProjectives C] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    ∃ (P : C) (f : P ⊙ₗ m ⟶ m), Projective P ∧ Projective (P ⊙ₗ m) ∧ Epi f := by
  let π := (EnoughProjectives.presentation (𝟙_ C)).some
  -- The projection lemma identifies the source of the opaque presentation with `π.p ⊙ₗ m`.
  let f : π.p ⊙ₗ m ⟶ m := eqToHom (projectivePresentation_p π m).symm ≫
    (projectivePresentation π m).f
  exact ⟨π.p, f, inferInstance, projective_actionObj _ _, inferInstance⟩

/-- In an exact module category over a rigid monoidal category with enough projectives, every
object whose action functor preserves monomorphisms embeds in a projective action object.
No abelian structure on the module category is required. -/
theorem exists_mono_projective_actionObj [RigidCategory C] [EnoughProjectives C] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    ∃ (Q : C) (f : m ⟶ Q ⊙ₗ m), Projective Q ∧ Projective (Q ⊙ₗ m) ∧ Mono f := by
  obtain ⟨Q, i, _, _⟩ := RigidCategory.exists_mono_projective (𝟙_ C)
  -- The map of `actionRight C m` is left action on morphisms by definition.
  have : Mono (i ⊵ₗ m) := (MonoidalLeftAction.actionRight C m).map_mono i
  exact ⟨Q, (λₗ m).inv ≫ i ⊵ₗ m, inferInstance, projective_actionObj Q m, inferInstance⟩

/-- In an exact module category over a rigid monoidal category with enough projectives, every
object `m` whose action functor preserves monomorphisms is a subobject of `I ⊙ₗ m` for an injective
object `I` of `C`, and `I ⊙ₗ m` is both projective and injective. -/
theorem exists_mono_actionObj [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    ∃ (I : C) (f : m ⟶ I ⊙ₗ m), Injective I ∧ Projective (I ⊙ₗ m) ∧ Injective (I ⊙ₗ m) ∧
      Mono f := by
  obtain ⟨I, f, _, hP, hmono⟩ := exists_mono_projective_actionObj (C := C) m
  have : Injective I := RigidCategory.injective_of_projective I
  exact ⟨I, f, inferInstance, hP, injective_actionObj I m, hmono⟩

variable (C M)

/-- An exact module category over a monoidal category with enough projectives has enough
projectives, provided that the functors `actionRight C m` preserve epimorphisms. -/
theorem enoughProjectives [EnoughProjectives C]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    EnoughProjectives M where
  presentation m := ⟨projectivePresentation (EnoughProjectives.presentation (𝟙_ C)).some m⟩

/-- An exact module category over a rigid monoidal category with enough projectives has enough
injectives, provided that the functors `actionRight C m` preserve monomorphisms. -/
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
injective object whose action functor preserves monomorphisms is projective. -/
theorem projective_of_injective [RigidCategory C] [EnoughProjectives C] (m : M)
    [Injective m] [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    Projective m := by
  obtain ⟨Q, f, _, _, _⟩ := exists_mono_projective_actionObj (C := C) m
  exact Retract.projective ⟨f, Injective.factorThru (𝟙 m) f, Injective.comp_factorThru _ _⟩

/-- In an exact module category over a rigid monoidal category with enough projectives, an object
`m` whose action functor `actionRight C m` preserves epimorphisms and monomorphisms is projective
if and only if it is injective. -/
theorem projective_iff_injective [RigidCategory C] [EnoughProjectives C] [Abelian M] (m : M)
    [(MonoidalLeftAction.actionRight C m).PreservesEpimorphisms]
    [(MonoidalLeftAction.actionRight C m).PreservesMonomorphisms] :
    Projective m ↔ Injective m :=
  ⟨fun _ ↦ injective_of_projective C m, fun _ ↦ projective_of_injective C m⟩

end Enough

section ModuleFunctor

variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
variable (C) [RigidCategory C] [EnoughProjectives C] [Abelian M] [IsExactModule C M] [Abelian N]
  [∀ n : N, (MonoidalLeftAction.actionRight C n).PreservesEpimorphisms]
  (F : M ⥤ N) [F.Additive] [F.LaxLeftLinear C]

include C

/-- A lax left-linear additive functor `F` out of an exact module category over a rigid monoidal
category with enough projectives sends short exact sequences to short exact sequences, provided
that the functors `actionRight C n` of the target preserve epimorphisms. -/
theorem shortExact_map_of_laxLeftLinear {S : ShortComplex M} (hS : S.ShortExact) :
    (S.map F).ShortExact := by
  obtain ⟨P, π, _, _⟩ : ∃ (P : C) (π : P ⟶ 𝟙_ C), Projective P ∧ Epi π :=
    ⟨_, Projective.π (𝟙_ C), inferInstance, inferInstance⟩
  have := MonoidalLeftAction.faithful_actionLeft_of_epi (D := N) π
  -- `P ⊙ₗ S` is short exact with projective third term, hence split, and so is its image by `F`.
  have : Projective (S.map (MonoidalLeftAction.actionLeft M P)).X₃ := projective_actionObj P S.X₃
  have hPS := hS.map_of_exact (MonoidalLeftAction.actionLeft M P)
  -- The mate of the lineators at `Pᘁ` is an isomorphism `F(P ⊙ₗ S) ≅ P ⊙ₗ F(S)`, and `P ⊙ₗ -`
  -- reflects short exactness.
  exact ShortExact.reflects_shortExact_of_faithful (MonoidalLeftAction.actionLeft N P) <|
    ShortComplex.shortExact_of_iso
      (S.mapNatIso (asIso (Functor.LaxLeftLinear.dualLineator F P Pᘁ)))
      (hPS.splittingOfProjective.map F).shortExact

/-- A lax left-linear additive functor out of an exact module category over a rigid monoidal
category with enough projectives preserves finite limits, provided that the functors
`actionRight C n` of the target preserve epimorphisms. -/
theorem preservesFiniteLimits_of_laxLeftLinear : PreservesFiniteLimits F := by
  have h := (Functor.exact_tfae F).out 1 4
  exact (h.1 fun _ hS ↦ shortExact_map_of_laxLeftLinear C F hS).left

/-- A lax left-linear additive functor out of an exact module category over a rigid monoidal
category with enough projectives preserves finite colimits, provided that the functors
`actionRight C n` of the target preserve epimorphisms. -/
theorem preservesFiniteColimits_of_laxLeftLinear : PreservesFiniteColimits F := by
  have h := (Functor.exact_tfae F).out 1 4
  exact (h.1 fun _ hS ↦ shortExact_map_of_laxLeftLinear C F hS).right

/-- A lax left-linear, `k`-linear functor from a finite exact module category over a rigid monoidal
category with enough projectives to a finite module category whose functors `actionRight C n`
preserve epimorphisms has a right adjoint. -/
theorem isLeftAdjoint_of_laxLeftLinear {k : Type*} [Field k] [Linear k M] [Linear k N]
    [F.Linear k] (hM : IsFiniteLinear k M) (hN : IsFiniteLinear k N) : F.IsLeftAdjoint :=
  have := preservesFiniteColimits_of_laxLeftLinear C F
  hM.isLeftAdjoint_of_preservesFiniteColimits hN F

end ModuleFunctor

end IsExactModule

end TauCeti

/-! ### Projective-object preservation by left-linear functors

A unit presentation acts by an epimorphism on the source projective object. Its splitting
maps to a retract, while a split-epic lineator makes the intermediate target object projective.
These criteria do not require bundled scalar-linear module functors.

Preservation criteria contributed by Jin-Cheng Guu, aided by Muse Spark and Codex.
-/

open scoped MonoidalLeftAction
open CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  [TauCeti.IsExactModule C N] (F : M ⥤ N)

/-- A lax left-linear functor into an exact module category sends a projective object
to a projective object when its unit-presentation action is epic and its lineator is split epic. -/
theorem LaxLeftLinear.projective_obj_of_unitPresentation [F.LaxLeftLinear C]
    (U : ProjectivePresentation (𝟙_ C)) (m : M) [Projective m]
    [Epi (U.f ⊵ₗ m)] [IsSplitEpi (LaxLeftLinear.μₗ F U.p m)] : Projective (F.obj m) := by
  let p : U.p ⊙ₗ m ⟶ m := (U.f ⊵ₗ m) ≫ (λₗ m).hom
  have : Epi p := epi_comp _ _
  have : Projective (U.p ⊙ₗ F.obj m) := TauCeti.IsExactModule.projective_actionObj _ _
  have : Projective (F.obj (U.p ⊙ₗ m)) :=
    (Retract.mk (section_ (LaxLeftLinear.μₗ F U.p m))
      (LaxLeftLinear.μₗ F U.p m) (IsSplitEpi.id _)).projective
  let r : Retract m (U.p ⊙ₗ m) :=
    ⟨Projective.factorThru (𝟙 m) p, p, Projective.factorThru_comp _ _⟩
  exact (r.map F).projective

/-- A lax left-linear functor preserves projective objects when each projective source object
has an epic unit-presentation action and a split-epic lineator. -/
theorem LaxLeftLinear.preservesProjectiveObjects_of_unitPresentation [F.LaxLeftLinear C]
    (U : ProjectivePresentation (𝟙_ C))
    (hE : ∀ (m : M) [Projective m], Epi (U.f ⊵ₗ m))
    (hμ : ∀ (m : M) [Projective m], IsSplitEpi (LaxLeftLinear.μₗ F U.p m)) :
    F.PreservesProjectiveObjects where
  projective_obj {m} hm := by
    let _ := hm
    let _ := hE m
    let _ := hμ m
    exact LaxLeftLinear.projective_obj_of_unitPresentation F U m

/-- A strong left-linear functor into an exact module category preserves projective objects
when the chosen unit-presentation action is epic on every projective source object. -/
theorem LeftLinear.preservesProjectiveObjects_of_unitPresentation [F.LeftLinear C]
    (U : ProjectivePresentation (𝟙_ C))
    (hE : ∀ (m : M) [Projective m], Epi (U.f ⊵ₗ m)) :
    F.PreservesProjectiveObjects :=
  LaxLeftLinear.preservesProjectiveObjects_of_unitPresentation F U hE fun _ ↦ inferInstance

/-- A lax left-linear functor into an exact module category preserves projective objects
if the unit presenter has a right dual and its action is epic on projective source objects. -/
theorem LaxLeftLinear.preservesProjectiveObjects_of_unitPresentation_of_rightDual
    [F.LaxLeftLinear C] (U : ProjectivePresentation (𝟙_ C)) [HasRightDual U.p]
    (hE : ∀ (m : M) [Projective m], Epi (U.f ⊵ₗ m)) :
    F.PreservesProjectiveObjects :=
  LaxLeftLinear.preservesProjectiveObjects_of_unitPresentation F U hE fun _ ↦ inferInstance

/-- A strong left-linear functor into an exact module category preserves projective objects
when the actor has enough projectives and the source action functors preserve epimorphisms. -/
theorem LeftLinear.preservesProjectiveObjects [F.LeftLinear C] [EnoughProjectives C]
    [∀ m : M, (actionRight C m).PreservesEpimorphisms] : F.PreservesProjectiveObjects :=
  LeftLinear.preservesProjectiveObjects_of_unitPresentation F
    (EnoughProjectives.presentation (𝟙_ C)).some
    fun m ↦ (actionRight C m).map_epi _

/-- A lax left-linear functor into an exact module category preserves projective objects over
a right rigid actor with enough projectives, if source action functors preserve epimorphisms. -/
theorem LaxLeftLinear.preservesProjectiveObjects [F.LaxLeftLinear C]
    [RightRigidCategory C] [EnoughProjectives C]
    [∀ m : M, (actionRight C m).PreservesEpimorphisms] : F.PreservesProjectiveObjects :=
  LaxLeftLinear.preservesProjectiveObjects_of_unitPresentation_of_rightDual F
    (EnoughProjectives.presentation (𝟙_ C)).some
    fun m ↦ (actionRight C m).map_epi _

end CategoryTheory.Functor
