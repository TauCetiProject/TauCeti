/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.Condensed.Free

import Mathlib.Condensed.AB
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Sites.Coherent.Colimits
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Condensed modules are locally finitely presentable

Filtered colimits of condensed modules are computed sectionwise, because on the coherent site of
compact Hausdorff spaces the sheaf condition is a finite limit condition. Since the free condensed
module `R[S]` on a compact Hausdorff space `S` corepresents sections over `S`
(`CompHaus.freeModuleHomEquiv`), it is finitely presentable (`CompHaus.isFinitelyPresentable_free`);
this proof adapts the light-condensed `LightProfinite.isFinitelyPresentable_free`
(`TauCeti.Condensed.Light.Colimits`).
These free modules form a strong generator (`CondensedMod.isStrongGenerator_free`): a morphism of
condensed modules is determined by its effect on sections, and a monomorphism that is surjective on
sections is an isomorphism. Hence `CondensedMod.{u} R` is locally `ℵ₀`-presentable, and in
particular locally presentable, relative to the universe `u + 1` of its morphisms.

Local presentability is the input for Mathlib's orthogonal reflection
(`CategoryTheory.MorphismProperty.isRightAdjoint_ι_isLocal`): every object is presentable, so any
small set of morphisms has a reflective subcategory of local objects. This is how solidification
is constructed (`TauCeti.Condensed.Solid.Reflection`).
-/

public section

universe u

open CategoryTheory Limits Opposite Condensed

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (R : Type (u + 1)) [Ring R]

namespace CompHaus

/-- The free condensed module on a compact Hausdorff space is finitely presentable: maps out of it
are sections over the space, and filtered colimits of condensed modules are computed
sectionwise. -/
instance isFinitelyPresentable_free (S : CompHaus.{u}) :
    IsFinitelyPresentable.{u + 1} ((free R).obj S.toCondensed) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let E := sheafToPresheaf (coherentTopology CompHaus.{u}) (ModuleCat.{u + 1} R) ⋙
    (evaluation _ _).obj (op S) ⋙ forget (ModuleCat.{u + 1} R)
  let e : coyoneda.obj (op ((free R).obj S.toCondensed)) ≅ E :=
    NatIso.ofComponents (fun M ↦ Equiv.toIso (S.freeModuleHomEquiv (M := M)).toEquiv)
      (fun f ↦ by
        ext g
        exact S.freeModuleHomEquiv_postcomp g f)
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩

end CompHaus

namespace CondensedMod

/-- The free condensed modules on compact Hausdorff spaces form a strong generator of the category
of condensed modules. -/
theorem isStrongGenerator_free :
    (ObjectProperty.ofObj fun S : CompHaus.{u} ↦
      (free R).obj S.toCondensed).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h ↦ ?_, fun X Y i _ h ↦ ?_⟩
  · ext ⟨S⟩ x
    simpa using congrArg S.freeModuleHomEquiv (h _ ⟨S⟩ (S.freeModuleHomEquiv.symm x))
  · -- A monomorphism that is surjective on maps from free modules is bijective on sections.
    have (S : CompHausᵒᵖ) : IsIso (i.hom.app S) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨Sheaf.injective_app_of_mono i S, fun y ↦ ?_⟩
      obtain ⟨ψ, hψ : ψ ≫ i = _⟩ := h _ ⟨S.unop⟩ (S.unop.freeModuleHomEquiv.symm y)
      refine ⟨S.unop.freeModuleHomEquiv ψ, ?_⟩
      rw [← CompHaus.freeModuleHomEquiv_postcomp, hψ, AddEquiv.apply_symm_apply]
    have : IsIso ((sheafToPresheaf _ _).map i) := NatIso.isIso_of_isIso_app i.hom
    exact isIso_of_reflects_iso i (sheafToPresheaf _ _)

/-- Condensed modules form a locally `ℵ₀`-presentable category, relative to the universe of their
morphisms. -/
instance isCardinalLocallyPresentable_aleph0 :
    IsCardinalLocallyPresentable (CondensedMod.{u} R) Cardinal.aleph0.{u + 1} := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  exact ⟨_, inferInstance, isStrongGenerator_free R, by
    rintro _ ⟨S⟩
    exact CompHaus.isFinitelyPresentable_free R S⟩

/-- Condensed modules form a locally presentable category, relative to the universe of their
morphisms. -/
instance isLocallyPresentable : IsLocallyPresentable.{u + 1} (CondensedMod.{u} R) :=
  ⟨⟨Cardinal.aleph0, inferInstance, inferInstance⟩⟩

end CondensedMod
