/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Category.Basic
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic

/-!
# The category of ordinary modules of a vertex operator algebra

The ordinary modules of a vertex operator algebra `A` over a field `K` form a full
subcategory `A.OrdinaryModuleCat` of the `K`-linear category of weak modules. Its morphisms are
all the mode-preserving linear maps: they commute with `L(0)`, so they preserve weights without
a separate condition.

For each weight `α`, taking the weight space `M_α` is a `K`-linear functor to vector spaces. On
ordinary modules its values are finite-dimensional, and as `α` varies these functors jointly
detect equality of morphisms and isomorphisms.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModuleCat.weightSpaceFunctor`: the functor `M ↦ M_α`.
* `TauCeti.VertexOperatorAlgebraAxioms.OrdinaryModuleCat`: the category of ordinary modules.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.OrdinaryModuleCat.hom_ext_weightSpace`: morphisms that
  agree on all weight spaces are equal.
* `TauCeti.VertexOperatorAlgebraAxioms.OrdinaryModuleCat.isIso_iff_forall_weightSpace`: a
  morphism is an isomorphism exactly when it is one on every weight space.

## References

* `FusionImpliesPivotal/OrdinaryCategory.lean` in the `fusion-implies-pivotal` Lean project,
  which this construction of the `K`-linear ordinary-module category and its weight-space
  functors follows, adapted here to Tau Ceti's native weak-module category and `L(0)`-eigenspace
  formulation.
-/

public section

noncomputable section

open CategoryTheory

universe w u v

variable {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

namespace TauCeti

namespace FormalVertexAxioms.WeakModuleCat

variable (A : VertexOperatorAlgebraAxioms K V) (α : K)

/-- The functor taking a weak module of a vertex operator algebra to its weight space of
weight `α`. -/
-- The body is exposed because the statement of `weightSpaceFunctor_map` needs it: the two sides
-- have the same type only after unfolding the action of the functor on objects.
@[expose]
def weightSpaceFunctor : A.WeakModuleCat ⥤ ModuleCat.{w} K where
  obj M := ModuleCat.of K (M.weakModule.weightSpace α)
  map f := ModuleCat.ofHom (f.hom.weightSpaceMap α)

/-- The weight-space functor sends a weak module to its weight space. -/
@[simp]
theorem weightSpaceFunctor_obj (M : WeakModuleCat.{w} A.toFormalVertexAxioms) :
    (weightSpaceFunctor A α).obj M = ModuleCat.of K (M.weakModule.weightSpace α) := (rfl)

/-- The weight-space functor sends a morphism to its restriction to weight spaces. -/
@[simp]
theorem weightSpaceFunctor_map {M N : WeakModuleCat.{w} A.toFormalVertexAxioms} (f : M ⟶ N) :
    (weightSpaceFunctor A α).map f = ModuleCat.ofHom (f.hom.weightSpaceMap α) := (rfl)

instance : (weightSpaceFunctor.{w} A α).Additive where

instance : (weightSpaceFunctor.{w} A α).Linear K where

end FormalVertexAxioms.WeakModuleCat

namespace VertexOperatorAlgebraAxioms

open FormalVertexAxioms

variable (A : VertexOperatorAlgebraAxioms K V)

/-- The property of being an ordinary module, on the category of weak modules. -/
def isOrdinary : ObjectProperty (WeakModuleCat.{w} A.toFormalVertexAxioms) :=
  fun M ↦ M.weakModule.IsOrdinary

/-- A bundled weak module satisfies `isOrdinary` exactly when it is an ordinary module. -/
@[simp]
theorem isOrdinary_iff (M : WeakModuleCat.{w} A.toFormalVertexAxioms) :
    A.isOrdinary M ↔ M.weakModule.IsOrdinary := Iff.rfl

/-- The category of ordinary modules of a vertex operator algebra, with all-mode morphisms. -/
abbrev OrdinaryModuleCat := (isOrdinary.{w} A).FullSubcategory

namespace OrdinaryModuleCat

variable {A} {M N : OrdinaryModuleCat.{w} A}

/-- The weight spaces of an ordinary module are finite-dimensional. -/
instance (α : K) :
    Module.Finite K (((isOrdinary A).ι ⋙ WeakModuleCat.weightSpaceFunctor A α).obj M) := by
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj, WeakModuleCat.weightSpaceFunctor_obj]
  exact ((A.isOrdinary_iff M.obj).mp M.property).finiteDimensional_weightSpace α

/-- Morphisms of ordinary modules that agree on all weight spaces are equal. -/
theorem hom_ext_weightSpace {f g : M ⟶ N}
    (h : ∀ α, (WeakModuleCat.weightSpaceFunctor A α).map f.hom =
      (WeakModuleCat.weightSpaceFunctor A α).map g.hom) : f = g := by
  ext1
  ext1
  refine WeakModule.Hom.ext_weightSpaceMap
    ((A.isOrdinary_iff M.obj).mp M.property).iSup_weightSpace_eq_top
    fun α ↦ ?_
  have hα : ModuleCat.ofHom (f.hom.hom.weightSpaceMap α) =
      ModuleCat.ofHom (g.hom.hom.weightSpaceMap α) := by
    rw [← WeakModuleCat.weightSpaceFunctor_map, ← WeakModuleCat.weightSpaceFunctor_map, h α]
  simpa only [ModuleCat.hom_ofHom] using congrArg ModuleCat.Hom.hom hα

/-- A morphism of ordinary modules is an isomorphism exactly when it induces an isomorphism on
every weight space. -/
theorem isIso_iff_forall_weightSpace (f : M ⟶ N) :
    IsIso f ↔ ∀ α, IsIso ((WeakModuleCat.weightSpaceFunctor A α).map f.hom) := by
  rw [← ObjectProperty.isIso_hom_iff, ConcreteCategory.isIso_iff_bijective,
    f.hom.hom.bijective_iff_forall_weightSpaceMap
      ((A.isOrdinary_iff M.obj).mp M.property).iSup_weightSpace_eq_top
      ((A.isOrdinary_iff N.obj).mp N.property).iSup_weightSpace_eq_top]
  refine forall_congr' fun α ↦ ?_
  rw [WeakModuleCat.weightSpaceFunctor_map]
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (f.hom.hom.weightSpaceMap α))).symm

end OrdinaryModuleCat

end VertexOperatorAlgebraAxioms

end TauCeti
