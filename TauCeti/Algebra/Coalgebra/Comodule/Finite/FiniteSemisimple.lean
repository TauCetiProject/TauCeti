/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.RingTheory.Flat.Semisimple
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive
import TauCeti.CategoryTheory.Semisimple.Split

/-!
# Finite comodules over a linearly reductive coalgebra form a semisimple category

Let `k` be a field in `Type u`. A coalgebra `C` over `k` is linearly reductive, at carrier universe
`u`, if every finite-dimensional comodule over `C` with carrier in `Type u` is completely reducible.
This file proves that this holds exactly when the abelian category `TauCeti.FGComoduleCat k C` of
these comodules is finite semisimple: every object is a finite direct sum of simple ones.

## Main results

* `TauCeti.Coalgebra.IsLinearlyReductive.isFiniteSemisimpleCategory`: over a linearly reductive
  coalgebra the category of finite-dimensional comodules is finite semisimple.
* `TauCeti.Coalgebra.isLinearlyReductive_iff_isFiniteSemisimpleCategory`: the converse holds as
  well.
-/

public section

open CategoryTheory

namespace TauCeti

namespace Coalgebra

universe u v

-- Over a field every module is flat, so `FGComoduleCat k C` is abelian for an additive monoid `C`.
attribute [local instance] Module.Flat.of_isSemisimpleRing

variable {k : Type u} [Field k] {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Over a linearly reductive coalgebra, every monomorphism of finite-dimensional comodules
splits. -/
theorem IsLinearlyReductive.splitMonoCategory (h : IsLinearlyReductive.{u, v, u} k C) :
    SplitMonoCategory (FGComoduleCat.{u, v, u} k C) :=
  ⟨fun f _ ↦ FGComoduleCat.isSplitMono_of_isCompletelyReducible h.isCompletelyReducible f⟩

/-- **Over a linearly reductive coalgebra, the category of finite-dimensional comodules is finite
semisimple**: every finite-dimensional comodule is a finite direct sum of simple ones. -/
theorem IsLinearlyReductive.isFiniteSemisimpleCategory (h : IsLinearlyReductive.{u, v, u} k C) :
    IsFiniteSemisimpleCategory (FGComoduleCat.{u, v, u} k C) :=
  have := h.splitMonoCategory
  .of_faithful (forget₂ (FGComoduleCat.{u, v, u} k C) (FGModuleCat.{u} k))

/-- **A coalgebra over a field is linearly reductive if and only if its finite-dimensional
comodules form a finite semisimple category.** -/
theorem isLinearlyReductive_iff_isFiniteSemisimpleCategory :
    IsLinearlyReductive.{u, v, u} k C ↔
      IsFiniteSemisimpleCategory (FGComoduleCat.{u, v, u} k C) := by
  refine ⟨fun h ↦ h.isFiniteSemisimpleCategory, fun _ ↦ ?_⟩
  refine isLinearlyReductive_iff_forall_nonempty_splitting.mpr fun S hS ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  have : IsSplitMono S.f := isSplitMono_of_mono S.f
  exact ⟨.ofExactOfRetraction S hS.exact (retraction S.f) (IsSplitMono.id S.f) inferInstance⟩

end Coalgebra

end TauCeti
