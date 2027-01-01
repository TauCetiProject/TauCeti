/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DualizingComplex

import TauCeti.Algebra.Module.Injective.DivisionRing

/-!
# Tests for dualizing complexes

A field `k` placed in degree `0` is a dualizing complex for `k`, and so is each of its shifts.
The biduality map `k ⟶ RHom(RHom(k, ω), ω)` is an isomorphism for every dualizing complex `ω`.
-/

open CategoryTheory DerivedCategory

namespace TauCeti

universe v u

variable (k : Type u) [Field k] [HasDerivedCategory.{v} (ModuleCat.{u} k)]

/-- `k[0]` is a dualizing complex over a field `k`. -/
example : DualizingComplex k ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) :=
  dualizingComplex_singleFunctor_obj_self k

/-- Every shift `k[n]` is a dualizing complex over a field `k`. -/
example (n : ℤ) :
    DualizingComplex k (((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k))⟦n⟧) := by
  simpa using dualizingComplex_singleFunctor_obj_self k

/-- The endomorphisms of `k[0]` are the scalars. -/
example : Function.Bijective fun a : k ↦
    a • 𝟙 ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) :=
  (dualizingComplex_singleFunctor_obj_self k).bijective_smul_id

/-- For a dualizing complex `ω` over a field `k`, biduality holds at `k[0]`. -/
example (ω : DerivedCategory (ModuleCat.{u} k)) (h : DualizingComplex k ω) :
    IsIso ((derivedBidual k ω).app ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k))) :=
  h.isIso_derivedBidual_app_singleFunctor

/-- Biduality holds at `k[0]` for the dualizing complex `k[0]` itself. -/
example : IsIso ((derivedBidual k ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k))).app
    ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k))) :=
  (dualizingComplex_singleFunctor_obj_self k).isIso_derivedBidual_app_singleFunctor

end TauCeti
