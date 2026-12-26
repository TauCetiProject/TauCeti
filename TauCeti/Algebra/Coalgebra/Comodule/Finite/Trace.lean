/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# The categorical trace of finite-dimensional comodules

Let `H` be a commutative Hopf algebra over a field `k`. The finite-dimensional comodules over `H`
form a symmetric rigid category. The categorical trace of an endomorphism is its trace as a linear
map, and the dimension of a comodule is the dimension of the vector space.

Both statements are modelled on `FGModuleCat.trace_eq_smul` and `FGModuleCat.quantumDim_eq_smul`,
the case of finite-dimensional vector spaces. The first is deduced from that case, because the
forgetful functor is braided and so preserves traces (`CategoryTheory.Functor.trace_map`).
-/

public section

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.FGComoduleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]

/-- **The categorical trace of an endomorphism of a finite-dimensional comodule is its linear
trace**, as a scalar endomorphism of the unit object. -/
@[simp]
theorem trace_eq_smul {M : FGComoduleCat.{u, v, u} k H} (f : M ⟶ M) :
    trace f = LinearMap.trace k M f.hom.toLinearMap • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  let F := forget₂ (FGComoduleCat.{u, v, u} k H) (FGModuleCat.{u} k)
  -- The linear map underlying `F.map f` is that of `f`, by definition of the forgetful functor.
  have hf : LinearMap.trace k (F.obj M) (F.map f).hom.hom = LinearMap.trace k M f.hom.toLinearMap :=
    rfl
  -- `F` is faithful and its unit comparison is an isomorphism, so the two sides can be compared
  -- after applying `F`, where the left side is the trace of `F.map f`.
  refine F.map_injective ((cancel_epi (ε F)).mp ((cancel_mono (η F)).mp ?_))
  rw [Category.assoc, Category.assoc, ← F.trace_map, FGModuleCat.trace_eq_smul, hf, F.map_smul,
    F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

/-- The dimension of a finite-dimensional comodule is the dimension of the vector space, as a
scalar endomorphism of the unit object. -/
@[simp]
theorem quantumDim_eq_smul (M : FGComoduleCat.{u, v, u} k H) :
    quantumDim M = (finrank k M : k) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  rw [← trace_id, trace_eq_smul, toLinearMap_id, LinearMap.trace_id]

end TauCeti.FGComoduleCat
