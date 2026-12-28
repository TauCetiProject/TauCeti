/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# The categorical trace of finite comodules

Let `H` be a commutative bialgebra over a commutative ring `R`, and let `M` be a comodule over `H`
whose module is finite projective. The categorical trace of an endomorphism of `M` is its trace
`LinearMap.projectiveTrace` as an endomorphism of a finite projective module. For a free module this
is the usual trace. The categorical trace is `TauCeti.braidedTrace`, formed with any exact pairing,
so no antipode is needed. The statement is deduced from the case of modules
(`LinearMap.projectiveTrace_eq_categoricalTrace`), because the fibre functor is braided and so
preserves traces (`CategoryTheory.Functor.map_braidedTrace`).

Let `H` be a commutative Hopf algebra over a field `k`. Then the finite-dimensional comodules over
`H` form a symmetric rigid category. The categorical trace of an endomorphism is its trace as a
linear map, and the dimension of a comodule is the dimension of the vector space. Both statements
are modelled on `FGModuleCat.trace_eq_smul` and `FGModuleCat.quantumDim_eq_smul`, the case of
finite-dimensional vector spaces.

## Main results

* `TauCeti.FGComoduleCat.braidedTrace_eq_projectiveTrace_smul` and
  `TauCeti.FGComoduleCat.braidedDim_eq_projectiveTrace_smul`: the trace and the dimension over a
  commutative ring.
* `TauCeti.FGComoduleCat.trace_eq_smul` and `TauCeti.FGComoduleCat.quantumDim_eq_smul`: the trace
  and the dimension over a field.
-/

public section

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.FGComoduleCat

universe u v

section Projective

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {M : FGComoduleCat.{u, v, u} R H} [Module.Projective R M]

/-- **The categorical trace of an endomorphism of a comodule on a finite projective module is its
trace as an endomorphism of this module**, as a scalar endomorphism of the unit object. -/
theorem braidedTrace_eq_projectiveTrace_smul (Y : FGComoduleCat.{u, v, u} R H)
    [ExactPairing M Y] (f : M ⟶ M) :
    braidedTrace Y f = LinearMap.projectiveTrace R M f.hom.toLinearMap • 𝟙 (𝟙_ _) := by
  let F := moduleFiberFunctor.{u, v, u} R H
  let := F.mapExactPairing M Y
  -- The module `F.obj M` is that of `M`, by definition of the fibre functor.
  have : Module.Finite R (F.obj M) := inferInstanceAs (Module.Finite R M)
  have : Module.Projective R (F.obj M) := inferInstanceAs (Module.Projective R M)
  have h : braidedTrace (F.obj Y) (F.map f) =
      LinearMap.projectiveTrace R M f.hom.toLinearMap • 𝟙 _ := by
    ext
    rw [braidedTrace_def]
    refine (LinearMap.projectiveTrace_eq_categoricalTrace (Y := F.obj Y) (F.map f)).trans ?_
    -- The unit object of `ModuleCat R` is `R`, on which the scalar acts by multiplication.
    exact (mul_one (M := R) _).symm
  apply F.map_injective
  rw [F.map_braidedTrace Y (F.obj Y) f, h, F.map_smul, F.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]

/-- The dimension of a comodule on a finite projective module is the trace of the identity of this
module, as a scalar endomorphism of the unit object. -/
theorem braidedDim_eq_projectiveTrace_smul (Y : FGComoduleCat.{u, v, u} R H) [ExactPairing M Y] :
    braidedDim M Y = LinearMap.projectiveTrace R M LinearMap.id • 𝟙 (𝟙_ _) := by
  rw [← braidedTrace_id, braidedTrace_eq_projectiveTrace_smul, toLinearMap_id]

end Projective

section Field

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]

/-- **The categorical trace of an endomorphism of a finite-dimensional comodule is its linear
trace**, as a scalar endomorphism of the unit object. -/
@[simp]
theorem trace_eq_smul {M : FGComoduleCat.{u, v, u} k H} (f : M ⟶ M) :
    trace f = LinearMap.trace k M f.hom.toLinearMap • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  rw [trace_eq_braidedTrace, braidedTrace_eq_projectiveTrace_smul,
    LinearMap.projectiveTrace_eq_trace]

/-- The dimension of a finite-dimensional comodule is the dimension of the vector space, as a
scalar endomorphism of the unit object. -/
@[simp]
theorem quantumDim_eq_smul (M : FGComoduleCat.{u, v, u} k H) :
    quantumDim M = (finrank k M : k) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  rw [← trace_id, trace_eq_smul, toLinearMap_id, LinearMap.trace_id]

end Field

end TauCeti.FGComoduleCat
