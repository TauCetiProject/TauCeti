/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.FiberFunctor
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# The categorical trace of finite-dimensional and finite projective comodules

Let `H` be a commutative Hopf algebra over a field `k`. The finite-dimensional comodules over `H`
form a symmetric rigid category. The categorical trace of an endomorphism is its trace as a linear
map, and the dimension of a comodule is the dimension of the vector space.

Both statements are modelled on `FGModuleCat.trace_eq_smul` and `FGModuleCat.quantumDim_eq_smul`,
the case of finite-dimensional vector spaces. The first is deduced from that case, because the
forgetful functor is braided and so preserves traces (`CategoryTheory.Functor.trace_map`).

Over a commutative ring `R` the same holds for the comodules whose underlying module is finite
projective, with the trace `LinearMap.projectiveTrace` of finite projective modules. For a free
module this is the usual trace. The categorical trace is `TauCeti.braidedTrace`, formed with any
exact pairing, so no antipode is needed: `H` can be a commutative bialgebra. The proof is the same,
with the fibre functor to modules and `LinearMap.projectiveTrace_eq_categoricalTrace`.

## Main results

* `TauCeti.FGComoduleCat.trace_eq_smul` and `TauCeti.FGComoduleCat.quantumDim_eq_smul`: the trace
  and the dimension over a field.
* `TauCeti.FGComoduleCat.braidedTrace_eq_projectiveTrace_smul` and
  `TauCeti.FGComoduleCat.braidedDim_eq_projectiveTrace_smul`: the trace and the dimension of finite
  projective comodules over a commutative ring.
-/

public section

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.FGComoduleCat

universe u v

section Field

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

end Field

section Projective

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {M : (isProjective.{u, v, u} R H).FullSubcategory}

/-- **The categorical trace of an endomorphism of a finite projective comodule is its trace as an
endomorphism of a finite projective module**, as a scalar endomorphism of the unit object. -/
theorem braidedTrace_eq_projectiveTrace_smul (Y : (isProjective.{u, v, u} R H).FullSubcategory)
    [ExactPairing M Y] (f : M ⟶ M) :
    braidedTrace Y f = LinearMap.projectiveTrace R M.obj f.hom.hom.toLinearMap • 𝟙 (𝟙_ _) := by
  let F := projectiveFiberFunctor.{u, v, u} R H
  let := F.mapExactPairing M Y
  -- The module `F.obj M` is that of `M`, by definition of the fibre functor.
  have : Module.Finite R (F.obj M) := inferInstanceAs (Module.Finite R M.obj)
  have : Module.Projective R (F.obj M) := (isProjective_iff _).mp M.property
  have h : braidedTrace (F.obj Y) (F.map f) =
      LinearMap.projectiveTrace R M.obj f.hom.hom.toLinearMap • 𝟙 _ := by
    ext
    rw [braidedTrace_def]
    refine (LinearMap.projectiveTrace_eq_categoricalTrace (Y := F.obj Y) (F.map f)).trans ?_
    -- The unit object of `ModuleCat R` is `R`, on which the scalar acts by multiplication.
    exact (mul_one (M := R) _).symm
  apply F.map_injective
  rw [F.map_braidedTrace Y (F.obj Y) f, h, F.map_smul, F.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]

/-- The dimension of a finite projective comodule is the trace of the identity of its module, as a
scalar endomorphism of the unit object. -/
theorem braidedDim_eq_projectiveTrace_smul (Y : (isProjective.{u, v, u} R H).FullSubcategory)
    [ExactPairing M Y] :
    braidedDim M Y = LinearMap.projectiveTrace R M.obj LinearMap.id • 𝟙 (𝟙_ _) := by
  rw [← braidedTrace_id, braidedTrace_eq_projectiveTrace_smul,
    ObjectProperty.FullSubcategory.id_hom, toLinearMap_id]

end Projective

end TauCeti.FGComoduleCat
