/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Rigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
import TauCeti.LinearAlgebra.Trace.Coevaluation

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
exact pairing.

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

open scoped TensorProduct

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [HopfAlgebra R H]
  {M : (isProjective.{u, v, u} R H).FullSubcategory}

/-- The braiding of a finite projective comodule with its dual is the swap of the two factors. -/
private theorem braiding_projectiveDual_apply (t : M.obj ⊗[R] Dual R M.obj) :
    (β_ M (projectiveDual M)).hom.hom.hom.toLinearMap t =
      TensorProduct.comm R M.obj (Dual R M.obj) t :=
  -- The braiding of the full subcategory is that of the ambient category, by definition.
  LinearMap.congr_fun (TensorProduct.ext' (R := R)
    (g := (β_ M (projectiveDual M)).hom.hom.hom.toLinearMap)
    (h := (TensorProduct.comm R M.obj (Dual R M.obj)).toLinearMap)
    fun m φ ↦ braiding_hom_apply (M := M.obj) (N := dual R H M.obj) m φ) t

/-- **The categorical trace of an endomorphism of a finite projective comodule is its trace as an
endomorphism of a finite projective module**, as a scalar endomorphism of the unit object. -/
theorem braidedTrace_eq_projectiveTrace_smul (Y : (isProjective.{u, v, u} R H).FullSubcategory)
    [ExactPairing M Y] (f : M ⟶ M) :
    braidedTrace Y f = LinearMap.projectiveTrace R M.obj f.hom.hom.toLinearMap • 𝟙 (𝟙_ _) := by
  rw [braidedTrace_eq_of_exactPairing Y (projectiveDual M), braidedTrace_def]
  refine isProjective_hom_ext (LinearMap.ext_ring ?_)
  -- Both sides are now the closed loop of the canonical tensor of `M ⊗ M*`.
  have h1 : (dualCoevaluation R H M.obj).hom.toLinearMap 1 = coevaluationTensor R M.obj :=
    (dualCoevaluation_apply R H M.obj 1).trans (one_smul R _)
  have h2 : (f.hom ▷ dual R H M.obj).hom.toLinearMap (coevaluationTensor R M.obj) =
      f.hom.hom.toLinearMap.rTensor (Dual R M.obj) (coevaluationTensor R M.obj) :=
    LinearMap.congr_fun (whiskerRight_toLinearMap f.hom) _
  simp only [ObjectProperty.FullSubcategory.comp_hom, evaluation_projectiveDual_hom,
    coevaluation_projectiveDual_hom, ObjectProperty.whiskerRight_def, ObjectProperty.homMk_hom,
    ComoduleCat.toLinearMap_comp, LinearMap.comp_apply]
  rw [h1, h2, braiding_projectiveDual_apply, dualEvaluation_toLinearMap,
    LinearMap.projectiveTrace_eq_contractLeft_comm_rTensor_coevaluationTensor]
  -- The module of the unit object is `R`, on which the scalar acts by multiplication.
  exact (mul_one (M := R) _).symm

/-- The dimension of a finite projective comodule is the trace of the identity of its module, as a
scalar endomorphism of the unit object. -/
theorem braidedDim_eq_projectiveTrace_smul (Y : (isProjective.{u, v, u} R H).FullSubcategory)
    [ExactPairing M Y] :
    braidedDim M Y = LinearMap.projectiveTrace R M.obj LinearMap.id • 𝟙 (𝟙_ _) := by
  rw [← braidedTrace_id, braidedTrace_eq_projectiveTrace_smul,
    ObjectProperty.FullSubcategory.id_hom, toLinearMap_id]

end Projective

end TauCeti.FGComoduleCat
