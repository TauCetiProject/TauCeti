/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.LinearAlgebra.Trace.Coevaluation

/-!
# The categorical trace of finite-dimensional comodules

Let `H` be a commutative Hopf algebra over a field `k`. The finite-dimensional comodules over `H`
form a symmetric rigid category. The categorical trace of an endomorphism is its trace as a linear
map, and the dimension of a comodule is the dimension of the vector space.
-/

public section

open CategoryTheory MonoidalCategory Module

namespace TauCeti.FGComoduleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]

/-- **The categorical trace of an endomorphism of a finite-dimensional comodule is its linear
trace**, as a scalar endomorphism of the unit object. -/
@[simp]
theorem trace_eq_smul {M : FGComoduleCat.{u, v, u} k H} (f : M ⟶ M) :
    trace f = LinearMap.trace k M f.hom.toLinearMap • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  have hη : (η_ M Mᘁ).hom.toLinearMap = coevaluation k M := dualCoevaluation_toLinearMap k H M
  have hε : (ε_ M Mᘁ).hom.toLinearMap = contractLeft k M := dualEvaluation_toLinearMap k H M
  have hβ : (β_ M Mᘁ).hom.hom.toLinearMap =
      (TensorProduct.comm k M (Dual k M)).toLinearMap :=
    TensorProduct.ext' fun m φ ↦ braiding_hom_apply m φ
  have hf : (f ▷ Mᘁ).hom.toLinearMap = f.hom.toLinearMap.rTensor (Dual k M) :=
    TensorProduct.ext' fun m φ ↦ tensorHom_tmul f (𝟙 _) m φ
  refine hom_ext_toLinearMap (LinearMap.ext_ring ?_)
  rw [trace_eq_braiding, LinearMap.trace_eq_contractLeft_comm_rTensor_coevaluation]
  simp only [toLinearMap_comp, hη, hε, hβ, hf]
  exact (mul_one _).symm

/-- The dimension of a finite-dimensional comodule is the dimension of the vector space, as a
scalar endomorphism of the unit object. -/
@[simp]
theorem quantumDim_eq_smul (M : FGComoduleCat.{u, v, u} k H) :
    quantumDim M = (finrank k M : k) • 𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k H)) := by
  rw [← trace_id, trace_eq_smul, toLinearMap_id, LinearMap.trace_id]

end TauCeti.FGComoduleCat
