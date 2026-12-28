/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Injective
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic

/-!
# Cohomology of tensor products with injective comodules

Over a field, tensoring with an injective comodule gives a comodule with vanishing
positive-degree Hochschild cohomology.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u₂ v₂ w₂

namespace TauCeti

namespace Comodule.Cohomology

/-- The tensor product of a comodule with an injective comodule has no Hochschild cohomology in
positive degree. -/
theorem isZero_cohomology_succ_tensor_of_injective {k : Type u₂} [Field k]
    {C : Type v₂} [CommSemiring C] [HopfAlgebra k C]
    (M V : ComoduleCat.{u₂, v₂, max v₂ w₂} k C) [Injective V] (n : ℕ) :
    letI := Comodule.tensor k C M V
    IsZero (cohomology.{u₂, v₂, max v₂ w₂} k C (ComoduleCat.of k C (M ⊗[k] V)) (n + 1)) :=
  letI := Comodule.tensor k C M V
  haveI := ComoduleCat.injective_tensor.{u₂, v₂, w₂} M V
  isZero_cohomology_succ_of_injective.{u₂, v₂, w₂} k C _ n

end Comodule.Cohomology

end TauCeti
