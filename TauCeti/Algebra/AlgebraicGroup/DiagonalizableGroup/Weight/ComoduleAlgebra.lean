/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.WeightSpace

/-!
# Weights multiply in a comodule algebra

Let `π : H → R[M]` be a homomorphism of bialgebras, presenting a homomorphism `D(M) → G`, and let
`A` be a comodule algebra over `H`, for example `H` itself, the functions on `G`. The weights of
`D(M)` on `A` multiply. For `H = R[M]` this is `TauCeti.ComoduleAlgebra.mul_mem_weightSpace`.

## Main results

* `TauCeti.DiagonalizableGroup.one_mem_weightSpace`: the unit has weight `1`.
* `TauCeti.DiagonalizableGroup.one_mem_weightSpace_of_comp_eq_one`: the unit has weight `p (j z)` if
  `p ∘ j = 1`.
* `TauCeti.DiagonalizableGroup.mul_mem_weightSpace`: the product of elements of weights `m` and `n`
  has weight `m * n`.
-/

public section

namespace TauCeti.DiagonalizableGroup

variable {R H M A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Monoid M] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A] (π : H →ₐc[R] MonoidAlgebra R M)

/-- The unit of a comodule algebra has weight `1`. -/
theorem one_mem_weightSpace : (1 : A) ∈ weightSpace A π.toCoalgHom 1 := by
  simp [ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]

/-- The unit of a comodule algebra has weight `p (j z)` if `p ∘ j = 1`. -/
theorem one_mem_weightSpace_of_comp_eq_one {Y Z : Type*} [Monoid Y] [Monoid Z] {p : Y →* M}
    {j : Z →* Y} (hj : p.comp j = 1) (z : Z) : (1 : A) ∈ weightSpace A π.toCoalgHom (p (j z)) := by
  rw [← MonoidHom.comp_apply, hj]
  exact one_mem_weightSpace π

variable {π} in
/-- **Weights multiply in a comodule algebra**: for a homomorphism `D(M) → G`, the product of a
function of weight `m` and a function of weight `n` has weight `m * n`. -/
theorem mul_mem_weightSpace {m n : M} {a b : A} (ha : a ∈ weightSpace A π.toCoalgHom m)
    (hb : b ∈ weightSpace A π.toCoalgHom n) : a * b ∈ weightSpace A π.toCoalgHom (m * n) := by
  let := ComoduleAlgebra.Corestrict (A := A) π
  rw [weightSpace_eq_comoduleWeightSpace, ← ComoduleAlgebra.toComodule_corestrict] at ha hb ⊢
  exact ComoduleAlgebra.mul_mem_weightSpace ha hb

end TauCeti.DiagonalizableGroup
