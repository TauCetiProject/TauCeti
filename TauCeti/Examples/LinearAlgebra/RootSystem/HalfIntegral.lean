/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HalfIntegral.TestNode

/-!
# Half-integral points detected only by the test weights: examples

`RootPairing.Base.map_eq_zero_of_forall_isTestNode_halfIntegral` detects zero among the generic
half-integral points `ν` of a root system by their values at the test weights. The points of the
first examples are nonzero and show which test weights are needed. Each is half of the fundamental
coweight of a node at which the highest root has coefficient `1`, so every positive root takes the
value `0` or `1/2` there, and each is carried to its negative by the Weyl group.

A point is recorded by the integers `aᵢ = 4 ν(ϖᵢ)`, so `ν` is half-integral at `ϖᵢ` exactly when
`aᵢ` is even. Four times its values at the simple roots are the entries of `A *ᵥ a`, for `A` the
Cartan matrix; in the first examples one of them is `2`, for the value `1/2`, and the others vanish.

* **`A₁`.** The point takes the value `1/4` at the standard weight.
* **`B₃`.** The point is half-integral at the vector weight and takes the value `1/4` at the spin
  weight, so the vector representation of `SO₇` does not detect it.
* **`D₄`.** One point is half-integral at the vector weight, of index `3`, and takes the value `1/4`
  at the half-spin weight of index `0`. For another the two weights change roles. So both test
  weights are needed.
* **`E₇`.** The point takes the value `3/4` at the test weight.

A last example, in type `A₂`, shows that the condition on the positive roots cannot be dropped. The
point takes the value `1/2` at both simple roots and at both fundamental weights, and the value `1`
at the highest root. It is dominant, half-integral on the weight lattice, fixed by the flip of the
diagram, and carried to its negative by the longest element of the Weyl group, but it is not zero.
-/

public section

namespace TauCeti.Examples

open Matrix DynkinType

/-- In type `A₁` the point with value `1/2` at the simple root has value `1/4` at the test
weight. -/
theorem cartanMatrix_mulVec_and_isTestNode_A_one :
    (A 1).cartanMatrix *ᵥ ![1] = ![2] ∧ (A 1).IsTestNode (0 : Fin 1) :=
  ⟨by
    rw [cartanMatrix_A]
    exact (by decide : CartanMatrix.A 1 *ᵥ ![1] = ![2]), by simp⟩

/-- In type `B₃` a nonzero point is half-integral at the vector weight, which is not a test weight,
and has value `1/4` at the spin weight, which is. -/
theorem cartanMatrix_mulVec_and_not_isTestNode_and_isTestNode_B_three :
    (B 3).cartanMatrix *ᵥ ![2, 2, 1] = ![2, 0, 0] ∧
      ¬ (B 3).IsTestNode (0 : Fin 3) ∧ (B 3).IsTestNode (2 : Fin 3) :=
  ⟨by
    rw [cartanMatrix_B]
    exact (by decide : CartanMatrix.B 3 *ᵥ ![2, 2, 1] = ![2, 0, 0]), by simp, by simp⟩

/-- In type `D₄` a nonzero point is half-integral at the vector weight, of index `3`, and has value
`1/4` at the half-spin weight of index `0`; both are test weights. -/
theorem cartanMatrix_mulVec_and_isTestNode_D_four_vector :
    (D 4).cartanMatrix *ᵥ ![1, 1, 2, 2] = ![0, 0, 0, 2] ∧
      (D 4).IsTestNode (0 : Fin 4) ∧ (D 4).IsTestNode (3 : Fin 4) :=
  ⟨by
    rw [cartanMatrix_D]
    exact (by decide : CartanMatrix.D 4 *ᵥ ![1, 1, 2, 2] = ![0, 0, 0, 2]), by simp, by simp⟩

/-- In type `D₄` a nonzero point is half-integral at the half-spin weight of index `0` and has value
`1/4` at the vector weight, of index `3`; both are test weights. -/
theorem cartanMatrix_mulVec_and_isTestNode_D_four_halfSpin :
    (D 4).cartanMatrix *ᵥ ![2, 1, 2, 1] = ![2, 0, 0, 0] ∧
      (D 4).IsTestNode (0 : Fin 4) ∧ (D 4).IsTestNode (3 : Fin 4) :=
  ⟨by
    rw [cartanMatrix_D]
    exact (by decide : CartanMatrix.D 4 *ᵥ ![2, 1, 2, 1] = ![2, 0, 0, 0]), by simp, by simp⟩

/-- In type `E₇` a nonzero point has value `3/4` at the test weight. -/
theorem cartanMatrix_mulVec_and_isTestNode_E7 :
    E7.cartanMatrix *ᵥ ![2, 3, 4, 6, 5, 4, 3] = ![0, 0, 0, 0, 0, 0, 2] ∧
      E7.IsTestNode (6 : Fin 7) :=
  ⟨by
    rw [cartanMatrix_E7]
    exact (by decide :
      CartanMatrix.E 7 *ᵥ ![2, 3, 4, 6, 5, 4, 3] = ![0, 0, 0, 0, 0, 0, 2]), by simp⟩

/-- In type `A₂` a nonzero point has value `1/2` at both fundamental weights and at both simple
roots, so it has value `1` at the highest root, which is their sum. -/
theorem cartanMatrix_mulVec_A_two : (A 2).cartanMatrix *ᵥ ![2, 2] = ![2, 2] := by
  rw [cartanMatrix_A]
  exact (by decide : CartanMatrix.A 2 *ᵥ ![2, 2] = ![2, 2])

end TauCeti.Examples
