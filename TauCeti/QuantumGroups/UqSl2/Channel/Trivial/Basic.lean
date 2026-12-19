/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Native

/-!
# Cup and cap as morphisms of the trivial representation

The invariant tensor defines a morphism from the trivial representation to L₁⁺ ⊗ L₁⁺.
The contraction defines a morphism back to the trivial representation. Their composite is
multiplication by q² + 1.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, for
  invariant tensors and duality morphisms of the fundamental representation.
* A. Virelizier, *Quantum groups*, Section 4.1, for evaluation and coevaluation as
  morphisms to and from the trivial representation. The maps here use the native
  ladder-basis cup and cap; their unnormalized composite is the scalar `q² + 1`.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The cup map sends a scalar z to z • (v₀ ⊗ v₁ − q v₁ ⊗ v₀). -/
def ladderTensorSquareCupMap :
    Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] LadderTensorSquare q where
  toFun z := trivialEquiv ℂ (UqSl2 q) z • ladderTensorSquareCup q
  map_add' z w := by simp [map_add, add_smul]
  map_smul' x z := by
    -- The counit gives the action on the scalar coefficient.
    change trivialEquiv ℂ (UqSl2 q) (x • z) • ladderTensorSquareCup q =
      x • (trivialEquiv ℂ (UqSl2 q) z • ladderTensorSquareCup q)
    rw [trivialEquiv_smul, ← counit_apply]
    rw [smul_comm x (trivialEquiv ℂ (UqSl2 q) z), smul_ladderTensorSquareCup,
      smul_smul, mul_comm]

/-- The contraction x ↦ x₀₁ − q x₁₀ defines a morphism to the trivial representation. -/
def ladderTensorSquareCapMap :
    LadderTensorSquare q →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q) where
  toFun v := (trivialEquiv ℂ (UqSl2 q)).symm (ladderTensorSquareCap q v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' x v := by
    -- The contraction and the trivial representation have the same counit action.
    change (trivialEquiv ℂ (UqSl2 q)).symm (ladderTensorSquareCap q (x • v)) =
      x • (trivialEquiv ℂ (UqSl2 q)).symm (ladderTensorSquareCap q v)
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    rw [LinearEquiv.apply_symm_apply, trivialEquiv_smul,
      LinearEquiv.apply_symm_apply, ladderTensorSquareCap_smul, counit_apply]

/-- The cup map sends z to its scalar coordinate times the invariant tensor. -/
theorem ladderTensorSquareCupMap_apply (z : Trivial ℂ (UqSl2 q)) :
    ladderTensorSquareCupMap q z = trivialEquiv ℂ (UqSl2 q) z • ladderTensorSquareCup q := (rfl)

/-- The scalar coordinate of the cap map is x₀₁ − q x₁₀. -/
@[simp] theorem trivialEquiv_ladderTensorSquareCapMap (v : LadderTensorSquare q) :
    trivialEquiv ℂ (UqSl2 q) (ladderTensorSquareCapMap q v) = ladderTensorSquareCap q v :=
  (trivialEquiv ℂ (UqSl2 q)).apply_symm_apply _

/-- The cup map is injective, including when q² + 1 = 0. -/
theorem ladderTensorSquareCupMap_injective : Function.Injective (ladderTensorSquareCupMap q) := by
  intro z w h
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  have hc := congrArg (fun v => (ladderTensorSquareBasis q).repr v (0, 1)) h
  simpa [ladderTensorSquareCupMap_apply, map_smul,
    ladderTensorSquareBasis_repr_ladderTensorSquareCup] using hc

/-- Cap composed with cup is multiplication by q² + 1. -/
@[simp] theorem ladderTensorSquareCapMap_ladderTensorSquareCupMap (z : Trivial ℂ (UqSl2 q)) :
    ladderTensorSquareCapMap q (ladderTensorSquareCupMap q z) = (q ^ 2 + 1) • z := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  rw [trivialEquiv_ladderTensorSquareCapMap, ladderTensorSquareCupMap_apply, map_smul,
    ladderTensorSquareCap_ladderTensorSquareCup, map_smul]
  simp [smul_eq_mul, mul_comm]

end TauCeti.UqSl2
