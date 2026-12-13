/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Intertwining.Tprod
public import TauCeti.RepresentationTheory.LinearCharacter.Intertwining

/-!
# Equivariant functionals on two lines of the circle group

Let the circle group `U(1)` act on `ℂ` with weight `1` (by `z ↦ z x`) and with weight `-1` (by
`z ↦ z⁻¹ x`). This file computes three instances of the model space `Hom_{U(1)}(χ₁ ⊗ χ₂, ν)` of
equivariant functionals on a tensor product of two lines:

* for the weights `1` and `-1` and the trivial target, the invariant functionals on the tensor
  product form a line;
* for the weights `1` and `1` and the trivial target, there is no nonzero invariant functional:
  `z = i` acts by `-1` on the tensor product and by `1` on the target;
* for the weights `1` and `0` and the target of weight `1`, the functional `x ⊗ y ↦ x y` takes
  the value `i` on the translate `i ⊗ 1` of `1 ⊗ 1`: the equivariance multiplies by `ν(i) = i`,
  not by its inverse `-i`.

The first two illustrate the criterion `χ₁ χ₂ = ψ` of
`Representation.finrank_intertwiningMap_ofLinearCharacter_tprod`.
-/

public section

open Module Representation TensorProduct

namespace TauCeti.Examples.CircleWeights

/-- The point `i` of the circle group. -/
private def circleI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

@[simp]
private theorem coe_circleI : (circleI : ℂ) = Complex.I :=
  (rfl)

/-- **Weights `1` and `-1` pair invariantly**: the invariant functionals on the tensor product of
the lines of weight `1` and `-1` of the circle group form a line. -/
theorem finrank_intertwiningMap_toUnits_tprod_toUnits_inv :
    finrank ℂ (IntertwiningMap
      ((ofLinearCharacter Circle.toUnits).tprod (ofLinearCharacter Circle.toUnits⁻¹))
      (ofLinearCharacter 1)) = 1 := by
  classical
  rw [finrank_intertwiningMap_ofLinearCharacter_tprod, ite_eq_left_iff]
  exact fun h ↦ (h (MonoidHom.ext fun z ↦ by simp)).elim

/-- **Weights `1` and `1` do not pair invariantly**: the only invariant functional on the tensor
product of two lines of weight `1` of the circle group is zero, since `i` acts on it by `-1`. -/
theorem finrank_intertwiningMap_toUnits_tprod_toUnits :
    finrank ℂ (IntertwiningMap
      ((ofLinearCharacter Circle.toUnits).tprod (ofLinearCharacter Circle.toUnits))
      (ofLinearCharacter 1)) = 0 := by
  classical
  rw [finrank_intertwiningMap_ofLinearCharacter_tprod, ite_eq_right_iff]
  intro h
  exfalso
  have hI := congrArg (fun χ : Circle →* ℂˣ ↦ ((χ circleI : ℂˣ) : ℂ)) h
  norm_num at hI

/-- **The equivariance multiplies by `ν`, not by its inverse.** For the line of weight `1`
tensored with the trivial line, mapping to the line of weight `1`, the functional
`x ⊗ y ↦ x y` takes the value `i` on `i ⊗ 1`, the translate of `1 ⊗ 1` by `i`. -/
theorem symm_one_apply_I_tmul_one :
    (intertwiningMapOfLinearCharacterTprodEquivOfMulEq
        (mul_one (Circle.toUnits : Circle →* ℂˣ))).symm 1 (Complex.I ⊗ₜ 1) = Complex.I := by
  simp

/-- The translate of `1 ⊗ 1` by `i` is `i ⊗ 1`, and an intertwining map multiplies its value
at `1 ⊗ 1` by `ν(i) = i`. -/
theorem apply_I_tmul_one (f : IntertwiningMap
      ((ofLinearCharacter Circle.toUnits).tprod (ofLinearCharacter (1 : Circle →* ℂˣ)))
      (ofLinearCharacter Circle.toUnits)) :
    f (Complex.I ⊗ₜ 1) = Complex.I * f (1 ⊗ₜ 1) := by
  simpa using f.isIntertwining_tmul circleI 1 1

end TauCeti.Examples.CircleWeights
