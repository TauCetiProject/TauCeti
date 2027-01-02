/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

/-!
# The two-sided operators at a simple root on the half algebra

Let `f` be Lusztig's half algebra over a field for a symmetric bicharacter `χ`, and let `i` be an
index with `χ i i = p⁻²`. Left and right multiplication by `θᵢ`, the skew derivatives `Lᵢ` and `Rᵢ`,
and the scaling `θⱼ ↦ χ i j θⱼ` make `f` a `TauCeti.TwoSidedBoson` with parameter `p`.

For a Cartan datum, Kashiwara's bicharacter `q^(-(αᵢ, αⱼ))` has `p = qᵢ`, and Lusztig's
`q^((αᵢ, αⱼ))` has `p = qᵢ⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, §1.2.13, for the skew
  derivatives.
* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3, for the relation between multiplication by `θᵢ` and the skew derivative
  on the left.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for the operators on the right as conjugates by the anti-automorphism `*`.
-/

public section

noncomputable section

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

/-- Multiplication by `θᵢ` on the two sides and the skew derivatives `Lᵢ`, `Rᵢ` satisfy
the relations of `TwoSidedBoson` with parameter `p`, when `χ i i = p⁻²`. -/
def halfTwoSidedBoson {p : K} (i : I) (hp : χ i i = p ^ (-2 : ℤ)) :
    TwoSidedBoson p (Half χ hχ) where
  mulLeft := LinearMap.mulLeft K (halfGenerator χ hχ i)
  mulRight := LinearMap.mulRight K (halfGenerator χ hχ i)
  removeLeft := (halfRemove χ hχ i).toLinearMap
  removeRight := halfRemoveRight χ hχ i
  scale := (halfScale χ hχ (χ i)).toLinearMap
  removeLeft_mulLeft x := by simp [SigmaDerivation.leibniz, hp]; abel
  removeRight_mulRight x := by simp [halfRemoveRight_mul, hp]
  removeLeft_mulRight x := by simp [SigmaDerivation.leibniz]; abel
  removeRight_mulLeft x := by simp [halfRemoveRight_mul]
  mulLeft_mulRight x := by simp [mul_assoc]
  removeLeft_removeRight x := by simp [halfRemove_halfRemoveRight]

section

variable {p : K} (i : I) (hp : χ i i = p ^ (-2 : ℤ))

@[simp] theorem halfTwoSidedBoson_mulLeft : (halfTwoSidedBoson χ hχ i hp).mulLeft =
    LinearMap.mulLeft K (halfGenerator χ hχ i) := (rfl)

@[simp] theorem halfTwoSidedBoson_mulRight : (halfTwoSidedBoson χ hχ i hp).mulRight =
    LinearMap.mulRight K (halfGenerator χ hχ i) := (rfl)

@[simp] theorem halfTwoSidedBoson_removeLeft : (halfTwoSidedBoson χ hχ i hp).removeLeft =
    (halfRemove χ hχ i).toLinearMap := (rfl)

@[simp] theorem halfTwoSidedBoson_removeRight : (halfTwoSidedBoson χ hχ i hp).removeRight =
    halfRemoveRight χ hχ i := (rfl)

@[simp] theorem halfTwoSidedBoson_scale : (halfTwoSidedBoson χ hχ i hp).scale =
    (halfScale χ hχ (χ i)).toLinearMap := (rfl)

/-- The divided powers of the left action are the left multiplications by the divided powers
`θᵢ^(n)`. -/
@[simp] theorem halfTwoSidedBoson_dividedLeft (n : ℕ) :
    (halfTwoSidedBoson χ hχ i hp).dividedLeft n =
      LinearMap.mulLeft K (quantumDividedPower p (halfGenerator χ hχ i) n) := by
  ext x
  rw [TwoSidedBoson.dividedLeft_apply, halfTwoSidedBoson_mulLeft, LinearMap.pow_mulLeft,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, quantumDividedPower_def, smul_mul_assoc]

/-- The divided powers of the right action are the right multiplications by the divided powers
`θᵢ^(n)`. -/
@[simp] theorem halfTwoSidedBoson_flip_dividedLeft (n : ℕ) :
    (halfTwoSidedBoson χ hχ i hp).flip.dividedLeft n =
      LinearMap.mulRight K (quantumDividedPower p (halfGenerator χ hχ i) n) := by
  ext x
  rw [TwoSidedBoson.dividedLeft_apply, TwoSidedBoson.flip_mulLeft, halfTwoSidedBoson_mulRight,
    LinearMap.pow_mulRight, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
    quantumDividedPower_def, mul_smul_comm]

/-- The unit of the half algebra is a primitive vector of weight `0` at every index. -/
theorem isPrimitive_halfTwoSidedBoson_one :
    (halfTwoSidedBoson χ hχ i hp).IsPrimitive 0 1 where
  removeLeft_eq_zero := by simp
  removeRight_eq_zero := by simp
  scale_eq := by simp

end

end TauCeti
