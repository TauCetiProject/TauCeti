/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.TensorPositivePiece
import TauCeti.Algebra.Algebra.Hom
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Half

/-!
# The bar involution on the tensor square

Let `ψ` be Lusztig's bar involution of `U = QuantizedEnvelopingAlgebra D q`, for `q ≠ 0` and an
involution `σ` of the field with `σ q = q⁻¹`. This file defines the semilinear map `ψ ⊗ ψ` of
`U ⊗ U`. It is multiplicative and an involution, and it preserves the subspaces `U ⊗ U⁺_ν`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar`: the semilinear map `ψ ⊗ ψ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_mul`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_tensorBar`: it is multiplicative and an involution.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorBar_mem_tensorPositivePiece`: it preserves
  `U ⊗ U⁺_ν`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.12 and §4.1.1.
-/

public section

open TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {σ : K →+* K} (hq : q ≠ 0) (hσ : σ q = q⁻¹)
  (hσ₂ : Function.Involutive σ)

local notation "U" => QuantizedEnvelopingAlgebra D q

variable (D) in
/-- The semilinear map `ψ ⊗ ψ` of `U ⊗ U`, where `ψ` is Lusztig's bar involution of `U`, for
`q ≠ 0` and an involution `σ` of the field with `σ q = q⁻¹`. -/
noncomputable def tensorBar : U ⊗[K] U →ₛₗ[σ] U ⊗[K] U :=
  let ψ : U →ₛₗ[σ] U := (lusztigBar D hq hσ hσ₂).toRingHom.toSemilinearMapOfAlgebra
    (lusztigBar_algebraMap D hq hσ hσ₂)
  TensorProduct.map ψ ψ

/-- `(ψ ⊗ ψ) (x ⊗ y) = ψ x ⊗ ψ y`. -/
@[simp]
theorem tensorBar_tmul (x y : U) : tensorBar D hq hσ hσ₂ (x ⊗ₜ[K] y) =
    lusztigBar D hq hσ hσ₂ x ⊗ₜ[K] lusztigBar D hq hσ hσ₂ y := by
  simp [tensorBar]

/-- `ψ ⊗ ψ` preserves `1`. -/
@[simp]
theorem tensorBar_one : tensorBar D hq hσ hσ₂ 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, tensorBar_tmul, map_one]

/-- `ψ ⊗ ψ` is multiplicative. -/
@[simp]
theorem tensorBar_mul (x y : U ⊗[K] U) :
    tensorBar D hq hσ hσ₂ (x * y) = tensorBar D hq hσ hσ₂ x * tensorBar D hq hσ hσ₂ y := by
  induction x with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' => simp

/-- `ψ ⊗ ψ` is an involution. -/
@[simp]
theorem tensorBar_tensorBar (x : U ⊗[K] U) :
    tensorBar D hq hσ hσ₂ (tensorBar D hq hσ hσ₂ x) = x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- `ψ ⊗ ψ` preserves `U ⊗ U⁺_ν`. -/
theorem tensorBar_mem_tensorPositivePiece {ν : ι →₀ ℕ} {x : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q ν) :
    tensorBar D hq hσ hσ₂ x ∈ tensorPositivePiece D q ν := by
  rw [tensorPositivePiece_eq_span] at hx ⊢
  refine Submodule.mapsTo_span ?_ hx
  rintro _ ⟨u, y, hy, rfl⟩
  rw [tensorBar_tmul, lusztigBar_positiveHalf]
  exact ⟨_, _, halfBar_mem_halfGradedPiece _ _ _ _ hy, rfl⟩

end TauCeti.QuantizedEnvelopingAlgebra
