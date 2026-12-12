/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Weyl.Quotient

/-!
# Checks for the Steinberg group with the Weyl relations

Milnor's models are `S_n = TauCeti.WeylSteinbergGroup (Fin n) ℤ`. Indices are counted from `0`,
and `TauCeti.WeylSteinbergGroup.toGL` acts on integer row vectors from the right.

* `(2, -1) x₀₁(1) = (2, 1)` and `(2, -1) x₁₀(1) = (1, -1)`.
* `(2, -1) w₀₁(1) = (1, 2)`, both vectors have `ℓ¹` norm `3`, and `w₀₁(1)` preserves the `ℓ¹`
  norm of every integer row vector.
* `S₂` satisfies the Weyl relation. The two-index Steinberg group does not, so `S₂` is not the
  group of the ordinary two-index presentation.
* `S₀` and `S₁` are trivial, and `S₃` is `St₃(ℤ)`.
-/

open TauCeti TauCeti.IndexedSteinbergGroup Matrix

/-- `(2, -1) x₀₁(1) = (2, 1)`. -/
example : ![2, -1] ᵥ* (WeylSteinbergGroup.toGL
    (x (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤ) : WeylSteinbergGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = ![2, 1] := by
  rw [WeylSteinbergGroup.toGL_mk_x, coe_transvectionUnit_eq_one_add_single]
  ext k
  fin_cases k <;> simp [vecMul, dotProduct, Fin.sum_univ_two, single_apply]

/-- `(2, -1) x₁₀(1) = (1, -1)`. -/
example : ![2, -1] ᵥ* (WeylSteinbergGroup.toGL
    (x (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : ℤ) : WeylSteinbergGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = ![1, -1] := by
  rw [WeylSteinbergGroup.toGL_mk_x, coe_transvectionUnit_eq_one_add_single]
  ext k
  fin_cases k <;> simp [vecMul, dotProduct, Fin.sum_univ_two, single_apply]

/-- `(2, -1) w₀₁(1) = (1, 2)`. -/
example : ![2, -1] ᵥ* (WeylSteinbergGroup.toGL
    (w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ) : WeylSteinbergGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = ![1, 2] := by
  rw [WeylSteinbergGroup.toGL_mk, toGL_w, Units.val_mul, permutationGL_coe, diagGL_coe,
    ← vecMul_vecMul, vecMul_permMatrix]
  ext k
  fin_cases k <;> simp [vecMul_diagonal, Pi.mulSingle_apply]

/-- The vectors `(2, -1)` and `(1, 2)` both have `ℓ¹` norm `3`. -/
example : ∑ k, |(![2, -1] : Fin 2 → ℤ) k| = 3 ∧ ∑ k, |(![1, 2] : Fin 2 → ℤ) k| = 3 := by
  norm_num [Fin.sum_univ_two]

/-- `w₀₁(1)` lies in `W₂(ℤ)`, so it preserves the `ℓ¹` norm of every integer row vector. -/
example (v : Fin 2 → ℤ) : ∑ k, |(v ᵥ* (WeylSteinbergGroup.toGL
    (w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ) : WeylSteinbergGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ)) k| = ∑ k, |v k| := by
  refine WeylSteinbergGroup.sum_abs_vecMul_toGL ?_ v
  rw [WeylSteinbergGroup.monomialSubgroup_int]
  exact Subgroup.subset_closure ⟨0, 1, zero_ne_one, rfl⟩

/-- `S₂` satisfies the Weyl relation `w₀₁(1) x₁₀(a) w₀₁(1)⁻¹ = x₀₁(-a)`. -/
example (a : ℤ) :
    (w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ) : WeylSteinbergGroup (Fin 2) ℤ) *
        (x (one_ne_zero : (1 : Fin 2) ≠ 0) a : WeylSteinbergGroup (Fin 2) ℤ) *
        (w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ) : WeylSteinbergGroup (Fin 2) ℤ)⁻¹ =
      (x (zero_ne_one : (0 : Fin 2) ≠ 1) (-a) : WeylSteinbergGroup (Fin 2) ℤ) := by
  simpa using WeylSteinbergGroup.mk_w_mul_x_mul_inv_ji (zero_ne_one : (0 : Fin 2) ≠ 1) 1 a

/-- The Weyl relation fails in the two-index Steinberg group `St_{Fin 2}(ℤ)`. The homomorphism
to `Multiplicative ℤ` that keeps the coefficient of `x₀₁` and kills `x₁₀` sends the left side to
`1` and `x₀₁(-1)` to `-1`. So `S₂` is a proper quotient of `St_{Fin 2}(ℤ)`. -/
example : w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ) * x (one_ne_zero : (1 : Fin 2) ≠ 0) 1 *
      (w (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤˣ))⁻¹ ≠
    x (zero_ne_one : (0 : Fin 2) ≠ 1) (-1 : ℤ) := by
  let f : IndexedSteinbergGroup (Fin 2) ℤ →* Multiplicative ℤ :=
    lift (fun i _ _ a ↦ if i = 0 then Multiplicative.ofAdd a else 1)
      (fun i _ _ a b ↦ by split_ifs <;> simp [ofAdd_add])
      (fun _ _ _ _ _ _ _ _ _ _ ↦ Commute.all _ _)
      (fun i j k hij hjk hik _ _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
  intro h
  have := congrArg f h
  simp [f, w_def, lift_x] at this

/-- `S₀` and `S₁` are trivial. -/
example : Subsingleton (WeylSteinbergGroup (Fin 0) ℤ) ∧
    Subsingleton (WeylSteinbergGroup (Fin 1) ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- `S₃` is `St₃(ℤ)`: with three indices the quotient map is bijective. -/
example : Function.Bijective (QuotientGroup.mk' (weylNormalClosure (Fin 3) ℤ)) :=
  WeylSteinbergGroup.mk'_bijective (by simp [ENat.card_eq_coe_fintype_card])
