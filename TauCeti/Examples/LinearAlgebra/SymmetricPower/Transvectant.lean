/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Transvectant
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The normalized transvectant in small degrees

Checks of `TauCeti.LinearAlgebra.SymmetricPower.Transvectant` for a module `M` over a field `K`.

* For `d = 2`, when `2 ≠ 0` in `K`, the normalized transvectant sends `x² ⊗ y²` to `(x ∧ y)² / 3`,
  and also `y² ⊗ x²`. When `x` and `y` are linearly independent and `6` is invertible this is
  nonzero, so the map does not vanish on every quadratic form of rank one.
* Over a commutative ring in which `2 d (d + 1)` is a unit, it commutes with extension of scalars.
* In characteristic `5` the normalizing factor `2 d (d + 1)` is a unit for `d = 3`. It is zero for
  `d = 4`, so the bound `p > d + 1` is sharp there.
-/

public section

open SymmetricPower
open scoped TensorProduct
open exteriorPower (ιMulti)

namespace TauCeti.Examples

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- For `d = 2`, when `2 ≠ 0` in `K`, the normalized transvectant of `x² ⊗ y²` is `(x ∧ y)² / 3`. -/
theorem normalizedTransvectant_sq_tmul_sq (h₂ : (2 : K) ≠ 0) (x y : M) :
    normalizedTransvectant K M 0 ((⨂ₛ[K] _, x) ⊗ₜ (⨂ₛ[K] _, y)) =
      (1 / 3 : K) • (⨂ₛ[K] (_ : Fin 0), x) ⊗ₜ[K]
        (ιMulti K 2 ![x, y] ⊗ₜ[K] ιMulti K 2 ![x, y]) := by
  by_cases h₃ : (3 : K) = 0
  · rw [normalizedTransvectant_eq_zero_of_not_isUnit (by simp [h₃]), LinearMap.zero_apply, h₃,
      div_zero, zero_smul]
  have h : IsUnit (2 * ((0 : ℕ) + 2) * ((0 : ℕ) + 3) : K) := by simp [h₂, h₃]
  rw [one_div, eq_inv_smul_iff₀ h₃]
  simpa using smul_normalizedTransvectant_tprod_const_tmul_tprod_const h x y

/-- For `d = 2`, when `2 ≠ 0` in `K`, the normalized transvectant of `y² ⊗ x²` is also
`(x ∧ y)² / 3`. -/
example (h₂ : (2 : K) ≠ 0) (x y : M) :
    normalizedTransvectant K M 0 ((⨂ₛ[K] _, y) ⊗ₜ (⨂ₛ[K] _, x)) =
      (1 / 3 : K) • (⨂ₛ[K] (_ : Fin 0), y) ⊗ₜ[K]
        (ιMulti K 2 ![x, y] ⊗ₜ[K] ιMulti K 2 ![x, y]) := by
  have h : ιMulti K 2 ![y, x] ⊗ₜ[K] ιMulti K 2 ![y, x] =
      ιMulti K 2 ![x, y] ⊗ₜ[K] ιMulti K 2 ![x, y] := by
    rw [exteriorPower.ιMulti_two_swap x y, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    exact neg_neg (ιMulti K 2 ![x, y] ⊗ₜ[K] ιMulti K 2 ![x, y])
  rw [normalizedTransvectant_sq_tmul_sq h₂, h]

/-- The normalized transvectant is nonzero on `x² ⊗ y²`, whose quadratic factor has rank one, when
`x` and `y` are linearly independent and `6` is invertible, that is, `2 ≠ 0` and `3 ≠ 0` in `K`. -/
example (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) {x y : M} (hxy : LinearIndependent K ![x, y]) :
    normalizedTransvectant K M 0 ((⨂ₛ[K] _, x) ⊗ₜ (⨂ₛ[K] _, y)) ≠ 0 := by
  have hw : ιMulti K 2 ![x, y] ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff _).mpr hxy
  have h₁ : (⨂ₛ[K] (_ : Fin 0), x) ≠ 0 := fun h ↦ by
    simpa using congrArg (SymmetricAlgebra.algebraMapInv ∘ toSymmetricAlgebra K M 0) h
  rw [normalizedTransvectant_sq_tmul_sq h₂]
  exact smul_ne_zero (one_div_ne_zero h₃) (tmul_ne_zero h₁ (tmul_ne_zero hw hw))

/-- Over a commutative ring `R` in which `2 d (d + 1)` is a unit, the normalized transvectant
commutes with extension of scalars to an `R`-algebra `S`. -/
example {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
    (n : ℕ) (hn : IsUnit (2 * (n + 2) * (n + 3) : R)) (f : Sym[R]^(n + 2)N) (g : Sym[R]^2N) :
    normalizedTransvectant S (S ⊗[R] N) n
        (mapₛₗ (TensorProduct.mkSemilinear R S) f ⊗ₜ
          mapₛₗ (TensorProduct.mkSemilinear R S) g) =
      TensorProduct.map (mapₛₗ (TensorProduct.mkSemilinear R S))
        (TensorProduct.map (exteriorPower.semilinearMap 2 (TensorProduct.mkSemilinear R S))
          (exteriorPower.semilinearMap 2 (TensorProduct.mkSemilinear R S)))
        (normalizedTransvectant R N n (f ⊗ₜ g)) := by
  rw [← normalizedTransvectant_mapₛₗ hn, TensorProduct.map_tmul]

/-- In characteristic `5` the normalization is defined for `d = 3`. -/
example : IsUnit (2 * ((1 : ℕ) + 2) * ((1 : ℕ) + 3) : ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  Nat.isUnit_two_mul_add_two_mul_add_three_of_lt 5 (by norm_num)

/-- In characteristic `5` the normalizing factor vanishes for `d = 4`. -/
example : (2 * ((2 : ℕ) + 2) * ((2 : ℕ) + 3) : ZMod 5) = 0 := by decide

end TauCeti.Examples
