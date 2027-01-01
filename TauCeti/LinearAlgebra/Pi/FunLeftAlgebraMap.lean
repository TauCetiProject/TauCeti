/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Pi

/-!
# Precomposition of functions with extension of scalars

For a map `φ : τ → σ` and an algebra `S` over a commutative semiring `R`, the map
`LinearMap.funLeftAlgebraMap S φ : (σ → R) → (τ → S)` sends `v` to `v ∘ φ`, with coefficients
extended from `R` to `S`. It combines `LinearMap.funLeft` with the structure map of `S`.

## Main results

* `LinearMap.funLeftAlgebraMap_id`, `LinearMap.funLeftAlgebraMap_comp`: functoriality,
  contravariant in `φ` and covariant along a tower of coefficient rings.
* `LinearMap.funLeftAlgebraMap_single`: a basis vector goes to the sum of the basis vectors over
  its fibre, if the fibre is finite.
-/

public section

namespace LinearMap

variable {R : Type*} [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S] {σ τ υ : Type*}

/-- Precomposition of functions with `φ : τ → σ`, with coefficients extended from `R` to the
`R`-algebra `S`. -/
def funLeftAlgebraMap (φ : τ → σ) : (σ → R) →ₗ[R] (τ → S) :=
  (Algebra.linearMap R S).compLeft τ ∘ₗ funLeft R R φ

@[simp]
theorem funLeftAlgebraMap_apply (φ : τ → σ) (v : σ → R) (j : τ) :
    funLeftAlgebraMap S φ v j = algebraMap R S (v (φ j)) := by
  simp [funLeftAlgebraMap]

/-- The constant function with value `1` is preserved. -/
@[simp]
theorem funLeftAlgebraMap_one (φ : τ → σ) : funLeftAlgebraMap S φ (1 : σ → R) = 1 := by
  ext j
  simp

/-- The identity of the index type and of the coefficients induces the identity. -/
@[simp]
theorem funLeftAlgebraMap_id :
    funLeftAlgebraMap R (_root_.id : σ → σ) = (LinearMap.id : (σ → R) →ₗ[R] (σ → R)) := by
  ext v j
  simp

/-- Precomposition with extension of scalars composes, contravariantly in the index types and
covariantly along a tower `R → S → T` of coefficient rings. -/
theorem funLeftAlgebraMap_comp {S : Type*} [CommSemiring S] [Algebra R S] (T : Type*) [Semiring T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] (φ : τ → σ) (ψ : υ → τ) :
    (funLeftAlgebraMap T ψ).restrictScalars R ∘ₗ funLeftAlgebraMap S φ =
      funLeftAlgebraMap (R := R) T (φ ∘ ψ) := by
  ext v j
  simp [← IsScalarTower.algebraMap_apply]

/-- If the fibre of `i` is the finite set `s`, then the function supported at `i` with value `r`
goes to the sum over `j ∈ s` of the functions supported at `j` with value `r`. -/
theorem funLeftAlgebraMap_single [DecidableEq σ] [DecidableEq τ] {φ : τ → σ} {i : σ} {s : Finset τ}
    (hs : ∀ j, j ∈ s ↔ φ j = i) (r : R) :
    funLeftAlgebraMap S φ (Pi.single i r) = ∑ j ∈ s, Pi.single j (algebraMap R S r) := by
  ext j
  by_cases hj : φ j = i <;> simp [Pi.single_apply, hs, hj]

end LinearMap
