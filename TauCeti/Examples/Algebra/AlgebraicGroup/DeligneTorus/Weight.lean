/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Weight

/-!
# A weight decomposition along irrational lines

On `V = ℚ²`, the real line `ℝ · (1, √2)` of `ℝ ⊗[ℚ] V` contains no nonzero rational vector, so
it is not the scalar extension of a `ℚ`-subspace of `V`. By the rational weight criterion, a
representation of the Deligne torus on `ℝ ⊗[ℚ] ℚ²` with this line as one of its weight components
has a weight cocharacter that is not defined over `ℚ`. This file proves only this conditional
statement: it does not construct a representation of `S` with such a weight component.

## Main results

* `TauCeti.DeligneTorus.not_exists_baseChange_eq_span_singleton_sqrtTwoVector`: the line
  `ℝ · (1, √2)` is not the scalar extension of a `ℚ`-subspace of `ℚ²`.
* `TauCeti.DeligneTorus.not_exists_weightComodule_eq_of_weightComponent_eq_span`: a
  representation of `S` with this line as a weight component has a weight not defined over `ℚ`.

## TODO

* Construct the roadmap's concrete non-example: the representation `h` of `S` on `ℝ ⊗[ℚ] ℚ²`
  acting trivially on `ℝ · (1, √2)` and through the norm `z ↦ z * conj z` on `ℝ · (1, -√2)`,
  and show that its part of weight `0` is `ℝ · (1, √2)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Homomorphisms `S → GL(V)`*, p. 26.
-/

public section

open scoped LaurentPolynomial TensorProduct

namespace TauCeti.DeligneTorus

/-- The vector `(1, √2) = 1 ⊗ e₀ + √2 ⊗ e₁` of `ℝ ⊗[ℚ] ℚ²`. -/
noncomputable def sqrtTwoVector : ℝ ⊗[ℚ] (Fin 2 → ℚ) :=
  (1 : ℝ) ⊗ₜ Pi.single 0 1 + (√2 : ℝ) ⊗ₜ Pi.single 1 1

/-- The `i`-th coordinate of `ℝ ⊗[ℚ] ℚ²`, real-linearly: `a ⊗ u ↦ a * u i`. -/
private noncomputable def coord (i : Fin 2) : ℝ ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap ∘ₗ
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) i).baseChange ℝ

private theorem coord_tmul (i : Fin 2) (a : ℝ) (u : Fin 2 → ℚ) :
    coord i (a ⊗ₜ u) = a * u i := by
  simp [coord, Rat.smul_def, mul_comm]

private theorem coord_sqrtTwoVector_zero : coord 0 sqrtTwoVector = 1 := by
  simp [sqrtTwoVector, map_add, coord_tmul]

private theorem coord_sqrtTwoVector_one : coord 1 sqrtTwoVector = √2 := by
  simp [sqrtTwoVector, map_add, coord_tmul]

/-- **The line `ℝ · (1, √2)` is not defined over `ℚ`**: it is not the scalar extension of any
`ℚ`-subspace of `ℚ²`, since it contains no nonzero rational vector. -/
theorem not_exists_baseChange_eq_span_singleton_sqrtTwoVector :
    ¬ ∃ U : Submodule ℚ (Fin 2 → ℚ), U.baseChange ℝ = Submodule.span ℝ {sqrtTwoVector} := by
  rintro ⟨U, hU⟩
  -- `U` is not zero, because the line is not
  have hU0 : U ≠ ⊥ := by
    rintro rfl
    have h := Submodule.mem_span_singleton_self (R := ℝ) sqrtTwoVector
    rw [← hU, Submodule.baseChange_bot, Submodule.mem_bot] at h
    simpa [h, coord_tmul] using coord_sqrtTwoVector_zero
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  -- a nonzero rational vector `u` of `U` lies on the line: `u = t • (1, √2)`
  have hmem : (1 : ℝ) ⊗ₜ[ℚ] u ∈ Submodule.span ℝ {sqrtTwoVector} :=
    hU ▸ Submodule.tmul_mem_baseChange_of_mem 1 hu
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrArg (coord 0) ht
  have h1 := congrArg (coord 1) ht
  rw [map_smul, coord_sqrtTwoVector_zero, coord_tmul, smul_eq_mul, mul_one, one_mul] at h0
  rw [map_smul, coord_sqrtTwoVector_one, coord_tmul, smul_eq_mul, one_mul] at h1
  -- so `√2 = u₁ / u₀` would be rational
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, eq_comm, Rat.cast_eq_zero] at h0
    rw [ht0, zero_mul, eq_comm, Rat.cast_eq_zero] at h1
    exact hu0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
  exact irrational_sqrt_two ⟨u 1 / u 0, by
    rw [Rat.cast_div, ← h1, ← h0, mul_div_cancel_left₀ _ ht0]⟩

/-- **A weight along an irrational line is not defined over `ℚ`.** If a representation of the
Deligne torus on `ℝ ⊗[ℚ] ℚ²` has the line `ℝ · (1, √2)` as its part of some weight `n`, then its
weight cocharacter is not the scalar extension of a representation of `𝔾ₘ` on `ℚ²`. -/
theorem not_exists_weightComodule_eq_of_weightComponent_eq_span
    (ρ : Comodule ℝ S (ℝ ⊗[ℚ] (Fin 2 → ℚ))) {n : ℤ}
    (hn : weightComponent (ℝ ⊗[ℚ] (Fin 2 → ℚ)) n = Submodule.span ℝ {sqrtTwoVector}) :
    ¬ ∃ c : Comodule ℚ ℚ[T;T⁻¹] (Fin 2 → ℚ),
      weightComodule (ℝ ⊗[ℚ] (Fin 2 → ℚ)) = Comodule.addMonoidAlgebraBaseChange ℝ c := by
  rw [exists_weightComodule_eq_iff_forall]
  intro h
  obtain ⟨U, hU⟩ := h n
  exact not_exists_baseChange_eq_span_singleton_sqrtTwoVector ⟨U, hU.trans hn⟩

end TauCeti.DeligneTorus
