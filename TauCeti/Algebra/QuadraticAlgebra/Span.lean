/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Spanning families of a quadratic algebra

A family of elements of a quadratic algebra over a nontrivial commutative semiring that spans it
cannot have all imaginary coordinates vanishing.

Over `ℚ`, if `τ` has nonzero imaginary part and satisfies a primitive integral relation
`a τ² = b τ + e`, then an element `x = m + n τ` with `x τ ∈ ℤ + ℤ τ` lies in `ℤ + ℤ (a τ)`
(`QuadraticAlgebra.exists_int_eq_add_mul_of_mul_eq_add_mul`).
-/

public section

namespace QuadraticAlgebra

/-- A family of elements of a quadratic algebra over a nontrivial commutative semiring whose span
is everything has an element with nonvanishing imaginary coordinate. -/
theorem exists_im_ne_zero_of_span_range_eq_top {R ι : Type*} [CommSemiring R] [Nontrivial R]
    {c d : R} (a : ι → QuadraticAlgebra R c d)
    (hspan : Submodule.span R (Set.range a) = ⊤) : ∃ i, (a i).im ≠ 0 := by
  by_contra! hzero
  have h0 : imₗ c d = (0 : QuadraticAlgebra R c d →ₗ[R] R) :=
    LinearMap.ext_on_range hspan hzero
  simpa using congrArg (fun f : QuadraticAlgebra R c d →ₗ[R] R ↦ f omega) h0

/-- If `τ` has nonzero imaginary part and satisfies a primitive integral quadratic relation
`a τ² = b τ + e`, then an element `x = m + n τ` with `x τ = r + s τ`, all coefficients integers,
lies in `ℤ + ℤ (a τ)`: its coefficient `n` is divisible by `a`. -/
theorem exists_int_eq_add_mul_of_mul_eq_add_mul {d₁ d₂ : ℚ}
    {τ x : QuadraticAlgebra ℚ d₁ d₂} (hτim : τ.im ≠ 0) {a b e : ℤ}
    (hrel : (a : QuadraticAlgebra ℚ d₁ d₂) * (τ * τ) =
      (b : QuadraticAlgebra ℚ d₁ d₂) * τ + (e : QuadraticAlgebra ℚ d₁ d₂))
    (hprim : ∃ u v w : ℤ, u * a + v * b + w * e = 1) {m n r s : ℤ}
    (hx₁ : x = (m : QuadraticAlgebra ℚ d₁ d₂) + (n : QuadraticAlgebra ℚ d₁ d₂) * τ)
    (hx₂ : x * τ = (r : QuadraticAlgebra ℚ d₁ d₂) + (s : QuadraticAlgebra ℚ d₁ d₂) * τ) :
    ∃ k : ℤ, x = m • (1 : QuadraticAlgebra ℚ d₁ d₂) + k • ((a : QuadraticAlgebra ℚ d₁ d₂) * τ) := by
  obtain ⟨u, v, w, huvw⟩ := hprim
  have hmain : ((m * a + n * b - s * a : ℤ) : QuadraticAlgebra ℚ d₁ d₂) * τ +
      ((n * e - r * a : ℤ) : QuadraticAlgebra ℚ d₁ d₂) = 0 := by
    push_cast
    linear_combination (a : QuadraticAlgebra ℚ d₁ d₂) * hx₂ -
      (a : QuadraticAlgebra ℚ d₁ d₂) * τ * hx₁ - (n : QuadraticAlgebra ℚ d₁ d₂) * hrel
  -- Comparing imaginary and rational coordinates gives the two integral relations.
  have h₁ : m * a + n * b - s * a = 0 := by
    apply Int.cast_injective (α := ℚ)
    exact (mul_eq_zero.mp (by simpa using congrArg QuadraticAlgebra.im hmain)).resolve_right hτim
  have h₂ : n * e - r * a = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [h₁] using congrArg QuadraticAlgebra.re hmain
  -- Primitivity forces `n` to be divisible by `a`.
  have hn : n = (u * n + v * (s - m) + w * r) * a := by
    linear_combination -n * huvw + v * h₁ + w * h₂
  refine ⟨u * n + v * (s - m) + w * r, ?_⟩
  have hnK : (n : QuadraticAlgebra ℚ d₁ d₂) =
      ((u * n + v * (s - m) + w * r : ℤ) : QuadraticAlgebra ℚ d₁ d₂) * a := by
    exact_mod_cast hn
  rw [hx₁]
  simp only [zsmul_eq_mul, mul_one]
  push_cast at hnK ⊢
  linear_combination τ * hnK

end QuadraticAlgebra
