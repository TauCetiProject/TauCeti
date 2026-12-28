/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticBoundary.ObliqueDerivative

/-!
# Boundary conditions for the biharmonic operator

Freeze the biharmonic operator `Δ²` at a boundary point of a domain in `ℝ × E`, with inner normal
`n`, and take a tangential frequency `ξ′ ≠ 0`. With `D = -i∂`, the operator `-Δ` has on the line
`ξ′ + τn` the symbol `τ² + |ξ′|²` (`TauCeti.laplaceNormalSymbol`), so `Δ²` has the symbol
`(τ² + |ξ′|²)²`. Its roots are `±i|ξ′|`, each double, and the factor `M⁺` carrying the roots in the
upper half-plane is `(τ - i|ξ′|)²` (`TauCeti.plusFactor_laplaceNormalSymbol_sq`). So `Δ²` takes
two boundary conditions, and since `M⁺` has the single double root `i|ξ′|`, a pair of boundary
operators with symbols `q₀`, `q₁` satisfies the Lopatinskii–Shapiro condition exactly when the
Wronskian `q₀ q₁' - q₀' q₁` does not vanish at `i|ξ′|`
(`TauCeti.isLopatinskiiShapiroAt_laplaceNormalSymbol_sq_iff`).

With the outer normal derivative `∂_ν = -∂_t = -iD_t`, of symbol `-iτ`, and `Δ`, of symbol
`-(τ² + |ξ′|²)`, this decides three classical pairs:

* the **Dirichlet** (clamped plate) pair `(u, ∂_ν u)`, with symbols `(1, -iτ)`, satisfies the
  condition (`TauCeti.isLopatinskiiShapiroAt_biharmonic_dirichlet`): its Wronskian is `-i`;
* the **Navier** (simply supported plate) pair `(u, Δu)`, with symbols `(1, -(τ² + |ξ′|²))`,
  satisfies it (`TauCeti.isLopatinskiiShapiroAt_biharmonic_navier`): its Wronskian at `i|ξ′|` is
  `-2i|ξ′| ≠ 0`;
* the pair `(Δu, ∂_ν Δu)`, with symbols `(-(τ² + |ξ′|²), iτ(τ² + |ξ′|²))`, fails it
  (`TauCeti.not_isLopatinskiiShapiroAt_biharmonic_laplacian`): both symbols vanish at `i|ξ′|`.
  Both operators factor through `Δ`, so the bounded solution `e^{-|ξ′|t}` of the Laplacian has
  vanishing data for this pair.

## Main results

* `TauCeti.plusFactor_laplaceNormalSymbol_sq`: `M⁺ = (τ - i|ξ′|)²` for `Δ²`.
* `TauCeti.isLopatinskiiShapiroAt_laplaceNormalSymbol_sq_iff`: the condition for a pair of boundary
  operators, through the Wronskian at `i|ξ′|`.
* `TauCeti.isLopatinskiiShapiroAt_biharmonic_dirichlet`,
  `TauCeti.isLopatinskiiShapiroAt_biharmonic_navier`,
  `TauCeti.not_isLopatinskiiShapiroAt_biharmonic_laplacian`: the three classical pairs.
* `TauCeti.isLopatinskiiShapiroAt_biharmonic`: the three pairs together, at `ξ′ ≠ 0`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions I*, Comm. Pure Appl.
  Math. 12 (1959), Section 1.
* J. T. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapter 9.
* F. Gazzola, H.-Ch. Grunau, G. Sweers, *Polyharmonic boundary value problems*, Lecture Notes in
  Mathematics 1991, Springer (2010).
-/

public section

noncomputable section

open Polynomial Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {ξ' : E}

/-- For `ξ′ ≠ 0` the factor `M⁺` of the normal symbol `(τ² + |ξ′|²)²` of `Δ²` is `(τ - i|ξ′|)²`:
the root `i|ξ′|` in the upper half-plane is double. -/
theorem plusFactor_laplaceNormalSymbol_sq (hξ' : ξ' ≠ 0) :
    plusFactor (laplaceNormalSymbol ξ' ^ 2) = (X - C (I * ‖ξ'‖)) ^ 2 := by
  rw [plusFactor_pow, plusFactor_laplaceNormalSymbol hξ']

/-- **Boundary pairs for `Δ²`.** For `ξ′ ≠ 0` two boundary operators with normal symbols `q 0`
and `q 1` satisfy the Lopatinskii–Shapiro condition for `Δ²` exactly when their Wronskian
`q₀ q₁' - q₀' q₁` does not vanish at the double root `i|ξ′|` of `M⁺`. -/
theorem isLopatinskiiShapiroAt_laplaceNormalSymbol_sq_iff (hξ' : ξ' ≠ 0) {q : Fin 2 → ℂ[X]} :
    IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2) q ↔
      ((q 0).wronskian (q 1)).eval (I * ‖ξ'‖) ≠ 0 :=
  isLopatinskiiShapiroAt_iff_eval_wronskian_ne_zero
    (fun τ ↦ by
      rw [eval_pow]
      exact pow_ne_zero 2 (eval_laplaceNormalSymbol_ne_zero (Or.inl hξ')))
    (plusFactor_laplaceNormalSymbol_sq hξ')

/-- **The Dirichlet problem for `Δ²`.** For `ξ′ ≠ 0` the clamped plate conditions `u` and
`∂_ν u`, with normal symbols `1` and `-iτ`, satisfy the Lopatinskii–Shapiro condition. -/
theorem isLopatinskiiShapiroAt_biharmonic_dirichlet (hξ' : ξ' ≠ 0) :
    IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2) ![1, -(C I * X)] := by
  rw [isLopatinskiiShapiroAt_laplaceNormalSymbol_sq_iff hξ']
  simp [wronskian]

/-- **The Navier problem for `Δ²`.** For `ξ′ ≠ 0` the simply supported plate conditions `u` and
`Δu`, with normal symbols `1` and `-(τ² + |ξ′|²)`, satisfy the Lopatinskii–Shapiro condition. -/
theorem isLopatinskiiShapiroAt_biharmonic_navier (hξ' : ξ' ≠ 0) :
    IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2) ![1, -laplaceNormalSymbol ξ'] := by
  rw [isLopatinskiiShapiroAt_laplaceNormalSymbol_sq_iff hξ']
  simp [wronskian, hξ']

/-- The conditions `Δu` and `∂_ν Δu`, with normal symbols `-(τ² + |ξ′|²)` and `iτ(τ² + |ξ′|²)`,
do not satisfy the Lopatinskii–Shapiro condition for `Δ²` at any frequency `ξ′`: both symbols
vanish at the root `i|ξ′|` of `(τ² + |ξ′|²)²`, which lies in the closed upper half-plane. -/
theorem not_isLopatinskiiShapiroAt_biharmonic_laplacian (ξ' : E) :
    ¬IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2)
      ![-laplaceNormalSymbol ξ', C I * X * laplaceNormalSymbol ξ'] := by
  have hroot : (laplaceNormalSymbol ξ').eval (I * ‖ξ'‖) = 0 := by
    rw [eval_laplaceNormalSymbol, mul_pow, I_sq]
    ring
  exact not_isLopatinskiiShapiroAt_of_isRoot (σ := I * ‖ξ'‖) (by simp) (by simp [hroot])
    fun h ↦ by fin_cases h <;> simp [hroot]

/-- **Boundary pairs for `Δ²`.** For `ξ′ ≠ 0` the Dirichlet pair `(u, ∂_ν u)` and the Navier
pair `(u, Δu)` satisfy the Lopatinskii–Shapiro condition for `Δ²`, while `(Δu, ∂_ν Δu)` does
not. -/
theorem isLopatinskiiShapiroAt_biharmonic (hξ' : ξ' ≠ 0) :
    IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2) ![1, -(C I * X)] ∧
      IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2) ![1, -laplaceNormalSymbol ξ'] ∧
      ¬ IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ' ^ 2)
          ![-laplaceNormalSymbol ξ', C I * X * laplaceNormalSymbol ξ'] :=
  ⟨isLopatinskiiShapiroAt_biharmonic_dirichlet hξ',
    isLopatinskiiShapiroAt_biharmonic_navier hξ',
    not_isLopatinskiiShapiroAt_biharmonic_laplacian ξ'⟩

end TauCeti
