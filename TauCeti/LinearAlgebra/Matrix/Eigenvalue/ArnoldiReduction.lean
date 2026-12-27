/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.ImplicitQ
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.KrylovMatrix

/-!
# Arnoldi and unitary Hessenberg reductions

At full grade, any unitary Hessenberg reduction starting in the direction of `b`
agrees with the Arnoldi basis up to a phase on each column. The same phases relate
the Hessenberg form to the Arnoldi compression.

For the equivalence between full grade and unreducedness over an integral domain
with involution, see `Matrix.finrank_krylov_eq_iff_isUnreducedHessenberg`.

## References

* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, 1997,
  Lecture 33, equations (33.6)–(33.7) and Theorem 33.1.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : ℕ}

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The first Arnoldi column is the normalized starting vector, or zero if it vanishes. -/
theorem arnoldiBasis_apply_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (n : ℕ) (i : ι) :
    arnoldiBasis A b (n + 1) i 0 = b i / (energyNorm 1 b : 𝕜) := by
  simp [energyNorm_one, div_eq_mul_inv, mul_comm]

/-- **Uniqueness of Arnoldi reduction up to column phases.** At full grade any unitary
Hessenberg reduction whose first column is proportional to the normalized starting
vector is the Arnoldi basis times a diagonal phase matrix. -/
theorem eq_arnoldiBasis_mul_phase (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    {b : Fin (n + 1) → 𝕜} (hb : Module.finrank 𝕜 (krylov A b (n + 1)) = n + 1)
    (hU : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (σ : 𝕜)
    (hcol : ∀ i, U i 0 = σ * (b i / (energyNorm 1 b : 𝕜))) (hH : (Uᴴ * A * U).IsUpperHessenberg) :
    ∃ s : Fin (n + 1) → 𝕜, (∀ i, ‖s i‖ = 1) ∧ U = arnoldiBasis A b (n + 1) * diagonal s ∧
      Uᴴ * A * U = (diagonal s)ᴴ * lanczosMatrix A b (n + 1) * diagonal s := by
  have h := lanczosMatrix_isUnreducedHessenberg hb
  rw [lanczosMatrix_eq] at h ⊢
  apply TauCeti.exists_phase_eq_mul_of_isUpperHessenberg (A.arnoldiBasis_mem_unitary hb)
    hU h.isUpperHessenberg hH _ σ
  · simpa only [arnoldiBasis_apply_zero] using hcol
  · exact fun i j hij _ ↦ (isUnreducedHessenberg_fin_iff.mp h).2 i j hij

end Matrix
