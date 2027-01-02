/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# The Arnoldi polynomial

Let `A` be a square matrix over an `RCLike` field, `b` a vector and `H_m = lanczosMatrix A b m`
the Hessenberg matrix of the first `m` steps of the Arnoldi process. The characteristic
polynomial `χ` of `H_m`, whose roots are the Ritz values of `A`, is the *Arnoldi polynomial*: it
is the monic polynomial of degree `m` that makes `‖p(A) b‖` least.

The proof runs through the Galerkin condition `χ(A) b ⊥ K_m(A, b)`
(`Matrix.star_dotProduct_aeval_charpoly_lanczosMatrix_mulVec_of_mem_krylov`), which holds for
every `m`: the coordinates of `χ(A) b` along the Arnoldi vectors are `χ(H_m) Q_mᴴ b`
(`Matrix.conjTranspose_arnoldiBasis_mulVec_aeval_mulVec`), and `χ(H_m) = 0` by Cayley–Hamilton.
A monic `p` of degree `m` differs from `χ` by a polynomial of degree less than `m`, so `p(A) b`
differs from `χ(A) b` by a vector of `K_m(A, b)`, and Pythagoras gives
`‖p(A) b‖² = ‖χ(A) b‖² + ‖p(A) b − χ(A) b‖²`. Hence `χ` minimises `‖p(A) b‖` for every `m`
(`Matrix.energyNorm_aeval_charpoly_lanczosMatrix_mulVec_le`). When `dim K_m(A, b) = m` the
vectors `b, A b, …, A^(m−1) b` are linearly independent, so no nonzero polynomial of degree less
than `m` annihilates `b`, and `χ` is the only minimiser
(`Matrix.eq_charpoly_lanczosMatrix_of_energyNorm_aeval_mulVec_eq`). Without that hypothesis it
need not be: past the grade of `b` every multiple of the minimal polynomial of `b` gives
`p(A) b = 0`.

Norms are Euclidean, written `energyNorm 1`.

## Main results

* `Matrix.star_dotProduct_aeval_charpoly_lanczosMatrix_mulVec_of_mem_krylov`: the Galerkin
  condition `χ(A) b ⊥ K_m(A, b)`.
* `Matrix.energyNorm_aeval_charpoly_lanczosMatrix_mulVec_le`: `‖χ(A) b‖ ≤ ‖p(A) b‖` for every
  monic `p` of degree `m`.
* `Matrix.isLeast_energyNorm_aeval_charpoly_lanczosMatrix_mulVec`: `‖χ(A) b‖` is the least value of
  `‖p(A) b‖` over monic `p` of degree `m`.
* `Matrix.eq_charpoly_lanczosMatrix_of_energyNorm_aeval_mulVec_eq`: if `dim K_m(A, b) = m`, `χ` is
  the only monic polynomial of degree `m` attaining the least value.
* `Matrix.charpoly_lanczosMatrix_spec`: the three statements together.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 34.1, p. 259.
* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised ed., SIAM, 2011,
  Theorem 6.1, p. 127.
-/

public section

open Module Polynomial
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **The Galerkin condition.** The characteristic polynomial `χ` of `H_m` satisfies
`χ(A) b ⊥ K_m(A, b)`, for every `m`. -/
theorem star_dotProduct_aeval_charpoly_lanczosMatrix_mulVec_of_mem_krylov (A : Matrix ι ι 𝕜)
    (b : ι → 𝕜) {m : ℕ} {v : ι → 𝕜} (hv : v ∈ krylov A b m) :
    star v ⬝ᵥ (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) = 0 := by
  rw [← arnoldiBasis_mulVec_conjTranspose_mulVec hv, star_mulVec, ← dotProduct_mulVec,
    conjTranspose_arnoldiBasis_mulVec_aeval_mulVec (by simp), aeval_self_charpoly, zero_mulVec,
    dotProduct_zero]

variable {A : Matrix ι ι 𝕜} {b : ι → 𝕜} {m : ℕ} {p : 𝕜[X]}

/-- **Pythagoras for the Arnoldi polynomial.** For a monic `p` of degree `m`,
`‖p(A) b‖² = ‖χ(A) b‖² + ‖(p − χ)(A) b‖²`, with `χ` the characteristic polynomial of `H_m`. -/
private theorem energyNorm_aeval_mulVec_sq (hp : p.Monic) (hpm : p.natDegree = m) :
    energyNorm 1 (aeval A p *ᵥ b) ^ 2 =
      energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) ^ 2 +
        energyNorm 1 (aeval A (p - (lanczosMatrix A b m).charpoly) *ᵥ b) ^ 2 := by
  have h := PosSemidef.one.energyNorm_sub_sq_of_star_dotProduct_mulVec_eq_zero
    (x := aeval A (lanczosMatrix A b m).charpoly *ᵥ b) (y := aeval A p *ᵥ b) (e := 0) (by
      rw [one_mulVec, sub_zero, ← sub_mulVec, ← map_sub]
      exact star_dotProduct_aeval_charpoly_lanczosMatrix_mulVec_of_mem_krylov A b
        (aeval_mulVec_mem_krylov
          (IsMonicOfDegree.degree_sub_lt ⟨hpm, hp⟩ ⟨by simp, charpoly_monic _⟩)))
  simpa [map_sub, sub_mulVec] using h

/-- **Least residual.** The characteristic polynomial `χ` of `H_m` minimises `‖p(A) b‖` over the
monic polynomials `p` of degree `m`, for every `m`. -/
theorem energyNorm_aeval_charpoly_lanczosMatrix_mulVec_le (hp : p.Monic) (hpm : p.natDegree = m) :
    energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) ≤ energyNorm 1 (aeval A p *ᵥ b) := by
  refine (pow_le_pow_iff_left₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _) two_ne_zero).1 ?_
  rw [energyNorm_aeval_mulVec_sq hp hpm]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Least residual, as a least element.** The least value of `‖p(A) b‖` over the monic
polynomials `p` of degree `m` is `‖χ(A) b‖`, with `χ` the characteristic polynomial of `H_m`, for
every `m`. -/
theorem isLeast_energyNorm_aeval_charpoly_lanczosMatrix_mulVec (A : Matrix ι ι 𝕜) (b : ι → 𝕜)
    (m : ℕ) :
    IsLeast {s | ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = m ∧ s = energyNorm 1 (aeval A p *ᵥ b)}
      (energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b)) := by
  refine ⟨⟨_, charpoly_monic _, by simp, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, hpm, rfl⟩
  exact energyNorm_aeval_charpoly_lanczosMatrix_mulVec_le hp hpm

/-- **Uniqueness of the least residual.** If `dim K_m(A, b) = m`, the characteristic polynomial
of `H_m` is the only monic polynomial `p` of degree `m` with `‖p(A) b‖ = ‖χ(A) b‖`. -/
theorem eq_charpoly_lanczosMatrix_of_energyNorm_aeval_mulVec_eq
    (hm : finrank 𝕜 (krylov A b m) = m) (hp : p.Monic) (hpm : p.natDegree = m)
    (h : energyNorm 1 (aeval A p *ᵥ b) =
      energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b)) :
    p = (lanczosMatrix A b m).charpoly := by
  have hsq := energyNorm_aeval_mulVec_sq (A := A) (b := b) hp hpm
  rw [h, left_eq_add, sq_eq_zero_iff, PosDef.one.energyNorm_eq_zero_iff] at hsq
  have hle : m ≤ finrank 𝕜 (krylov A b (Fintype.card ι)) := by
    have := finrank_krylov A b m
    omega
  exact sub_eq_zero.1 (eq_zero_of_aeval_mulVec_eq_zero hle
    (IsMonicOfDegree.degree_sub_lt ⟨hpm, hp⟩ ⟨by simp, charpoly_monic _⟩) hsq)

/-- **The Arnoldi polynomial.** If `dim K_m(A, b) = m`, the characteristic polynomial `χ` of
`H_m` satisfies the Galerkin condition `χ(A) b ⊥ K_m(A, b)`, and it is the unique monic
polynomial of degree `m` that minimises `‖p(A) b‖`. -/
theorem charpoly_lanczosMatrix_spec (A : Matrix ι ι 𝕜) (b : ι → 𝕜) {m : ℕ}
    (hm : finrank 𝕜 (krylov A b m) = m) :
    (∀ v ∈ krylov A b m, star v ⬝ᵥ (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) = 0) ∧
      ∀ p : 𝕜[X], p.Monic → p.natDegree = m →
        energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) ≤
            energyNorm 1 (aeval A p *ᵥ b) ∧
          (energyNorm 1 (aeval A p *ᵥ b) =
              energyNorm 1 (aeval A (lanczosMatrix A b m).charpoly *ᵥ b) →
            p = (lanczosMatrix A b m).charpoly) :=
  ⟨fun _ hv ↦ star_dotProduct_aeval_charpoly_lanczosMatrix_mulVec_of_mem_krylov A b hv,
    fun _ hp hpm ↦ ⟨energyNorm_aeval_charpoly_lanczosMatrix_mulVec_le hp hpm,
      eq_charpoly_lanczosMatrix_of_energyNorm_aeval_mulVec_eq hm hp hpm⟩⟩

end Matrix
