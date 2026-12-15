/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.HermitianPart
import TauCeti.LinearAlgebra.Charpoly.Comp

/-!
# Kittaneh's lemma

Let `N` be a unitarily invariant seminorm on the endomorphisms of a finite-dimensional inner
product space `E` over `𝕜 = ℝ, ℂ`. If `A B` is self-adjoint, then
`N (A B) ≤ N (Re (B A))`, where `Re T = 2⁻¹ • (T + T†)` is the Hermitian part
(`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_map_two_inv_smul_add_adjoint`); the same holds
for square matrices acting on Euclidean space, with `Re (B A) = 2⁻¹ • (B * A + (B * A)ᴴ)`
(`TauCeti.UnitarilyInvariantSeminorm.mat_mul_le_re`).

The comparison goes through the eigenvalues. If the eigenvalues `μ` of a self-adjoint `P` lie in
the convex hull of the rearrangements of the eigenvalues `λ` of a self-adjoint `H`, say
`μ = ∑ₖ wₖ (λ ∘ τₖ)`, then `P = ∑ₖ wₖ Uₖ H Uₖ⁻¹`, where the unitary `Uₖ` maps the eigenvector of
`H` for `λ (τₖ j)` to the eigenvector of `P` for `μ j`; hence `N P ≤ N H`
(`TauCeti.UnitarilyInvariantSeminorm.map_le_of_eigenvalues_mem_convexHull`). For Kittaneh's lemma
take `P = A B`: its eigenvalues are real and are the characteristic roots of `B A`, and Ky Fan's
majorization of real parts places them in the convex hull of the rearrangements of the
eigenvalues of `Re (B A)`.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.map_comp_le_map_two_inv_smul_add_adjoint`: **Kittaneh's
  lemma** for operators.
* `TauCeti.UnitarilyInvariantSeminorm.mat_mul_le_re`: **Kittaneh's lemma** for matrices.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Proposition IX.1.2 (p. 254).
* X. Zhan, *Matrix Inequalities*, Lecture Notes in Mathematics 1790, Springer (2002),
  Lemma 4.21 (p. 72).
* F. Kittaneh, *A note on the arithmetic-geometric mean inequality for matrices*, Linear
  Algebra Appl. **171** (1992), 1–8.
-/

public section

open Matrix Module Polynomial

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Kittaneh's lemma.** If `A B` is self-adjoint, then `N (A B) ≤ N (Re (B A))` for every
unitarily invariant seminorm `N`, where `Re T = 2⁻¹ • (T + T†)` is the Hermitian part. -/
theorem map_comp_le_map_two_inv_smul_add_adjoint (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {A B : E →ₗ[𝕜] E} (h : (A ∘ₗ B).IsSymmetric) :
    N (A ∘ₗ B) ≤ N ((2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))) := by
  set H := (2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))
  have hHT : (2 : 𝕜) • H = B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A) := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have := FiniteDimensional.completeSpace 𝕜 E
  have hH : H.IsSymmetric := by
    simpa [H, ← LinearMap.adjoint_toContinuousLinearMap] using
      (B ∘ₗ A).toContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint
  -- The characteristic roots of `B A` are those of `A B`, which are its real eigenvalues.
  have hα : (B ∘ₗ A).charpoly = ∏ j, (X - C ((h.eigenvalues rfl j : ℝ) : 𝕜)) := by
    rw [LinearMap.charpoly_comp_comm A B rfl, h.charpoly_eq rfl]
  refine N.map_le_of_eigenvalues_mem_convexHull h hH rfl ?_
  simpa using hH.re_eigenvalues_mem_convexHull_of_charpoly_eq_prod hHT rfl hα

/-- **Kittaneh's lemma for matrices.** If `A * B` is Hermitian, then
`N (A * B) ≤ N (2⁻¹ • (B * A + (B * A)ᴴ))` for every unitarily invariant seminorm `N`, the
matrices acting on Euclidean space. -/
theorem mat_mul_le_re {n : Type*} [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {A B : Matrix n n 𝕜} (h : (A * B).IsHermitian) :
    N (A * B).toEuclideanLin ≤ N ((2⁻¹ : 𝕜) • (B * A + (B * A)ᴴ)).toEuclideanLin := by
  have hmul (X Y : Matrix n n 𝕜) :
      (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 X Y
  rw [map_smul, map_add, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul, hmul]
  rw [← isSymmetric_toEuclideanLin_iff, hmul] at h
  exact N.map_comp_le_map_two_inv_smul_add_adjoint h

end TauCeti.UnitarilyInvariantSeminorm
