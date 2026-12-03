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

* `TauCeti.UnitarilyInvariantSeminorm.map_le_of_eigenvalues_mem_convexHull`: eigenvalue
  majorization between self-adjoint operators gives the inequality in every unitarily invariant
  seminorm.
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

/-- **Eigenvalue majorization gives the norm inequality.** If `P` and `H` are self-adjoint and
the eigenvalues of `P` lie in the convex hull of the rearrangements of the eigenvalues of `H`,
then `N P ≤ N H` for every unitarily invariant seminorm `N`. -/
theorem map_le_of_eigenvalues_mem_convexHull (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {P H : E →ₗ[𝕜] E} (hP : P.IsSymmetric) (hH : H.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (h : hP.eigenvalues hn ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hH.eigenvalues hn ∘ σ)) :
    N P ≤ N H := by
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h
  choose τ hτ using hz
  -- `U k` maps the eigenvector of `H` for `λ (τ k j)` to the eigenvector of `P` for `μ j`.
  let U : κ → E ≃ₗᵢ[𝕜] E := fun k ↦
    (hH.eigenvectorBasis hn).equiv (hP.eigenvectorBasis hn) (τ k).symm
  have hU (k : κ) (j : Fin n) :
      ((U k : E →ₗ[𝕜] E) ∘ₗ H ∘ₗ ((U k).symm : E →ₗ[𝕜] E)) (hP.eigenvectorBasis hn j) =
        (hH.eigenvalues hn (τ k j) : 𝕜) • hP.eigenvectorBasis hn j := by
    simp [U, hH.apply_eigenvectorBasis]
  have hμ (j : Fin n) : ∑ k, w k * hH.eigenvalues hn (τ k j) = hP.eigenvalues hn j := by
    simpa [← hτ] using congrFun hsum j
  let c : UnitaryOrbitCertificate κ H P :=
    { coeff := fun k ↦ (w k : 𝕜)
      left := U
      right := fun k ↦ (U k).symm
      sum_smul_comp_comp_eq := (hP.eigenvectorBasis hn).toBasis.ext fun j ↦ by
        rw [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, hP.apply_eigenvectorBasis, ← hμ]
        simp only [LinearMap.smul_apply, hU, smul_smul, ← Finset.sum_smul]
        push_cast
        rfl }
  have hc : c.mass = 1 := by
    simp [c, UnitaryOrbitCertificate.mass_def, abs_of_nonneg (hw₀ _), hw₁]
  simpa [hc] using c.apply_le_mass_mul N

/-- **Kittaneh's lemma.** If `A B` is self-adjoint, then `N (A B) ≤ N (Re (B A))` for every
unitarily invariant seminorm `N`, where `Re T = 2⁻¹ • (T + T†)` is the Hermitian part. -/
theorem map_comp_le_map_two_inv_smul_add_adjoint (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {A B : E →ₗ[𝕜] E} (h : (A ∘ₗ B).IsSymmetric) :
    N (A ∘ₗ B) ≤ N ((2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))) := by
  set H := (2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))
  have hHT : (2 : 𝕜) • H = B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A) := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hH : H.IsSymmetric := fun x y ↦ by
    simp only [H, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
    simp [add_comm, RCLike.conj_ofNat]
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
