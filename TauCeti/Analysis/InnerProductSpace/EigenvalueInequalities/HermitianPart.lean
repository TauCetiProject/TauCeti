/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Ky Fan's majorization of the real parts of eigenvalues

Let `T` be an endomorphism of a finite-dimensional inner product space `E` over `𝕜 = ℝ, ℂ`, and
let `H` be its Hermitian part, the symmetric operator with `2 • H = T + T†`. If the
characteristic polynomial of `T` splits with roots `α₀, …, αₙ₋₁`, the tuple of real parts
`(re αⱼ)ⱼ` is majorized by the eigenvalues of `H`: it lies in the convex hull of the
rearrangements of the eigenvalues of `H`. The same holds when `α` enumerates `finrank 𝕜 E`
characteristic roots with multiplicity, which forces the characteristic polynomial to split; over
`ℂ` this covers every enumeration of the eigenvalues of `T`.

In an orthonormal basis that triangularizes `T` with diagonal `α`, the diagonal entries of `H`
have real parts `re αⱼ`; the statement is therefore Schur's theorem on the diagonal of a
symmetric operator, transported along Schur triangularization. Concretely, the proof takes the
triangularizing basis from `LinearMap.exists_orthonormalBasis_isUpperTriangular_diag_iff`,
compares the real quadratic forms of `H` and `T` using
`ContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply`, and concludes with Schur's
diagonal theorem `LinearMap.IsSymmetric.re_inner_apply_self_mem_convexHull_eigenvalues_comp_perm`.

## Main results

* `LinearMap.IsSymmetric.re_eigenvalues_mem_convexHull_of_charpoly_eq_prod`: Ky Fan's
  majorization over `𝕜`, for an operator whose characteristic polynomial is `∏ (X - αⱼ)`.
* `LinearMap.IsSymmetric.re_eigenvalues_mem_convexHull`: **Ky Fan's real-part majorization**
  over `𝕜`, for an enumeration of `finrank 𝕜 E` characteristic roots with multiplicity.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997:
  Proposition III.5.3 (p. 74).
* K. Fan, *Maximum properties and inequalities for the eigenvalues of completely continuous
  operators*, Proc. Nat. Acad. Sci. U.S.A. **37** (1951), 760–766.
-/

public section

open Module Polynomial
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Ky Fan's majorization of real parts.** Let `H` be the Hermitian part of `T`, given by
`2 • H = T + T†`. If the characteristic polynomial of `T` is `∏ⱼ (X - αⱼ)`, the real parts
`re αⱼ` lie in the convex hull of the rearrangements of the eigenvalues of `H`. -/
theorem re_eigenvalues_mem_convexHull_of_charpoly_eq_prod {T H : E →ₗ[𝕜] E}
    (hH : H.IsSymmetric) (hHT : (2 : 𝕜) • H = T + adjoint T) {n : ℕ} (hn : finrank 𝕜 E = n)
    {α : Fin n → 𝕜} (hα : T.charpoly = ∏ j, (X - C (α j))) :
    (fun j ↦ RCLike.re (α j)) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hH.eigenvalues hn ∘ σ) := by
  obtain ⟨e, -, hdiag⟩ := (T.exists_orthonormalBasis_isUpperTriangular_diag_iff α).mpr hα
  -- The real quadratic forms of `H` and `T` agree, since `re ⟪T† x, x⟫ = re ⟪T x, x⟫`.
  have hre (x : E) : RCLike.re ⟪H x, x⟫_𝕜 = RCLike.re ⟪x, T x⟫_𝕜 := by
    have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
    have hH' : H = (2⁻¹ : 𝕜) • (T + adjoint T) := by
      rw [← hHT, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [inner_re_symm x (T x), hH']
    simpa [← adjoint_toContinuousLinearMap] using
      T.toContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply x
  -- In the triangularizing basis `e`, the diagonal entry `⟪e j, T (e j)⟫` is `α j`.
  have hdiag' (j : Fin n) : RCLike.re (α j) = RCLike.re ⟪H (e j), e j⟫_𝕜 := by
    simp [hre, ← hdiag, toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  simpa only [hdiag'] using hH.re_inner_apply_self_mem_convexHull_eigenvalues_comp_perm hn e

/-- **Ky Fan's real-part majorization.** Let `H` be the Hermitian part of `T`, given by
`2 • H = T + T†`. If `α` enumerates `finrank 𝕜 E` roots of the characteristic polynomial of `T`
with multiplicity, the real parts `re αⱼ` lie in the convex hull of the rearrangements of the
eigenvalues of `H`. Over `ℂ` this applies to every enumeration of the eigenvalues of `T`. -/
theorem re_eigenvalues_mem_convexHull {T H : E →ₗ[𝕜] E} (hH : H.IsSymmetric)
    (hHT : (2 : 𝕜) • H = T + adjoint T) {n : ℕ} (hn : finrank 𝕜 E = n) {α : Fin n → 𝕜}
    (hα : Multiset.map α Finset.univ.val = T.charpoly.roots) :
    (fun j ↦ RCLike.re (α j)) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hH.eigenvalues hn ∘ σ) :=
  hH.re_eigenvalues_mem_convexHull_of_charpoly_eq_prod hHT hn <|
    eq_prod_X_sub_C_of_monic_of_roots_eq T.charpoly_monic (by simp [charpoly_natDegree, hn])
      hα.symm

end LinearMap.IsSymmetric
