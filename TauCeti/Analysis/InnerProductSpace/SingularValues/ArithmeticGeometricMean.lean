/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary

/-!
# The arithmetic–geometric mean inequality for singular values

For linear maps `A B : E →ₗ[𝕜] F` between finite-dimensional inner product spaces over
`𝕜 = ℝ, ℂ`, the singular values of `A† B` are dominated, index by index, by half those of
`A A† + B B†`:

`2 σⱼ(A† B) ≤ σⱼ(A A† + B B†)` for every `j`
(`LinearMap.two_mul_singularValues_adjoint_comp_le`).

This is the matrix arithmetic–geometric mean inequality of Bhatia and Kittaneh; for numbers it
reads `2 |a b| ≤ |a|² + |b|²`. For `F = E`, Fan dominance turns it into
`2 N(A† B) ≤ N(A A† + B B†)` for every unitarily invariant seminorm `N` on the endomorphisms of `E`
(`TauCeti.UnitarilyInvariantSeminorm.two_mul_map_adjoint_comp_le`). Both statements are also
stated for matrices acting on Euclidean space, where `A† B` is `Aᴴ * B`.

## The argument

Write `C = A† B = U |C|` with `U` unitary (the unitary polar decomposition) and put
`M = A U + B`. For every `x`, `‖M x‖² - 4 re ⟪B x, A U x⟫ = ‖A U x - B x‖² ≥ 0`, and
`re ⟪B x, A U x⟫ = re ⟪C x, U x⟫ = re ⟪|C| x, x⟫`. For `j ≥ dim E` both sides of the next
inequality vanish. For `j < dim E`, on the span of the first `j + 1` right
singular vectors of `C` the quadratic form of `|C|` is at least `σⱼ(C) ‖x‖²`, so `M` stretches
that `(j + 1)`-dimensional subspace by at least `2 √σⱼ(C)`, and Courant–Fischer gives
`4 σⱼ(C) ≤ σⱼ(M)²`. On the other side `‖M† y‖² ≤ 2 (‖A† y‖² + ‖B† y‖²)`, that is,
`M M† ≤ 2 (A A† + B B†)` in the Loewner order (as `(A U)(A U)† = A A†`), and the
monotonicity of sorted eigenvalues gives `σⱼ(M)² ≤ 2 σⱼ(A A† + B B†)`; this step holds for any
sum of two maps (`LinearMap.sq_singularValues_add_le`). This avoids the `2 × 2` block matrices
of the textbook proof.

## References

* R. Bhatia, F. Kittaneh, *On the singular values of a product of operators*, SIAM J. Matrix
  Anal. Appl. **11** (1990), 272–277.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem IX.4.2 and Corollary IX.4.4.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- If `U` is a unitary polar factor of `C = A† B`, then `4 σⱼ(C) ≤ σⱼ(A U + B)²`. For
`j < dim E`, `A U + B` stretches the span of the first `j + 1` right singular vectors of `C` by at
least `2 √σⱼ(C)`; for larger `j` the left side is `0`. -/
private theorem four_mul_singularValues_adjoint_comp_le_sq (A B : E →ₗ[𝕜] F) {U : E ≃ₗᵢ[𝕜] E}
    (hU : (U : E →ₗ[𝕜] E) ∘ₗ (adjoint A ∘ₗ B).operatorAbs = adjoint A ∘ₗ B) (j : ℕ) :
    4 * (adjoint A ∘ₗ B).singularValues j ≤
      (A ∘ₗ (U : E →ₗ[𝕜] E) + B).singularValues j ^ 2 := by
  set C := adjoint A ∘ₗ B
  set M := A ∘ₗ (U : E →ₗ[𝕜] E) + B
  rcases lt_or_ge j (finrank 𝕜 E) with hj | hj
  swap
  · rw [C.singularValues_of_finrank_le hj, mul_zero]
    positivity
  set k : Fin (finrank 𝕜 E) := ⟨j, hj⟩
  set S := C.rightSingularBasis.spanIndices ↑(Finset.Iic k)
  have hS (x : E) (hx : x ∈ S) : 4 * C.singularValues j * ‖x‖ ^ 2 ≤ ‖M x‖ ^ 2 := by
    -- the quadratic form of `|C|` on `S` is at least `σⱼ(C)`
    have h₁ : C.singularValues j * ‖x‖ ^ 2 ≤ RCLike.re ⟪C.operatorAbs x, x⟫_𝕜 :=
      LinearMap.le_re_inner_of_eigenbasis _ C.rightSingularBasis C.operatorAbs_rightSingularBasis
        (fun i hi ↦ C.singularValues_antitone (Finset.mem_Iic.mp hi : i ≤ k)) hx
    have hUx : U (C.operatorAbs x) = adjoint A (B x) := LinearMap.congr_fun hU x
    have h₂ : RCLike.re ⟪C.operatorAbs x, x⟫_𝕜 = RCLike.re ⟪B x, A (U x)⟫_𝕜 := by
      rw [← U.inner_map_map, hUx, adjoint_inner_left]
    have hM : M x = B x + A (U x) := by simp [M, add_comm]
    rw [hM]
    nlinarith [norm_add_sq (𝕜 := 𝕜) (B x) (A (U x)), norm_sub_sq (𝕜 := 𝕜) (B x) (A (U x)),
      sq_nonneg ‖B x - A (U x)‖]
  obtain ⟨x, hxS, hx, hMx⟩ := M.exists_unit_vector_norm_apply_le_singularValues S
    (by rw [C.rightSingularBasis.finrank_spanIndices, Fin.card_Iic])
  have := hS x hxS
  rw [hx] at this
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hMx 2]

/-- `(A + B)(A + B)† ≤ 2 (A A† + B B†)` in the Loewner order, so the singular values of a sum
satisfy `σⱼ(A + B)² ≤ 2 σⱼ(A A† + B B†)` for every `j`. -/
theorem sq_singularValues_add_le (A B : E →ₗ[𝕜] F) (j : ℕ) :
    (A + B).singularValues j ^ 2 ≤ 2 * (A ∘ₗ adjoint A + B ∘ₗ adjoint B).singularValues j := by
  set P := A ∘ₗ adjoint A + B ∘ₗ adjoint B
  have hP : P.IsPositive := A.isPositive_self_comp_adjoint.add B.isPositive_self_comp_adjoint
  have h2P : (P + P).IsPositive := hP.add hP
  have hσ := P.singularValues_nonneg j
  rcases lt_or_ge j (finrank 𝕜 F) with hj | hj
  swap
  · rw [(A + B).singularValues_of_finrank_le_right hj]
    linarith
  set k : Fin (finrank 𝕜 F) := ⟨j, hj⟩
  -- the quadratic form of `(A + B)(A + B)†` is dominated by that of `2 P = P + P`
  have hle (x : F) :
      RCLike.re ⟪((A + B) ∘ₗ adjoint (A + B)) x, x⟫_𝕜 ≤ RCLike.re ⟪(P + P) x, x⟫_𝕜 := by
    have hMM : RCLike.re ⟪((A + B) ∘ₗ adjoint (A + B)) x, x⟫_𝕜 = ‖adjoint (A + B) x‖ ^ 2 := by
      rw [comp_apply, ← adjoint_inner_right, inner_self_eq_norm_sq]
    have hPP : RCLike.re ⟪P x, x⟫_𝕜 = ‖adjoint A x‖ ^ 2 + ‖adjoint B x‖ ^ 2 := by
      simp only [P, LinearMap.add_apply, comp_apply]
      rw [inner_add_left, map_add, ← adjoint_inner_right A, ← adjoint_inner_right B,
        inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    rw [hMM, LinearMap.add_apply, inner_add_left, RCLike.re.map_add, hPP, map_add,
      LinearMap.add_apply]
    nlinarith [norm_add_sq (𝕜 := 𝕜) (adjoint A x) (adjoint B x),
      norm_sub_sq (𝕜 := 𝕜) (adjoint A x) (adjoint B x),
      sq_nonneg ‖adjoint A x - adjoint B x‖]
  have h := (A + B).isSymmetric_self_comp_adjoint.eigenvalue_mono h2P.isSymmetric rfl hle k
  rwa [← (A + B).sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl hj,
    h2P.eigenvalues_eq_singularValues rfl k, ← two_smul 𝕜 P, singularValues_smul,
    smul_apply, smul_eq_mul, RCLike.norm_two] at h

/-- **The arithmetic–geometric mean inequality for singular values** (Bhatia–Kittaneh): for
linear maps `A B : E →ₗ[𝕜] F`, `2 σⱼ(A† B) ≤ σⱼ(A A† + B B†)` for every `j`. -/
theorem two_mul_singularValues_adjoint_comp_le (A B : E →ₗ[𝕜] F) (j : ℕ) :
    2 * (adjoint A ∘ₗ B).singularValues j ≤
      (A ∘ₗ adjoint A + B ∘ₗ adjoint B).singularValues j := by
  obtain ⟨U, hU⟩ := (adjoint A ∘ₗ B).exists_linearIsometryEquiv_comp_operatorAbs_eq rfl
  have hAU : (A ∘ₗ (U : E →ₗ[𝕜] E)) ∘ₗ adjoint (A ∘ₗ (U : E →ₗ[𝕜] E)) = A ∘ₗ adjoint A := by
    ext x
    simp [adjoint_comp, U.adjoint_coe_eq_symm]
  have h := sq_singularValues_add_le (A ∘ₗ (U : E →ₗ[𝕜] E)) B j
  rw [hAU] at h
  linarith [four_mul_singularValues_adjoint_comp_le_sq A B hU j]

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **The arithmetic–geometric mean inequality for unitarily invariant seminorms**
(Bhatia–Kittaneh): `2 N(A† B) ≤ N(A A† + B B†)` for every unitarily invariant seminorm `N` on
the endomorphisms of `E`. -/
theorem two_mul_map_adjoint_comp_le (N : UnitarilyInvariantSeminorm 𝕜 E E) (A B : E →ₗ[𝕜] E) :
    2 * N (LinearMap.adjoint A ∘ₗ B) ≤ N (A ∘ₗ LinearMap.adjoint A + B ∘ₗ LinearMap.adjoint B) := by
  have h := N.map_le_of_kyFanSum_le (A := (2 : 𝕜) • (LinearMap.adjoint A ∘ₗ B))
    (C := A ∘ₗ LinearMap.adjoint A + B ∘ₗ LinearMap.adjoint B) fun k ↦ by
      rw [LinearMap.kyFanSum_smul, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa using LinearMap.two_mul_singularValues_adjoint_comp_le A B j
  simpa [map_smul_eq_mul] using h

end TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The matrix arithmetic–geometric mean inequality for singular values** (Bhatia–Kittaneh):
for matrices `A B : Matrix m n 𝕜`, `2 σⱼ(Aᴴ * B) ≤ σⱼ(A * Aᴴ + B * Bᴴ)` for every `j`. -/
theorem two_mul_singularValues_toEuclideanLin_conjTranspose_mul_le (A B : Matrix m n 𝕜) (j : ℕ) :
    2 * (Aᴴ * B).toEuclideanLin.singularValues j ≤
      (A * Aᴴ + B * Bᴴ).toEuclideanLin.singularValues j := by
  rw [toEuclideanLin_conjTranspose_mul, map_add, toEuclideanLin_mul_conjTranspose,
    toEuclideanLin_mul_conjTranspose]
  exact LinearMap.two_mul_singularValues_adjoint_comp_le _ _ j

end Matrix

namespace TauCeti.UnitarilyInvariantSeminorm

open Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The matrix arithmetic–geometric mean inequality for unitarily invariant seminorms**
(Bhatia–Kittaneh): `2 N(Aᴴ * B) ≤ N(A * Aᴴ + B * Bᴴ)` for square matrices acting on Euclidean
space and every unitarily invariant seminorm `N`. -/
theorem two_mul_map_toEuclideanLin_conjTranspose_mul_le
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (A B : Matrix n n 𝕜) :
    2 * N (Aᴴ * B).toEuclideanLin ≤ N (A * Aᴴ + B * Bᴴ).toEuclideanLin := by
  rw [Matrix.toEuclideanLin_conjTranspose_mul, map_add, Matrix.toEuclideanLin_mul_conjTranspose,
    Matrix.toEuclideanLin_mul_conjTranspose]
  exact N.two_mul_map_adjoint_comp_le _ _

end TauCeti.UnitarilyInvariantSeminorm
