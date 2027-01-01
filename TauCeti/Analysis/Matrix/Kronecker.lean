/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
import TauCeti.Topology.Instances.Matrix

/-!
# The functional calculus of Kronecker products

For square matrices `A` over `𝕜 = ℝ` or `ℂ` (any `RCLike` field), the maps `A ↦ A ⊗ₖ 1` and
`B ↦ 1 ⊗ₖ B` are continuous unital ⋆-algebra homomorphisms, so they commute with the continuous
functional calculus: `cfc f (A ⊗ₖ 1) = cfc f A ⊗ₖ 1` and `cfc f (1 ⊗ₖ B) = 1 ⊗ₖ cfc f B`. The two
factors `A ⊗ₖ 1` and `1 ⊗ₖ B` of `A ⊗ₖ B` commute, so for positive definite `A` and `B` the
logarithm of their Kronecker product splits as a sum,
`log (A ⊗ₖ B) = log A ⊗ₖ 1 + 1 ⊗ₖ log B`. For singular Hermitian `A` and `B`, with
`Real.log 0 = 0`, the two sides still agree on the support of `A ⊗ₖ B`: they have the same product
with every matrix `N` that vanishes on the kernel of `A ⊗ₖ B`.

When the index `m × n` labels a basis of the tensor product of two finite quantum systems, this is
the additivity of the logarithm of a product state; it computes the logarithm of the relative
modular operator (`TauCeti/Analysis/Matrix/StrongSubadditivity.lean`).

## Main results

* `Matrix.cfc_kronecker_one`, `Matrix.cfc_one_kronecker`: the functional calculus commutes with
  tensoring by the identity on either side;
* `Matrix.IsHermitian.mul_cfc_log_kronecker`:
  `N * log (A ⊗ₖ B) = N * (log A ⊗ₖ 1 + 1 ⊗ₖ log B)` for Hermitian `A` and `B`, if the kernel of
  `A ⊗ₖ B` is contained in the kernel of `N`;
* `Matrix.PosDef.cfc_log_kronecker`: `log (A ⊗ₖ B) = log A ⊗ₖ 1 + 1 ⊗ₖ log B` for positive
  definite `A` and `B`;
* `Matrix.PosDef.cfc_rpow_kronecker`: `(A ⊗ₖ B) ^ p = A ^ p ⊗ₖ B ^ p` for positive definite `A`
  and `B`.
-/

public section

open scoped Kronecker ComplexOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The functional calculus commutes with tensoring by the identity on the right. -/
@[simp]
theorem cfc_kronecker_one (f : ℝ → ℝ) (A : Matrix m m 𝕜) :
    cfc f (A ⊗ₖ (1 : Matrix n n 𝕜)) = cfc f A ⊗ₖ (1 : Matrix n n 𝕜) := by
  by_cases hA : IsSelfAdjoint A
  · simpa only [kroneckerOneStarAlgHom_apply] using
      (StarAlgHom.map_cfc (kroneckerOneStarAlgHom 𝕜 n) f A
        (A.finite_real_spectrum.continuousOn _) continuous_kroneckerOneStarAlgHom hA
        (hA.map _)).symm
  -- Off the self-adjoint matrices both sides are zero; for empty `n` there is only one matrix.
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
  · exact Subsingleton.elim _ _
  have hA' : ¬IsSelfAdjoint (A ⊗ₖ (1 : Matrix n n 𝕜)) := fun h ↦ hA <| by
    ext i j
    simpa [star_eq_conjTranspose, conjTranspose_kronecker] using congr_fun₂ h (i, k) (j, k)
  rw [cfc_apply_of_not_predicate A hA, cfc_apply_of_not_predicate _ hA', zero_kronecker]

/-- The functional calculus commutes with tensoring by the identity on the left. -/
@[simp]
theorem cfc_one_kronecker (f : ℝ → ℝ) (B : Matrix n n 𝕜) :
    cfc f ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ cfc f B := by
  by_cases hB : IsSelfAdjoint B
  · simpa only [oneKroneckerStarAlgHom_apply] using
      (StarAlgHom.map_cfc (oneKroneckerStarAlgHom 𝕜 (m := m) n) f B
        (B.finite_real_spectrum.continuousOn _) continuous_oneKroneckerStarAlgHom hB
        (hB.map _)).symm
  -- Off the self-adjoint matrices both sides are zero; for empty `m` there is only one matrix.
  rcases isEmpty_or_nonempty m with hm | ⟨⟨k⟩⟩
  · exact Subsingleton.elim _ _
  have hB' : ¬IsSelfAdjoint ((1 : Matrix m m 𝕜) ⊗ₖ B) := fun h ↦ hB <| by
    ext i j
    simpa [star_eq_conjTranspose, conjTranspose_kronecker] using congr_fun₂ h (k, i) (k, j)
  rw [cfc_apply_of_not_predicate B hB, cfc_apply_of_not_predicate _ hB', kronecker_zero]

/-- `Matrix.IsHermitian.mul_cfc_log_kronecker` for real diagonal matrices. -/
private theorem mul_cfc_log_diagonal_kronecker_diagonal {l : Type*} {N : Matrix l (m × n) 𝕜}
    (a : m → ℝ) (b : n → ℝ)
    (h : LinearMap.ker ((diagonal fun i ↦ (a i : 𝕜)) ⊗ₖ diagonal fun j ↦ (b j : 𝕜)).mulVecLin ≤
      LinearMap.ker N.mulVecLin) :
    N * cfc Real.log ((diagonal fun i ↦ (a i : 𝕜)) ⊗ₖ diagonal fun j ↦ (b j : 𝕜)) =
      N * (cfc Real.log (diagonal fun i ↦ (a i : 𝕜)) ⊗ₖ (1 : Matrix n n 𝕜) +
        (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log (diagonal fun j ↦ (b j : 𝕜))) := by
  rw [diagonal_kronecker_diagonal] at h ⊢
  simp only [← RCLike.ofReal_mul, cfc_diagonal_ofReal, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_add] at h ⊢
  ext k p
  simp only [mul_diagonal, mul_one, one_mul, ← RCLike.ofReal_add]
  by_cases hp : a p.1 * b p.2 = 0
  · -- Off the support of the product the column of `N` vanishes.
    simp [ker_mulVecLin_diagonal_le_iff.1 h p (by simp [hp]) k]
  · rw [Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]

/-- `Matrix.IsHermitian.mul_cfc_log_kronecker` for two matrices that are diagonalized by given
unitary matrices `V₁` and `V₂`. -/
private theorem mul_cfc_log_kronecker_of_unitary {l : Type*} {A V₁ : Matrix m m 𝕜}
    {B V₂ : Matrix n n 𝕜} (hV₁ : V₁ ∈ unitaryGroup m 𝕜) (hV₂ : V₂ ∈ unitaryGroup n 𝕜)
    {a : m → ℝ} {b : n → ℝ} (hA : V₁ * A * V₁ᴴ = diagonal fun i ↦ (a i : 𝕜))
    (hB : V₂ * B * V₂ᴴ = diagonal fun j ↦ (b j : 𝕜)) {N : Matrix l (m × n) 𝕜}
    (h : LinearMap.ker (A ⊗ₖ B).mulVecLin ≤ LinearMap.ker N.mulVecLin) :
    N * cfc Real.log (A ⊗ₖ B) =
      N * (cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log B) := by
  have hV := (kronecker_mem_unitary hV₁ hV₂).1
  rw [star_eq_conjTranspose] at hV
  have hconj (X : Matrix m m 𝕜) (Y : Matrix n n 𝕜) :
      (V₁ * X * V₁ᴴ) ⊗ₖ (V₂ * Y * V₂ᴴ) = (V₁ ⊗ₖ V₂) * (X ⊗ₖ Y) * (V₁ ⊗ₖ V₂)ᴴ := by
    rw [conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  have hcancel (X : Matrix (m × n) (m × n) 𝕜) :
      N * (V₁ ⊗ₖ V₂)ᴴ * ((V₁ ⊗ₖ V₂) * X * (V₁ ⊗ₖ V₂)ᴴ) = N * X * (V₁ ⊗ₖ V₂)ᴴ := by
    rw [Matrix.mul_assoc N, ← Matrix.mul_assoc (V₁ ⊗ₖ V₂)ᴴ, ← Matrix.mul_assoc (V₁ ⊗ₖ V₂)ᴴ, hV,
      Matrix.one_mul, Matrix.mul_assoc]
  have hker : LinearMap.ker ((V₁ * A * V₁ᴴ) ⊗ₖ (V₂ * B * V₂ᴴ)).mulVecLin ≤
      LinearMap.ker (N * (V₁ ⊗ₖ V₂)ᴴ).mulVecLin := fun v hv ↦ by
    have hv' : (A ⊗ₖ B) *ᵥ ((V₁ ⊗ₖ V₂)ᴴ *ᵥ v) = 0 := by
      simpa only [hconj, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, hV, Matrix.one_mul,
        mulVec_zero] using congrArg ((V₁ ⊗ₖ V₂)ᴴ *ᵥ ·) (LinearMap.mem_ker.1 hv)
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    exact h hv'
  -- The identity for the diagonal matrices, conjugated back.
  have hdiag := mul_cfc_log_diagonal_kronecker_diagonal a b (N := N * (V₁ ⊗ₖ V₂)ᴴ)
    (by rwa [← hA, ← hB])
  have h₁ := hconj (cfc Real.log A) 1
  have h₂ := hconj 1 (cfc Real.log B)
  rw [Matrix.mul_one, ← star_eq_conjTranspose V₂, hV₂.2] at h₁
  rw [Matrix.mul_one, ← star_eq_conjTranspose V₁, hV₁.2] at h₂
  rw [← hA, ← hB, hconj, cfc_mul_mul_conjTranspose hV Real.log_zero, hcancel,
    cfc_mul_mul_conjTranspose (star_eq_conjTranspose V₁ ▸ hV₁.1) Real.log_zero,
    cfc_mul_mul_conjTranspose (star_eq_conjTranspose V₂ ▸ hV₂.1) Real.log_zero, h₁, h₂,
    ← Matrix.add_mul, ← Matrix.mul_add, hcancel] at hdiag
  simpa only [Matrix.mul_assoc, hV, Matrix.mul_one] using congrArg (· * (V₁ ⊗ₖ V₂)) hdiag

/-- **The logarithm of a Kronecker product on its support.** For Hermitian `A` and `B`, possibly
singular, and a matrix `N` whose kernel contains that of `A ⊗ₖ B`,
`N * log (A ⊗ₖ B) = N * (log A ⊗ₖ 1 + 1 ⊗ₖ log B)`. The logarithms are functional calculi of
`Real.log`, with `log 0 = 0` and `log x = log |x|` for negative `x`. -/
theorem IsHermitian.mul_cfc_log_kronecker {l : Type*} {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {N : Matrix l (m × n) 𝕜}
    (h : LinearMap.ker (A ⊗ₖ B).mulVecLin ≤ LinearMap.ker N.mulVecLin) :
    N * cfc Real.log (A ⊗ₖ B) =
      N * (cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log B) :=
  mul_cfc_log_kronecker_of_unitary (star hA.eigenvectorUnitary).property
    (star hB.eigenvectorUnitary).property
    (by simpa [← star_eq_conjTranspose, Function.comp_def] using
      hA.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary)
    (by simpa [← star_eq_conjTranspose, Function.comp_def] using
      hB.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary) h

/-- The logarithm of the Kronecker product of two positive definite matrices is
`log A ⊗ₖ 1 + 1 ⊗ₖ log B`. -/
theorem PosDef.cfc_log_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    cfc Real.log (A ⊗ₖ B) =
      cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log B := by
  have h := hA.1.mul_cfc_log_kronecker hB.1 (N := (1 : Matrix (m × n) (m × n) 𝕜))
    ((ker_mulVecLin_eq_bot_iff.2 fun _ hv ↦
      (hA.kronecker hB).mulVec_injective (hv.trans (mulVec_zero _).symm)).trans_le bot_le)
  simpa only [Matrix.one_mul] using h

/-- A real power of the Kronecker product of two positive definite matrices is the Kronecker
product of their real powers. -/
theorem PosDef.cfc_rpow_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (p : ℝ) :
    cfc (fun x : ℝ ↦ x ^ p) (A ⊗ₖ B) =
      cfc (fun x : ℝ ↦ x ^ p) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ p) B := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (m × n) (m × n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA' := isStrictlyPositive_iff_posDef.2 (hA.kronecker (PosDef.one (n := n)))
  have hB' := isStrictlyPositive_iff_posDef.2 ((PosDef.one (n := m)).kronecker hB)
  rw [← CFC.rpow_eq_cfc_real (isStrictlyPositive_iff_posDef.2 (hA.kronecker hB)).nonneg,
    kronecker_eq_kronecker_one_mul_one_kronecker,
    CFC.mul_rpow_of_commute (commute_kronecker_one_one_kronecker A B) p,
    CFC.rpow_eq_cfc_real hA'.nonneg, CFC.rpow_eq_cfc_real hB'.nonneg, cfc_kronecker_one,
    cfc_one_kronecker, ← mul_kronecker_mul, mul_one, one_mul]

end Matrix
