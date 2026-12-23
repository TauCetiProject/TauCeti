/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.WittBump
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum

/-!
# Witt bumps for an orthogonal sum

Let `J = diag(A, D)` be a block diagonal form on `m ⊕ n`, and let `(γ, k, σ)` be smooth Witt data
with a bump function near the frame `X₀ = (1; 0)` of the first summand (`Matrix.IsWittBump`). For
a `J`-unitary `g`, write `Y' = frameProjectorWith γ J (g X₀) X₀` for the frame that `σ` and `k` are
evaluated at. If `σ Y' ≠ 0`, then `g` is `k Y'` times a block diagonal unitary `diag(c, d)` with
`c ∈ U(A)` and `d ∈ U(D)`.

## Main results

* `Matrix.IsWittBump.exists_mul_fromBlocksGL_eq_of_ne_zero`: the factorization
  `g = k Y' diag(c, d)`.

## Provenance

Adapted from `New.Exchange.exists_unitary_pair_of_frame` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which states it for a diagonal form of signs.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- Let `J = diag(A, D)`, and let `(γ, k, σ)` be Witt data near `X₀ = (1; 0)`. A `J`-unitary `g`
with `σ(Y') ≠ 0`, where `Y' = frameProjectorWith γ J (g X₀) X₀`, is `k(Y')` times `diag(c, d)`
for some `c ∈ U(A)` and `d ∈ U(D)`. Here `A` is invertible because `σ X₀ = 1`. -/
theorem IsWittBump.exists_mul_fromBlocksGL_eq_of_ne_zero {J : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} {γ : Matrix m m 𝕜 → Matrix m m 𝕜}
    {k : Matrix (m ⊕ n) m 𝕜 → unitaryGroupOf J} {σ : Matrix (m ⊕ n) m 𝕜 → ℝ}
    (h : IsWittBump J (fromRows 1 0) γ k σ) (hJ : J = fromBlocks A 0 0 D) (g : unitaryGroupOf J)
    (hσ : σ (frameProjectorWith γ J (((g : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜) *
      fromRows 1 0) * fromRows 1 0) ≠ 0) :
    ∃ (c : unitaryGroupOf A) (d : unitaryGroupOf D),
      ((k (frameProjectorWith γ J (((g : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜) *
          fromRows 1 0) * fromRows 1 0) : unitaryGroupOf J) : GL (m ⊕ n) 𝕜) *
        TauCeti.fromBlocksGL ((c : GL m 𝕜), (d : GL n 𝕜)) = g := by
  subst hJ
  -- The Gram matrix of `X₀` is `A`, which is a unit because `σ X₀ = 1`.
  have hA : IsLeftRegular A := by
    have hu := h.isUnit_gram (Y := fromRows 1 0) (by simp [h.bump_base])
    simpa [conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.mul_assoc,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows] using hu.isRegular.left
  obtain ⟨C, hC, -⟩ := h.exists_eq_mul_mul_of_ne_zero hσ
  -- The first block of columns of `M` is `M X₀`.
  have hX₀ (M : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : M.toCols₁ = M * fromRows 1 0 := by
    rw [← toCols₁_one, ← toCols₁_mul, Matrix.mul_one]
  have hcols := (hX₀ _).trans (hC.trans (congrArg (· * C) (hX₀ _).symm))
  obtain ⟨c, rfl⟩ := unitaryGroupOf.exists_coe_eq_of_toCols₁_eq_toCols₁_mul hcols
  obtain ⟨d, hd⟩ :=
    (unitaryGroupOf.toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom hA _ _ c).1 hcols
  refine ⟨c, d, ?_⟩
  conv_rhs => rw [← hd]
  rw [Subgroup.coe_mul, unitaryGroupOf.coe_fromBlocksHom]

end Matrix
