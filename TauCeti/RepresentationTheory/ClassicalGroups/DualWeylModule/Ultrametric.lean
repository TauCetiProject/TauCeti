/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Ultrametric sup-norm bounds for Schur matrices

Over an ultrametric seminormed commutative ring `R` with `‖1‖ = 1`, the closed unit ball
`Subring.unitClosedBall R` is a subring of `R`. Since `TauCeti.DualWeylModule.schurMatrix`
commutes with base change along ring homomorphisms (`schurMatrix_map`), every matrix `z` with
entries of norm at most `1` has Schur matrix with entries of norm at most `1`, so `schurMatrix μ z`
acts as a sup-norm contraction on `BoundedSSYT N μ → R`.

## Main results

* `TauCeti.DualWeylModule.norm_schurMatrix_apply_le_one`: if `‖z a b‖ ≤ 1` for all `a, b`, then
  `‖schurMatrix μ z T U‖ ≤ 1` for all `T, U`.
* `TauCeti.DualWeylModule.norm_schurMatrix_mulVec_le`: if `‖z a b‖ ≤ 1` for all `a, b`, then
  `‖schurMatrix μ z *ᵥ ξ‖ ≤ ‖ξ‖`.
* `TauCeti.DualWeylModule.norm_submatrix_schurMatrix_mulVec_le`: the same sup-norm contraction
  with full columns of height `N` split off via `BoundedSSYT.fullColumnsEquiv`.
* `TauCeti.DualWeylModule.norm_prod_schurMatrix_mulVec_le`: the multi-place Kronecker-product
  contraction `‖(Matrix.of fun T U ↦ ∏ τ, schurMatrix (μ τ) (z τ) (T τ) (U τ)) *ᵥ ξ‖ ≤ ‖ξ‖`.

## Provenance

Adapted and generalized from `New.Rows.norm_schur_mulVec_le` in `src/Lib/GLn/Dual.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from a field with an ultrametric absolute value to any ultrametric seminormed
commutative ring with `‖1‖ = 1` and rectangular matrices.
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
variable {N N' : ℕ} {μ : YoungDiagram}

/-- If every entry of `z` has norm at most `1` in an ultrametric seminormed commutative ring with
`‖1‖ = 1`, then every entry of `schurMatrix μ z` has norm at most `1`. -/
theorem norm_schurMatrix_apply_le_one {z : Matrix (Fin N') (Fin N) R} (hz : ∀ a b, ‖z a b‖ ≤ 1)
    (T : BoundedSSYT N' μ) (U : BoundedSSYT N μ) :
    ‖schurMatrix μ z T U‖ ≤ 1 := by
  let z₀ : Matrix (Fin N') (Fin N) (Subring.unitClosedBall R) :=
    Matrix.of fun a b ↦ ⟨z a b, Subring.mem_unitClosedBall.mpr (hz a b)⟩
  have hz_eq : z = z₀.map (Subring.unitClosedBall R).subtype := by
    ext a b
    rfl
  rw [hz_eq, schurMatrix_map μ (Subring.unitClosedBall R).subtype]
  exact Subring.mem_unitClosedBall.mp (schurMatrix μ z₀ T U).property

/-- **Ultrametric contraction for Schur matrices.** If every entry of `z` has norm at most `1`,
then `schurMatrix μ z` does not increase the sup norm of any vector `ξ`. -/
theorem norm_schurMatrix_mulVec_le {z : Matrix (Fin N') (Fin N) R} (hz : ∀ a b, ‖z a b‖ ≤ 1)
    (ξ : BoundedSSYT N μ → R) :
    ‖schurMatrix μ z *ᵥ ξ‖ ≤ ‖ξ‖ := by
  simpa only [one_mul] using
    Matrix.norm_mulVec_le_of_norm_le zero_le_one (norm_schurMatrix_apply_le_one hz) ξ

/-- **Ultrametric contraction for Schur matrices with full columns split off.** If `ν` is `μ`
with `d` columns of full height `N` prepended and `‖z a b‖ ≤ 1` for all `a, b`, then the
full-column submatrix of `schurMatrix ν z` does not increase the sup norm of any vector `ξ`. -/
theorem norm_submatrix_schurMatrix_mulVec_le {ν : YoungDiagram} {d : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {z : Matrix (Fin N') (Fin N) R}
    (hz : ∀ a b, ‖z a b‖ ≤ 1) (ξ : BoundedSSYT N μ → R) :
    ‖(schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ‖ ≤ ‖ξ‖ := by
  simpa only [one_mul] using Matrix.norm_mulVec_le_of_norm_le
    (M := (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm) zero_le_one
    (fun T U ↦ by simpa only [submatrix_apply, id] using norm_schurMatrix_apply_le_one hz T _) ξ

/-- **Multi-place ultrametric contraction for Schur matrices.** Over a finite family of places `Φ`,
if every matrix `z τ` has entries of norm at most `1`, then the Kronecker product of the Schur
matrices `schurMatrix (μ τ) (z τ)` does not increase the sup norm of any vector `ξ`. -/
theorem norm_prod_schurMatrix_mulVec_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N' N : Φ → ℕ}
    {μ : Φ → YoungDiagram} {z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    (hz : ∀ τ a b, ‖z τ a b‖ ≤ 1) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ‖(Matrix.of fun (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ, BoundedSSYT (N τ) (μ τ)) ↦
        ∏ τ, schurMatrix (μ τ) (z τ) (T τ) (U τ)) *ᵥ ξ‖ ≤ ‖ξ‖ := by
  have hentry (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
      ‖∏ τ, schurMatrix (μ τ) (z τ) (T τ) (U τ)‖ ≤ 1 := by
    calc ‖∏ τ, schurMatrix (μ τ) (z τ) (T τ) (U τ)‖
        ≤ ∏ τ, ‖schurMatrix (μ τ) (z τ) (T τ) (U τ)‖ := TauCeti.norm_prod_le_prod_norm _ _
      _ ≤ ∏ _τ : Φ, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun τ _ ↦ norm_schurMatrix_apply_le_one (hz τ) (T τ) (U τ))
      _ = 1 := Finset.prod_const_one
  simpa only [one_mul] using Matrix.norm_mulVec_le_of_norm_le
    (M := Matrix.of fun (T : ∀ τ, BoundedSSYT (N' τ) (μ τ))
      (U : ∀ τ, BoundedSSYT (N τ) (μ τ)) ↦ ∏ τ, schurMatrix (μ τ) (z τ) (T τ) (U τ))
    zero_le_one hentry ξ

end DualWeylModule

end TauCeti
