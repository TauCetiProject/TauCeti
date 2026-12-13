/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.Analysis.Matrix.Ultra.Integral
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Ultrametric sup-norm bounds for Schur matrices

Over an ultrametric seminormed commutative ring `R` with `‖1‖ = 1`, the closed unit ball
`Subring.unitClosedBall R` is a subring of `R`. Since `TauCeti.DualWeylModule.schurMatrix`
commutes with base change along ring homomorphisms (`schurMatrix_map`), every matrix `z` with
entries of norm at most `1` has Schur matrix with entries of norm at most `1`, so `schurMatrix μ z`
acts as a sup-norm contraction on `BoundedSSYT N μ → R`.
For the determinant-twisted product representation, left multiplication of the inputs by
changes of basis over the closed unit ball preserves the coordinate sup norm. In particular,
right translation of an adelic point by an integral change of basis acts this way on its inverse.

## Main results

* `TauCeti.DualWeylModule.norm_schurMatrix_apply_le_one`: if `‖z a b‖ ≤ 1` for all `a, b`, then
  `‖schurMatrix μ z T U‖ ≤ 1` for all `T, U`.
* `TauCeti.DualWeylModule.norm_schurMatrix_mulVec_le`: if `‖z a b‖ ≤ 1` for all `a, b`, then
  `‖schurMatrix μ z *ᵥ ξ‖ ≤ ‖ξ‖`.
* `TauCeti.DualWeylModule.norm_submatrix_schurMatrix_mulVec_le`: the same sup-norm contraction
  for any reindexed submatrix `(schurMatrix μ z).submatrix f g`.
* `TauCeti.DualWeylModule.norm_kroneckerPi_schurMatrix_mulVec_le`: the multi-place
  Kronecker-product contraction `‖kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ ξ‖ ≤ ‖ξ‖`.
* `TauCeti.DualWeylModule.norm_prodSchurRep_map_unitClosedBall_mul_mulVec`: invariance of the
  coordinate sup norm under left multiplication of the inputs by integral changes of basis.

## Provenance

Adapted and generalized from `New.Rows.norm_schur_mulVec_le` in `src/Lib/GLn/Dual.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from a field with an ultrametric absolute value to any ultrametric seminormed
commutative ring with `‖1‖ = 1` and rectangular matrices.

The gauge invariance is used in `New.IsShort.sub_translate` in
[lsernau/grh-lean, New/UpperBound/Size/ShortColumns.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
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

/-- **Ultrametric contraction for reindexed Schur matrices.** If every entry of `z` has norm at
most `1`, then any reindexed submatrix `(schurMatrix μ z).submatrix f g` does not increase the
sup norm of any vector `ξ`. -/
theorem norm_submatrix_schurMatrix_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    {z : Matrix (Fin N') (Fin N) R} (hz : ∀ a b, ‖z a b‖ ≤ 1)
    (f : α → BoundedSSYT N' μ) (g : β → BoundedSSYT N μ) (ξ : β → R) :
    ‖(schurMatrix μ z).submatrix f g *ᵥ ξ‖ ≤ ‖ξ‖ := by
  simpa only [one_mul] using Matrix.norm_mulVec_le_of_norm_le
    (M := (schurMatrix μ z).submatrix f g) zero_le_one
    (fun T U ↦ norm_schurMatrix_apply_le_one hz (f T) (g U)) ξ

/-- **Ultrametric contraction for Schur matrices.** If every entry of `z` has norm at most `1`,
then `schurMatrix μ z` does not increase the sup norm of any vector `ξ`. -/
theorem norm_schurMatrix_mulVec_le {z : Matrix (Fin N') (Fin N) R} (hz : ∀ a b, ‖z a b‖ ≤ 1)
    (ξ : BoundedSSYT N μ → R) :
    ‖schurMatrix μ z *ᵥ ξ‖ ≤ ‖ξ‖ :=
  norm_submatrix_schurMatrix_mulVec_le hz id id ξ

/-- **Multi-place ultrametric contraction for Schur matrices.** Over a finite family of places `Φ`,
if every matrix `z τ` has entries of norm at most `1`, then the Kronecker product
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ))` does not increase the sup norm of any vector
`ξ`. -/
theorem norm_kroneckerPi_schurMatrix_mulVec_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N' N : Φ → ℕ} {μ : Φ → YoungDiagram} {z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    (hz : ∀ τ a b, ‖z τ a b‖ ≤ 1) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ‖kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ ξ‖ ≤ ‖ξ‖ := by
  simpa only [one_mul] using Matrix.norm_mulVec_le_of_norm_le zero_le_one
    (fun T U ↦ by
      rw [kroneckerPi_apply]
      exact TauCeti.norm_prod_le_one fun τ _ ↦ norm_schurMatrix_apply_le_one (hz τ) (T τ) (U τ)) ξ

/-- Left multiplication of the inputs by changes of basis over the closed unit ball preserves
the coordinate sup norm in the determinant-twisted product Schur representation. -/
theorem norm_prodSchurRep_map_unitClosedBall_mul_mulVec {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {n : Φ → ℕ} (μ : Φ → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT (n τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, GL (Fin (n τ)) (Subring.unitClosedBall R))
    (g : ∀ τ, GL (Fin (n τ)) R) (ξ : (∀ τ, BoundedSSYT (n τ) (μ τ)) → R) :
    ‖(prodSchurRep μ e (fun τ ↦ Matrix.GeneralLinearGroup.map (Subring.unitClosedBall R).subtype
      (u τ) * g τ)).val *ᵥ ξ‖ = ‖(prodSchurRep μ e g).val *ᵥ ξ‖ := by
  simp only [coe_prodSchurRep_eq_kroneckerPi, map_mul, Units.val_mul, schurRep_map,
    kroneckerPi_mul, ← mulVec_mulVec]
  exact norm_kroneckerPi_mulVec_map_unitClosedBall (fun τ ↦ schurRep (μ τ) (e τ) (u τ)) _

end DualWeylModule

end TauCeti
