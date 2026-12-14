/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
import TauCeti.LinearAlgebra.Matrix.Block.Submatrix

/-!
# Adapted points on the core of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, along `p`. A point `g ∈ G(s)` adapted to `t ∈ GL_p(𝔸)`, as
given by `TauCeti.IsotropicSplitting.exists_isAdapted`, has, with its columns reordered along a
bijection `e : (p ⊕ p) ⊕ n₀ ≃ n`, the matrix `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) · diag(X, 1)`, where
`X = diag((t⁻¹)*, t) · x_H` with `x_H` the adelic frame of the hyperbolic space `H_p` (so `X = x_H`
at `t = 1`), and `1` is the identity on the core coordinates. This file records that every
`g ∈ G(s)` whose reordered matrix has this form, for any matrix block `X` acting on the
coordinates of `H_p`, sends the embedded core vector `adelicSplitEquiv E e (0, w)` to the adelic
vector `x⁻¹ ι x₀ w` of the core (`TauCeti.IsotropicSplitting.coreVec`). For any `g ∈ G(s)`, the
adelic frames of `D` seen from `g` and scaled by `t` (`TauCeti.IsotropicSplitting.adelicFramesAt`),
moved back by `g`, likewise send the parts `a`, `b`, `w` to `x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)`.

## Main results

* `TauCeti.IsotropicSplitting.smul_adelicSplitEquiv_zero`: `g • (0, w) = x⁻¹ ι x₀ w`.
* `TauCeti.IsotropicSplitting.smul_adelicMulVec_adelicFramesAt`:
  `g • F(a, b, w) = x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)`.

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- Let `g ∈ G(s)` have, with columns reordered by `e : (p ⊕ p) ⊕ n₀ ≃ n`, the matrix
`(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) · diag(X, 1)`, where `X` is a matrix block acting on the coordinates of
`H_p` and `1` is the identity on the core coordinates. Then `g` sends the embedded core vector
`adelicSplitEquiv E e (0, w)` to `x⁻¹ ι x₀ w`. -/
theorem smul_adelicSplitEquiv_zero {g : adelicUnitaryGroup E s} {e : (p ⊕ p) ⊕ n₀ ≃ n}
    {X : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) × Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]}
    (hg₁ : (adelicFrames V V₀ D).1 * fromBlocks X.1 0 0 1 =
      (g.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hg₂ : (adelicFrames V V₀ D).2 * fromBlocks X.2 0 0 1 =
      (g.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • adelicSplitEquiv E e (0, w) = D.coreVec w := by
  rw [adelicFrames_fst_eq_fromCols_infiniteSplitting] at hg₁
  rw [adelicFrames_snd_eq_fromCols_finiteSplitting] at hg₂
  rw [adelicUnitaryGroup.smul_def, adelicSplitEquiv_apply, coreVec_apply]
  refine Prod.ext ?_ ?_
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.fst_zero]
    rw [mulVec_sumElim_zero_comp_symm, submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks hg₁]
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.snd_zero]
    rw [mulVec_sumElim_zero_comp_symm, submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks hg₂]

variable (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])

/-- The adelic frames of `D` seen from `g` and scaled by `t`, moved back by `g`, send the parts
`a`, `b`, `w` to `x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)`. -/
theorem smul_adelicMulVec_adelicFramesAt (a b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • (D.adelicFramesAt g t).adelicMulVec
        (Sum.elim (Sum.elim a.1 b.1) w.1, Sum.elim (Sum.elim a.2 b.2) w.2) =
      D.lVec (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec a) + D.coreVec w +
        D.kVec (Prod.adelicMulVec ((↑t.1 : Matrix p p (InfiniteAdeleRing E)),
          (↑t.2 : Matrix p p 𝔸ᶠ[E])) b) := by
  rw [adelicUnitaryGroup.smul_def, Prod.adelicMulVec_apply, lVec_apply, kVec_apply,
    coreVec_apply, Prod.adelicMulVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, adelicFramesAt_fst, adelicFrames_fst_eq_fromCols_infiniteSplitting,
      Prod.fst_add, mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, ← Prod.fst_mul,
      ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Prod.fst_one, Units.val_one,
      Matrix.one_mul, frameScaling_def, fromCols_mul_fromBlocks, fromCols_mulVec, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_one, Sum.elim_comp_inl, Sum.elim_comp_inr]
    abel
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, adelicFramesAt_snd, adelicFrames_snd_eq_fromCols_finiteSplitting,
      Prod.snd_add, mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, ← Prod.snd_mul,
      ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Prod.snd_one, Units.val_one,
      Matrix.one_mul, frameScaling_def, fromCols_mul_fromBlocks, fromCols_mulVec, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_one, Sum.elim_comp_inl, Sum.elim_comp_inr]
    abel

end IsotropicSplitting

end TauCeti
