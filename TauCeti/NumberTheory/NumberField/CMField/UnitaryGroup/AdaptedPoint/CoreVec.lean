/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors

/-!
# Adapted points on the core of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, along `p`. An adapted point `g ∈ G(s)`, as given by
`TauCeti.IsotropicSplitting.exists_isAdapted`, has, with its columns reordered along a bijection
`e : (p ⊕ p) ⊕ n₀ ≃ n`, the matrix `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) · diag(X, 1)`: here `X` is a matrix
block acting on the coordinates of `H_p` (for `exists_isAdapted`, the adelic frame of the
hyperbolic space), and `1` is the identity on the core coordinates. This file records that such a
`g` sends the embedded core vector `adelicSplitEquiv E e (0, w)` to the adelic vector `x⁻¹ ι x₀ w`
of the core (`TauCeti.IsotropicSplitting.coreVec`).

## Main results

* `TauCeti.IsotropicSplitting.smul_adelicSplitEquiv_zero`: `g • (0, w) = x⁻¹ ι x₀ w`.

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

omit [DecidableEq n] in
/-- A matrix `G` whose columns, reordered by `e : q ⊕ n₀ ≃ n`, are `(A, B) · diag(X, 1)` sends the
vector with coordinates `0` on `q` and `w` on `n₀`, read along `e`, to `B w`. -/
private theorem mulVec_sumElim_zero_comp_symm {R q : Type*} [Semiring R] [Fintype q]
    {A : Matrix n q R} {B : Matrix n n₀ R} {X : Matrix q q R} {G : Matrix n n R} {e : q ⊕ n₀ ≃ n}
    (h : fromCols A B * fromBlocks X 0 0 1 = G.submatrix id e) (w : n₀ → R) :
    G *ᵥ (Sum.elim 0 w ∘ e.symm) = B *ᵥ w := by
  have h' := congrArg (· *ᵥ Sum.elim (0 : q → R) w) h
  simp only [submatrix_mulVec_equiv, Function.comp_id, ← mulVec_mulVec, fromBlocks_mulVec,
    fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, Matrix.zero_mulVec,
    Matrix.one_mulVec, add_zero, zero_add] at h'
  exact h'.symm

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
    exact mulVec_sumElim_zero_comp_symm hg₁ w.1
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.snd_zero]
    exact mulVec_sumElim_zero_comp_symm hg₂ w.2

end IsotropicSplitting

end TauCeti
