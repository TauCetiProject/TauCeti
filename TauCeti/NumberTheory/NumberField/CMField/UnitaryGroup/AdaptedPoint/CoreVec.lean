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
`TauCeti.IsotropicSplitting.exists_isAdapted`, carries the coordinate vectors of `H_p ⊕ V₀`, read
along a bijection `e : (p ⊕ p) ⊕ n₀ ≃ n`, to the adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)`
scaled on `H_p`. This file records that such a `g` carries the core coordinates `(0, w)` to the
adelic vector `x⁻¹ ι x₀ w` of the core (`TauCeti.IsotropicSplitting.coreVec`).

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

/-- If `g ∈ G(s)` carries the coordinate vectors of `X` along `e : (p ⊕ p) ⊕ n₀ ≃ n` to the adelic
frames, `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) diag(X, 1) = g` with columns reordered by `e`, then it carries
the core coordinates `(0, w)` to `x⁻¹ ι x₀ w`. -/
theorem smul_adelicSplitEquiv_zero {g : adelicUnitaryGroup E s} {e : (p ⊕ p) ⊕ n₀ ≃ n}
    {X : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) × Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]}
    (hg₁ : (adelicFrames V V₀ D).1 * fromBlocks X.1 0 0 1 =
      (g.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hg₂ : (adelicFrames V V₀ D).2 * fromBlocks X.2 0 0 1 =
      (g.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • adelicSplitEquiv E e (0, w) = D.coreVec w := by
  have h₁ := congrArg (· *ᵥ Sum.elim (0 : p ⊕ p → InfiniteAdeleRing E) w.1) hg₁
  have h₂ := congrArg (· *ᵥ Sum.elim (0 : p ⊕ p → 𝔸ᶠ[E]) w.2) hg₂
  simp only [submatrix_mulVec_equiv, Function.comp_id,
    adelicFrames_fst_eq_fromCols_infiniteSplitting, adelicFrames_snd_eq_fromCols_finiteSplitting,
    ← mulVec_mulVec, fromBlocks_mulVec, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add] at h₁ h₂
  rw [adelicUnitaryGroup.smul_def, adelicSplitEquiv_apply]
  refine Prod.ext ?_ ?_
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.fst_zero, ← h₁, coreVec_apply]
  · simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec, Prod.snd_zero, ← h₂, coreVec_apply]

end IsotropicSplitting

end TauCeti
