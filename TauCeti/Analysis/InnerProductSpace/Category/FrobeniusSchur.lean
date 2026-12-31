/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Symmetric

/-!
# Frobenius–Schur indicators of finite-dimensional Hilbert spaces

In the pivotal structure induced by the unitary dual functor of `TauCeti.FDHilbertCat 𝕜`, the
indicator `ν_n(X)` is the trace of the cyclic shift of the `n` factors of `X^⊗n`, which is the
Hilbert dimension of `X`, for every `n ≥ 1`. For example `ν₂(ℂ²) = 2`, the trace of the flip of
`ℂ² ⊗ ℂ²`. For simple objects of a category over an algebraically closed field the second indicator
is `0`, `1` or `-1`, so this shows that simplicity cannot be omitted there.

The same formula for vector spaces over an arbitrary field, in the canonical pivotal structure of a
symmetric category, is `FGModuleCat.frobeniusSchurIndicator_eq_finrank`.

## Main results

* `TauCeti.FDHilbertCat.trace_tensorPowShiftIso_hom_hom`: the linear trace of the cyclic shift is
  the Hilbert dimension.
* `TauCeti.FDHilbertCat.frobeniusSchurIndicator_eq_finrank`: every Frobenius–Schur indicator is the
  Hilbert dimension.
-/

public section

open CategoryTheory MonoidalCategory Module

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] (X : FDHilbertCat.{u, u} 𝕜)

/-- The linear trace of the cyclic shift of the `n + 1` factors of `X^⊗(n+1)` is the Hilbert
dimension of `X`. -/
theorem trace_tensorPowShiftIso_hom_hom (n : ℕ) :
    LinearMap.trace 𝕜 (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜)
      ((tensorPowShiftIso X n).hom.hom : (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜) →L[𝕜]
        (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜)).toLinearMap = finrank 𝕜 X := by
  have hf := rightTrace_eq_trace_smul_id (tensorPowShiftIso X n).hom
  have hX := rightDim_eq_finrank_smul_id X
  rw [pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory] at hf hX
  rw [← trace_eq_rightTrace, TauCeti.trace_tensorPowShiftIso_hom, quantumDim_eq_rightDim, hX] at hf
  simpa using congrArg (tensorUnitHomLinearEquiv (𝟙_ (FDHilbertCat.{u, u} 𝕜))) hf.symm

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- In the pivotal structure induced by the unitary dual functor, every Frobenius–Schur indicator
`ν_n(X)` of a finite-dimensional Hilbert space is its Hilbert dimension. -/
@[simp] theorem frobeniusSchurIndicator_eq_finrank (n : ℕ+) :
    frobeniusSchurIndicator 𝕜 X n = finrank 𝕜 X := by
  rw [pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory,
    frobeniusSchurIndicator_eq_trace_rightComp,
    ← LinearMap.trace_conj' _ (tensorUnitHomLinearEquiv (tensorPow X (n.natPred + 1))),
    conj_tensorUnitHomLinearEquiv_rightComp, trace_tensorPowShiftIso_hom_hom]

end TauCeti.FDHilbertCat
