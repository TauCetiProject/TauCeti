/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Symmetric

/-!
# Frobenius–Schur indicators of finite-dimensional Hilbert spaces

Every Frobenius–Schur indicator `ν_n(X)`, `n ≥ 1`, of a finite-dimensional Hilbert space `X` is the
trace of the cyclic shift of the `n` factors of `X^⊗n`, which is the Hilbert dimension of `X`. The
formula is stated for the canonical pivotal structure of the symmetric category
`TauCeti.FDHilbertCat 𝕜`, which is the global instance, and for the pivotal structure induced by its
unitary dual functor. The two structures are equal, but not by definition.

For example `ν₂(ℂ²) = 2`, the trace of the flip of `ℂ² ⊗ ℂ²`. The Ng–Schauenburg trichotomy
`TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_zero_or_eq_neg_one` says that `ν₂(V)` is `1`, `0`
or `-1` in a `k`-linear pivotal category with kernels, over an algebraically closed field `k`, if
`V` and `Vᘁ` are simple and `V ⟶ V` is finite-dimensional over `k`. The object `ℂ²` shows that
simplicity cannot be omitted there.

The same formula for vector spaces over an arbitrary field is
`FGModuleCat.frobeniusSchurIndicator_eq_finrank` in `TauCeti.Algebra.Category.FGModuleCat.Pivotal`,
and the proof here is adapted from the proof there.

## Main results

* `TauCeti.FDHilbertCat.trace_tensorPowShiftIso_hom_hom`: the linear trace of the cyclic shift is
  the Hilbert dimension.
* `TauCeti.FDHilbertCat.frobeniusSchurIndicator_eq_finrank`: every Frobenius–Schur indicator is the
  Hilbert dimension, in the canonical pivotal structure.
* `TauCeti.FDHilbertCat.frobeniusSchurIndicator_pivotalCategoryOfUnitaryDual`: the same in the
  pivotal structure induced by the unitary dual functor.

## References

* S.-H. Ng, P. Schauenburg, *Higher Frobenius–Schur indicators for pivotal categories*, in
  *Hopf algebras and generalizations*, Contemp. Math. **441** (2007), 63–90; arXiv:math/0503167,
  Definition 3.1 (the indicators)
-/

public section

open CategoryTheory MonoidalCategory Module

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] (X : FDHilbertCat.{u, u} 𝕜)

/-- The linear trace of the cyclic shift of the `n + 1` factors of `X^⊗(n+1)` is the Hilbert
dimension of `X`.

This is not a simp lemma, because `simp` does not find it, even on its own left side: the carrier of
`tensorPow X (n + 1)` occurs there, and it unfolds to a tensor product of modules. Use `rw`. -/
theorem trace_tensorPowShiftIso_hom_hom (n : ℕ) :
    LinearMap.trace 𝕜 (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜)
      ((tensorPowShiftIso X n).hom.hom : (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜) →L[𝕜]
        (tensorPow X (n + 1) : FDHilbertCat.{u, u} 𝕜)).toLinearMap = finrank 𝕜 X := by
  have h := (trace_eq_trace_smul_id (tensorPowShiftIso X n).hom).symm.trans
    ((TauCeti.trace_tensorPowShiftIso_hom X n).trans (quantumDim_eq_finrank_smul_id X))
  simpa using congrArg (tensorUnitHomLinearEquiv (𝟙_ (FDHilbertCat.{u, u} 𝕜))) h

/-- In the canonical pivotal structure of the symmetric category of finite-dimensional Hilbert
spaces, every Frobenius–Schur indicator `ν_n(X)` is the Hilbert dimension of `X`. -/
@[simp] theorem frobeniusSchurIndicator_eq_finrank (n : ℕ+) :
    frobeniusSchurIndicator 𝕜 X n = finrank 𝕜 X := by
  rw [frobeniusSchurIndicator_eq_trace_rightComp,
    ← LinearMap.trace_conj' _ (tensorUnitHomLinearEquiv (tensorPow X (n.natPred + 1))),
    conj_tensorUnitHomLinearEquiv_rightComp, trace_tensorPowShiftIso_hom_hom]

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- In the pivotal structure induced by the unitary dual functor, every Frobenius–Schur indicator
`ν_n(X)` of a finite-dimensional Hilbert space is its Hilbert dimension. -/
@[simp] theorem frobeniusSchurIndicator_pivotalCategoryOfUnitaryDual (n : ℕ+) :
    frobeniusSchurIndicator 𝕜 X n = finrank 𝕜 X := by
  rw [pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory, frobeniusSchurIndicator_eq_finrank]

end TauCeti.FDHilbertCat
