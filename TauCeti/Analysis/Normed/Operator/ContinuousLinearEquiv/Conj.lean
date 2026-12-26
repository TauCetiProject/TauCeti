/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Conjugating operators by a continuous linear equivalence

Conjugation `T ↦ e ∘ T ∘ e⁻¹` by a continuous linear equivalence `e : E ≃L[𝕜] F`
(`ContinuousLinearEquiv.conjContinuousAlgEquiv`) multiplies operator norms by at most `‖e‖ ‖e⁻¹‖`
(`ContinuousLinearEquiv.norm_conjContinuousAlgEquiv_apply_le`). For a linear isometric equivalence
it preserves them (`LinearIsometryEquiv.norm_conjContinuousAlgEquiv_apply`).

If `e` is linear over a normed `𝕜`-algebra `R`, then conjugation by `e`, with scalars restricted to
`𝕜`, fixes multiplication by every scalar of `R`
(`ContinuousLinearEquiv.conjContinuousAlgEquiv_restrictScalars'_lsmul`). For instance a
complex-linear isomorphism carries the complex structure `v ↦ i v` of a complex normed space, viewed
as a real one, to that of the target.
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugating an operator by a continuous linear equivalence multiplies its norm by at most the
norms of the equivalence and of its inverse: `‖e ∘ T ∘ e⁻¹‖ ≤ ‖e‖ ‖T‖ ‖e⁻¹‖`. -/
theorem norm_conjContinuousAlgEquiv_apply_le (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    ‖e.conjContinuousAlgEquiv T‖ ≤ ‖(e : E →L[𝕜] F)‖ * ‖T‖ * ‖(e.symm : F →L[𝕜] E)‖ := by
  rw [conjContinuousAlgEquiv_apply, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)

variable {R : Type*} [SeminormedRing R] [NormedAlgebra 𝕜 R] [Module R E] [IsBoundedSMul R E]
  [IsScalarTower 𝕜 R E] [Module R F] [IsBoundedSMul R F] [IsScalarTower 𝕜 R F]

/-- Conjugation by an `R`-linear equivalence, with scalars restricted to `𝕜`, fixes multiplication
by every scalar `c : R`. -/
@[simp]
theorem conjContinuousAlgEquiv_restrictScalars'_lsmul (e : E ≃L[R] F) (c : R) :
    (e.restrictScalars' 𝕜).conjContinuousAlgEquiv (ContinuousLinearMap.lsmul 𝕜 R c) =
      ContinuousLinearMap.lsmul 𝕜 R c := by
  ext v
  simp

end ContinuousLinearEquiv
