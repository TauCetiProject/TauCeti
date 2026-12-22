/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Density

/-!
# Compactness of Hilbert-space adjoints

Between Hilbert spaces the compact operators are closed under adjoints. Together with the
two-sided ideal property (`IsCompactOperator.mul_left`, `IsCompactOperator.mul_right` in
`TauCeti.Analysis.Normed.Operator.Compact.Basic`), this makes the compact operators on a Hilbert
space a two-sided `*`-ideal. These are the algebraic rules used to manipulate the compactness
conditions in the definition of a Fredholm module, such as compactness of commutators `[F, a]` and
of the defects `(F² - 1) a`. The Banach-space dual of a compact operator is treated separately in
`TauCeti.Analysis.Normed.Operator.Compact.Adjoint`.

The adjoint statement uses approximation numbers: an operator into a Hilbert space is compact
exactly when its approximation numbers tend to zero, and an operator and its adjoint have the same
approximation numbers.

## Main declarations

* `IsCompactOperator.adjoint`: the Hilbert-space adjoint of a compact operator is compact.
* `ContinuousLinearMap.isCompactOperator_adjoint_iff`: `T†` is compact exactly when `T` is.
* `IsCompactOperator.star`: on a Hilbert space, `star T` is compact when `T` is.
* `ContinuousLinearMap.isCompactOperator_star_iff`: `star T` is compact exactly when `T` is.
* `IsCompactOperator.conjStarAlgEquiv`: conjugating by a unitary preserves compactness.
* `IsCompactOperator.tendsto_starProjection_comp_comp`: if orthogonal projections converge
  strongly to the identity, the compressions `P T P'` of a compact operator `T` converge to `T` in
  norm. This is the supremum-gauge case of
  `TauCeti.SymmetricGauge.tendsto_opGauge_sub_starProjection_comp_comp`.
-/

public section

open Filter
open scoped InnerProduct NNReal Topology

namespace IsCompactOperator

section Adjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Compactness of the adjoint.** The Hilbert-space adjoint of a compact operator is compact. -/
theorem adjoint {T : E →L[𝕜] F} (hT : IsCompactOperator T) : IsCompactOperator (T†) := by
  rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue] at hT ⊢
  rwa [funext (ContinuousLinearMap.singularValue_adjoint T)]

/-- On a Hilbert space, the star of a compact operator, its adjoint, is compact. -/
theorem star {T : E →L[𝕜] E} (hT : IsCompactOperator T) : IsCompactOperator ⇑(star T) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact hT.adjoint

/-- Conjugating a compact operator by a unitary `U : E ≃ F` gives a compact operator
`U T U*`. -/
theorem conjStarAlgEquiv {T : E →L[𝕜] E} (hT : IsCompactOperator T) (U : E ≃ₗᵢ[𝕜] F) :
    IsCompactOperator (U.conjStarAlgEquiv T) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_comp]
  exact (hT.comp_clm _).clm_comp _

/-- **Compressions of a compact operator converge in norm.** If the orthogonal projections onto
the closed subspaces `U i` of `E` and `V i` of `F` converge strongly to the identities, then the
compressions `P_{V i} T P_{U i}` of a compact operator `T : E → F` converge to `T` in norm. -/
theorem tendsto_starProjection_comp_comp {ι : Type*} {l : Filter ι} {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {U : ι → Submodule 𝕜 E} {V : ι → Submodule 𝕜 F}
    [∀ i, (U i).HasOrthogonalProjection] [∀ i, (V i).HasOrthogonalProjection]
    (hU : ∀ x, Tendsto (fun i ↦ (U i).starProjection x) l (𝓝 x))
    (hV : ∀ y, Tendsto (fun i ↦ (V i).starProjection y) l (𝓝 y)) :
    Tendsto (fun i ↦ (V i).starProjection ∘L T ∘L (U i).starProjection) l (𝓝 T) := by
  -- The supremum gauge induces the operator norm. In it, compactness of `T` and of `T†` gives the
  -- two strong-to-norm hypotheses of the gauge approximation theorem.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (TauCeti.SymmetricGauge.supGauge.tendsto_opGauge_sub_starProjection_comp_comp (X := T)
      (fun hA hlim ↦ ?_) (fun hA hlim ↦ ?_) hU hV)).congr fun i ↦ ?_
  · simp_rw [TauCeti.SymmetricGauge.opGauge_supGauge]
    exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp
      (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator
        (fun i ↦ by exact_mod_cast hA i) hlim T hT)
  · simp_rw [TauCeti.SymmetricGauge.opGauge_supGauge]
    exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp
      (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator
        (fun i ↦ by exact_mod_cast hA i) hlim _ hT.adjoint)
  · simp [TauCeti.SymmetricGauge.opGauge_supGauge, norm_sub_rev]

end Adjoint

end IsCompactOperator

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator between Hilbert spaces is compact exactly when its adjoint is. -/
@[simp]
theorem isCompactOperator_adjoint_iff {T : E →L[𝕜] F} :
    IsCompactOperator (T†) ↔ IsCompactOperator T :=
  ⟨fun h ↦ by simpa using h.adjoint, IsCompactOperator.adjoint⟩

/-- On a Hilbert space, an operator is compact exactly when its star, its adjoint, is. -/
@[simp]
theorem isCompactOperator_star_iff {T : E →L[𝕜] E} :
    IsCompactOperator ⇑(star T) ↔ IsCompactOperator T := by
  rw [star_eq_adjoint, isCompactOperator_adjoint_iff]

end ContinuousLinearMap
