/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.Normed.Operator.Compact.FunctionalCalculus

/-!
# Compact perturbations and the polar factor

Let `S` be a bounded operator between real or complex Hilbert spaces and `p`, `q` orthogonal
projections with `ker S = ker p` and `closure (range S) = range q`. If `S† S - p` is compact,
then `S` is a compact perturbation of a partial isometry from `p` to `q`. Its polar factor `U`
works since `U - S = U (p - |S|)` and `p - |S|` is compact.
-/

public section

open ContinuousLinearMap

namespace IsStarProjection

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {p : H →L[𝕜] H} {q : K →L[𝕜] K}

/-- If `S` has kernel `ker p` and its range is dense in `range q`, compactness of `S† S - p`
makes `S` a compact perturbation of a partial isometry with initial projection `p` and final
projection `q`. -/
theorem exists_adjoint_comp_self_eq_and_comp_adjoint_eq_and_isCompactOperator_sub
    {S : H →L[𝕜] K} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hker : S.ker = p.ker) (hrange : S.range.topologicalClosure = q.range)
    (hS : IsCompactOperator (adjoint S ∘L S - p)) :
    ∃ u : H →L[𝕜] K, adjoint u ∘L u = p ∧ u ∘L adjoint u = q ∧ IsCompactOperator (u - S) := by
  obtain ⟨_, hp'⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  obtain ⟨_, hq'⟩ := isStarProjection_iff_eq_starProjection_range.mp hq
  have hperp : S.ker = p.rangeᗮ := by
    rw [hker, ← Submodule.ker_starProjection p.range, ← hp']
  have huu : adjoint S.polarFactor ∘L S.polarFactor = p := by
    rw [adjoint_polarFactor_comp_polarFactor]
    simp only [hperp, Submodule.orthogonal_orthogonal, ← hp']
  have huu' : S.polarFactor ∘L adjoint S.polarFactor = q := by
    rw [polarFactor_comp_adjoint_polarFactor]
    simp only [hrange, ← hq']
  refine ⟨S.polarFactor, huu, huu', ?_⟩
  have hup : S.polarFactor ∘L p = S.polarFactor := by
    rw [← huu]
    exact S.isPartialIsometry_polarFactor.comp_adjoint_comp
  have hmod := hS.modulus_sub_of_adjoint_comp_self_sub
    (by rw [← mul_def, hp.isIdempotentElem.eq, sub_self]; exact isCompactOperator_zero)
  have h : S.polarFactor - S = -(S.polarFactor ∘L (S.modulus - p)) := by
    rw [comp_sub, hup, polarFactor_comp_modulus, neg_sub]
  rw [h]
  exact (hmod.clm_comp S.polarFactor).neg

end IsStarProjection
