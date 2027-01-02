/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
public import TauCeti.LinearAlgebra.End.Idempotent

/-!
# Finite-rank orthogonal projections on a real Hilbert space

Rank is additive on orthogonal projections and classifies finite-rank projections
up to partial isometry. The ambient Hilbert space need not have finite dimension.
-/

@[expose] public section
noncomputable section

open Module ContinuousLinearMap

namespace TauCeti.RealKTheory.Virtual

section
variable {𝕜 V W : Type*} [NormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {p q : V →L[𝕜] W}

/-- Sums preserve finite rank even without orthogonality. -/
theorem finiteDimensional_add (_fp : FiniteDimensional 𝕜 p.toLinearMap.range)
    (_fq : FiniteDimensional 𝕜 q.toLinearMap.range) :
    FiniteDimensional 𝕜 (p + q).toLinearMap.range :=
  Submodule.finiteDimensional_of_le (LinearMap.range_add_le p.toLinearMap q.toLinearMap)

/-- Differences preserve finite rank. -/
theorem finiteDimensional_sub (fp : FiniteDimensional 𝕜 p.toLinearMap.range)
    (fq : FiniteDimensional 𝕜 q.toLinearMap.range) :
    FiniteDimensional 𝕜 (p - q).toLinearMap.range := by
  rw [sub_eq_add_neg]
  refine finiteDimensional_add fp ?_
  change FiniteDimensional 𝕜 (-q.toLinearMap).range
  rwa [LinearMap.range_neg]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : E →L[ℝ] E}

variable [CompleteSpace E]

private theorem range_conj_le (u p : E →L[ℝ] E) :
    (u * p * star u).toLinearMap.range ≤ p.toLinearMap.range.map u.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact ⟨p (star u x), ⟨star u x, rfl⟩, rfl⟩

/-- Transport by a bounded operator preserves finite rank. -/
theorem finiteDimensional_conj (u : E →L[ℝ] E)
    (_fp : FiniteDimensional ℝ p.toLinearMap.range) :
    FiniteDimensional ℝ (u * p * star u).toLinearMap.range :=
  Submodule.finiteDimensional_of_le (range_conj_le u p)

/-- The dimensions of the ranges add under orthogonal sum. -/
theorem finrank_add_of_mul_eq_zero (hp : IsStarProjection p) (hq : IsStarProjection q)
    (fp : FiniteDimensional ℝ p.toLinearMap.range) (fq : FiniteDimensional ℝ q.toLinearMap.range)
    (h : p * q = 0) :
    finrank ℝ (p + q).toLinearMap.range =
      finrank ℝ p.toLinearMap.range + finrank ℝ q.toLinearMap.range := by
  have hpq : q * p = 0 := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, star_zero] using
      congrArg star h
  have ip : IsIdempotentElem p.toLinearMap := congrArg ContinuousLinearMap.toLinearMap
    hp.isIdempotentElem.eq
  have iq : IsIdempotentElem q.toLinearMap := congrArg ContinuousLinearMap.toLinearMap
    hq.isIdempotentElem.eq
  have hz : p.toLinearMap * q.toLinearMap = 0 := congrArg ContinuousLinearMap.toLinearMap h
  have hz' : q.toLinearMap * p.toLinearMap = 0 := congrArg ContinuousLinearMap.toLinearMap hpq
  have hd := ip.disjoint_range_of_mul_eq_zero hz
  change finrank ℝ (p.toLinearMap + q.toLinearMap).range = _
  rw [ip.range_add_of_mul_eq_zero iq hz' hz,
    ← Submodule.finrank_sup_add_finrank_inf_eq p.toLinearMap.range q.toLinearMap.range,
    hd.eq_bot, finrank_bot, add_zero]

private theorem finrank_conj_le (u : E →L[ℝ] E)
    (_fp : FiniteDimensional ℝ p.toLinearMap.range) :
    finrank ℝ (u * p * star u).toLinearMap.range ≤ finrank ℝ p.toLinearMap.range :=
  (Submodule.finrank_mono (range_conj_le u p)).trans (Submodule.finrank_map_le _ _)

private theorem partial_isometry_of_equiv (U V : Submodule ℝ E)
    [CompleteSpace U] [CompleteSpace V] (e : U ≃ₗᵢ[ℝ] V) :
    ∃ u : E →L[ℝ] E, star u * u = U.starProjection ∧ u * star u = V.starProjection := by
  let u := V.subtypeL ∘L (e : U →L[ℝ] V) ∘L U.orthogonalProjectionOnto
  have hu : star u = U.subtypeL ∘L (e.symm : V →L[ℝ] U) ∘L V.orthogonalProjectionOnto := by
    simp only [u, star_eq_adjoint, adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto, e.adjoint_eq_symm, comp_assoc]
  refine ⟨u, ?_, ?_⟩
  · rw [hu]
    ext x
    change ↑(e.symm (V.orthogonalProjectionOnto ↑(e (U.orthogonalProjectionOnto x)))) =
      U.starProjection x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply,
      Submodule.starProjection_apply]
  · rw [hu]
    ext x
    change ↑(e (U.orthogonalProjectionOnto ↑(e.symm (V.orthogonalProjectionOnto x)))) =
      V.starProjection x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply,
      Submodule.starProjection_apply]

/-- Two finite-rank orthogonal projections are connected by a partial isometry
if and only if their ranges have equal dimension. -/
theorem exists_partial_isometry_iff (hp : IsStarProjection p) (hq : IsStarProjection q)
    (fp : FiniteDimensional ℝ p.toLinearMap.range) (fq : FiniteDimensional ℝ q.toLinearMap.range) :
    (∃ u : E →L[ℝ] E, star u * u = p ∧ u * star u = q) ↔
      finrank ℝ p.toLinearMap.range = finrank ℝ q.toLinearMap.range := by
  constructor
  · rintro ⟨u, hu, hv⟩
    have e : u * p * star u = q := by
      rw [← hu, ← mul_assoc, hv, mul_assoc, hv, hq.isIdempotentElem.eq]
    have e' : star u * q * star (star u) = p := by
      rw [star_star, ← hv, ← mul_assoc, hu, mul_assoc, hu, hp.isIdempotentElem.eq]
    exact le_antisymm (e' ▸ finrank_conj_le (star u) fq) (e ▸ finrank_conj_le u fp)
  · intro h
    let e := LinearIsometryEquiv.ofFinrankEq h
    have := FiniteDimensional.completeSpace ℝ p.toLinearMap.range
    have := FiniteDimensional.completeSpace ℝ q.toLinearMap.range
    obtain ⟨u, hu, hv⟩ := partial_isometry_of_equiv _ _ e
    obtain ⟨_, hp'⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
    obtain ⟨_, hq'⟩ := isStarProjection_iff_eq_starProjection_range.mp hq
    exact ⟨u, hu.trans hp'.symm, hv.trans hq'.symm⟩

end TauCeti.RealKTheory.Virtual

end
end
