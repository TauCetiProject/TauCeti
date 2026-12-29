/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Conic
public import TauCeti.Analysis.Normed.Module.ConicProjection
public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reduction of a Lipschitz flow on an ordered invariant set

Suppose all differences of points of an invariant set lie in a closed conic set.
By `IsForwardInvariant.mem_of_isConic`, the velocities lie in the cone too. Thus a linear
projection killing no nonzero vector of the cone preserves nonvanishing of velocities.
In finite dimension, `ContinuousLinearMap.exists_lipschitzWith_flowOfLipschitz_eq_of_isConic`
realizes the dynamics on the image by a globally Lipschitz vector field. In particular
one may project to the quotient by a subspace of codimension `k` that meets the cone only at zero.

This is the reduction of Hirsch and Smith, *Monotone dynamical systems*, Theorem 3.17,
in the setting of Feng, Wang and Wu, *Semiflows monotone with respect to high-rank cones
on a Banach space*, Theorem B (arXiv:1603.05129).
-/

public section

open Set TauCeti
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C L : Set E} {G : E → E} {M : ℝ≥0}

/-- The field on a forward invariant set ordered by a closed cone takes values in the cone. -/
theorem IsForwardInvariant.mem_of_isConic [CompleteSpace E] {hG : LipschitzWith M G}
    (hinv : IsForwardInvariant (flowOfLipschitz G hG) L) (hC : IsClosed C)
    (hcone : IsConic ℝ C) (hL : ∀ a ∈ L, ∀ b ∈ L, a - b ∈ C) {a : E} (ha : a ∈ L) :
    G a ∈ C := by
  have hd := hasDerivAt_flowOfLipschitz hG a 0
  rw [Flow.map_zero_apply] at hd
  refine hd.mem_of_isConic hC hcone ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, Flow.map_zero_apply]
  exact hL _ (hinv (le_of_lt ht) ha) _ ha

namespace ContinuousLinearMap

/-- A linear map intertwining two Lipschitz fields along an invariant set intertwines
their flows there for all real times. -/
theorem map_flowOfLipschitz_eq [CompleteSpace E] [CompleteSpace F] (P : E →L[ℝ] F)
    (hG : LipschitzWith M G) {G' : F → F} {M' : ℝ≥0} (hG' : LipschitzWith M' G')
    (hinv : IsInvariant (flowOfLipschitz G hG) L)
    (hmap : ∀ a ∈ L, G' (P a) = P (G a)) {a : E} (ha : a ∈ L) (t : ℝ) :
    P (flowOfLipschitz G hG t a) = flowOfLipschitz G' hG' t (P a) := by
  let γ := fun s ↦ P (flowOfLipschitz G hG s a)
  have hd (s : ℝ) : HasDerivAt γ (G' (γ s)) s := by
    dsimp only [γ]
    rw [hmap _ (hinv s ha)]
    exact P.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_flowOfLipschitz hG a s)
  simpa only [γ, Flow.map_zero_apply] using eq_flowOfLipschitz hG' hd t

/-- **Reduction of an ordered invariant set.** A continuous linear map whose kernel meets
the cone only at zero embeds the set into the target and transports the flow to that of
a globally Lipschitz field there. The extension off the image need not be unique. -/
theorem exists_lipschitzWith_flowOfLipschitz_eq_of_isConic [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (P : E →L[ℝ] F) (hC : IsClosed C) (hcone : IsConic ℝ C)
    (hP : ∀ v ∈ C, P v = 0 → v = 0) (hG : LipschitzWith M G)
    (hL : ∀ a ∈ L, ∀ b ∈ L, a - b ∈ C) (hinv : IsInvariant (flowOfLipschitz G hG) L) :
    ∃ (M' : ℝ≥0) (G' : F → F) (hG' : LipschitzWith M' G'),
      InjOn P L ∧ (∀ a ∈ L, G' (P a) = P (G a)) ∧
      ∀ a ∈ L, ∀ t : ℝ, P (flowOfLipschitz G hG t a) = flowOfLipschitz G' hG' t (P a) := by
  obtain ⟨K, g, hg, hleft⟩ := P.exists_lipschitzOnWith_leftInvOn_of_isConic hC hcone hP hL
  have hproj := (P.lipschitzWith.comp hG).comp_lipschitzOnWith hg
  obtain ⟨G', hG', heq⟩ := hproj.extend_finite_dimension
  have hmap (a : E) (ha : a ∈ L) : G' (P a) = P (G a) := by
    rw [← heq (mem_image_of_mem P ha), Function.comp_apply, hleft.eq ha, Function.comp_apply]
  exact ⟨_, G', hG', hleft.injOn, hmap, fun _ ha ↦ P.map_flowOfLipschitz_eq hG hG' hinv hmap ha⟩

end ContinuousLinearMap
