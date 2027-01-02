/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Conic
public import TauCeti.Analysis.Normed.Module.ConicProjection
public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reduction of a Lipschitz flow on an ordered invariant set

Suppose all differences of points of an invariant set lie in a closed conic set.
By `IsForwardInvariant.mem_of_isConic`, the velocities lie in the cone too. Thus a linear
projection killing no nonzero vector of the cone preserves nonvanishing of velocities.
For a finite-dimensional source,
`ContinuousLinearMap.exists_lipschitzWith_flowOfLipschitz_eq_of_isConic`
realizes the dynamics on the image by a globally Lipschitz field on any Banach target.
In particular one may project to the quotient by a subspace of codimension `k` that meets
the cone only at zero.

This is the reduction of Hirsch and Smith, *Monotone dynamical systems*, Theorem 3.17,
in the setting of Feng, Wang and Wu, *Semiflows monotone with respect to high-rank cones
on a Banach space*, Theorem B (arXiv:1603.05129).
-/

public section

open Set TauCeti
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C L : Set E} {G : E → E} {M : ℝ≥0}

/-- If displacements from `a` in a forward invariant set lie in a closed cone, so does the
velocity at `a`. -/
theorem IsForwardInvariant.mem_of_isConic [CompleteSpace E] {hG : LipschitzWith M G}
    (hinv : IsForwardInvariant (flowOfLipschitz G hG) L) (hC : IsClosed C)
    (hcone : IsConic ℝ C) {a : E} (hL : ∀ b ∈ L, b - a ∈ C) (ha : a ∈ L) :
    G a ∈ C := by
  have hd := hasDerivAt_flowOfLipschitz hG a 0
  rw [Flow.map_zero_apply] at hd
  refine hd.hasDerivWithinAt.mem_of_isConic hC hcone ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Flow.map_zero_apply]
  exact hL _ (hinv (le_of_lt ht) ha)

namespace ContinuousLinearMap

/-- **Reduction of an ordered invariant set.** A continuous linear map whose kernel meets
the cone only at zero embeds the set into the target and transports the flow to that of
a globally Lipschitz field there. The extension off the image need not be unique. -/
theorem exists_lipschitzWith_flowOfLipschitz_eq_of_isConic [FiniteDimensional ℝ E]
    [CompleteSpace F] (P : E →L[ℝ] F) (hC : IsClosed C) (hcone : IsConic ℝ C)
    (hP : ∀ v ∈ C, P v = 0 → v = 0) (hG : LipschitzWith M G)
    (hL : ∀ a ∈ L, ∀ b ∈ L, a - b ∈ C) (hinv : IsInvariant (flowOfLipschitz G hG) L) :
    ∃ (M' : ℝ≥0) (G' : F → F) (hG' : LipschitzWith M' G'),
      InjOn P L ∧ (∀ a ∈ L, G' (P a) = P (G a)) ∧
      ∀ a ∈ L, ∀ t : ℝ, P (flowOfLipschitz G hG t a) = flowOfLipschitz G' hG' t (P a) := by
  obtain ⟨K, g, hg, hleft⟩ := P.exists_lipschitzOnWith_leftInvOn_of_isConic hC hcone hP hL
  obtain ⟨g', hg', heq⟩ := hg.extend_finite_dimension
  let G' := P ∘ G ∘ g'
  have hG' := P.lipschitzWith.comp (hG.comp hg')
  have hmap (a : E) (ha : a ∈ L) : G' (P a) = P (G a) := by
    simp only [G', Function.comp_apply, ← heq (mem_image_of_mem P ha), hleft.eq ha]
  exact ⟨_, G', hG', hleft.injOn, hmap, fun a ha t ↦
    P.map_flowOfLipschitz_eq hG hG' a t (fun s _ ↦ hmap _ (hinv s ha))⟩

end ContinuousLinearMap
