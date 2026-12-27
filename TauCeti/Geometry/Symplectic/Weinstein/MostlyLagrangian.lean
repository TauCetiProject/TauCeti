/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Mostly
public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Symplectic.Weinstein.StableManifold
import TauCeti.Geometry.Symplectic.Weinstein.Subcritical
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The skeleton of a Weinstein manifold is mostly Lagrangian

Let `M` be a Weinstein manifold of dimension `2n`, for a continuous Riemannian metric. Its skeleton
is the union of the stable sets of the finitely many zeros of its Liouville field `Z`, and the
stable set of a zero of index `k` is an embedded isotropic submanifold of dimension `k ≤ n`
(`TauCeti.IsWeinstein.isEmbeddedSubmanifoldWith_setOf_tendsto`). The unstable set of a zero of index
`n` is its **cocore**. This file proves that the skeleton is mostly Lagrangian if the cocores are
closed (`TauCeti.IsWeinstein.isMostlyLagrangian_liouvilleSkeleton`), for instance if they are
properly embedded, which is a generic condition. The stable sets of the zeros of index `n` are then
the Lagrangian part, and those of the zeros of smaller index the lower-dimensional part.

If the cocore of a zero `q` is closed, no other stable set accumulates on the stable set of `q`
(`TauCeti.IsWeinstein.disjoint_closure_setOf_tendsto`), so near its points the skeleton is this
stable set alone. The stable set of `q` then lies in the Lagrangian locus of the skeleton, whatever
the other cocores are (`TauCeti.IsWeinstein.setOf_tendsto_subset_lagrangianLocus`). The stable sets
of the zeros of smaller index may accumulate on each other, so they need not form a stratification
in the sense of `TauCeti.IsSubmanifoldStratification`.

## Main results

* `TauCeti.IsWeinstein.setOf_tendsto_subset_lagrangianLocus`: near the stable set of a zero of index
  `n` with closed cocore, the skeleton is a Lagrangian submanifold.
* `TauCeti.IsWeinstein.isMostlyLagrangian_liouvilleSkeleton`: the skeleton is mostly Lagrangian if
  the cocores are closed.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §1.3 (the skeleton of a Weinstein manifold with properly
  embedded cocores is mostly Lagrangian) and Definition 1.7.
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti.IsWeinstein

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {φ : M → ℝ}
  {p : M}

omit [I.Boundaryless] [T2Space M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The Liouville field of a Weinstein manifold has finitely many zeros. -/
private theorem finite_subtype_eq_zero (h : IsWeinstein σ α Z φ) : Finite {p // Z p = 0} :=
  (h.setOf_eq_zero_eq_criticalPoints ▸ h.finite_criticalPoints : {p | Z p = 0}.Finite).to_subtype

/-- **The Lagrangian part of the skeleton.** On a Weinstein manifold, for a continuous Riemannian
metric, let `p` be a zero of the Liouville field whose Morse index is half the dimension and whose
cocore, the unstable set of `p`, is closed. Then the skeleton is an embedded Lagrangian submanifold
near every point of the stable set of `p`. If `p` is not a zero, its stable set is empty. -/
theorem setOf_tendsto_subset_lagrangianLocus (h : IsWeinstein σ α Z φ) (hσ : σ.IsNondegenerate)
    (hindex : 2 * manifoldMorseIndex I φ p = finrank ℝ E)
    (hcocore : IsClosed {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 p)}) :
    {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} ⊆
      hσ.lagrangianLocus (liouvilleSkeleton Z) := by
  intro x hx
  have hp := h.eq_zero_of_tendsto_flowOf_atTop hx
  have : Nonempty M := ⟨p⟩
  have := h.isProperMap.finiteDimensional_of_manifold I
  have := h.finite_subtype_eq_zero
  obtain ⟨f, hf, hrange⟩ := h.exists_isIsotropicEmbedding hσ hp
  have hL := (hf.isIsotropicMap.isLagrangianEmbedding_of_finrank hf.isSmoothEmbedding
    (by rwa [finrank_euclideanSpace_fin])).isEmbeddedSubmanifoldWith_range
  rw [hrange] at hL
  rw [h.liouvilleSkeleton_eq_biUnion, biUnion_eq_iUnion]
  exact hL.subset_submanifoldLocus_iUnion (i := (⟨p, hp⟩ : {p | Z p = 0}))
    (S := fun q : {p | Z p = 0} ↦ {x | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 (q : M))})
    (fun q hq ↦ h.disjoint_closure_setOf_tendsto (Subtype.coe_ne_coe.2 hq) hcocore) hx

/-- **The skeleton of a Weinstein manifold with closed cocores is mostly Lagrangian.** On a
Weinstein manifold, for a continuous Riemannian metric, let the cocores, the unstable sets of the
zeros of the Liouville field whose Morse index is half the dimension, be closed, for instance the
images of proper embeddings. Then the skeleton is the union of a Lagrangian submanifold of the
complement of a closed set `C` and of `C`, which is contained in the image of a smooth map from a
second-countable manifold of dimension less than half that of `M`. -/
theorem isMostlyLagrangian_liouvilleSkeleton (h : IsWeinstein σ α Z φ) (hσ : σ.IsNondegenerate)
    (hcocore : ∀ q, Z q = 0 → 2 * manifoldMorseIndex I φ q = finrank ℝ E →
      IsClosed {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)}) :
    hσ.IsMostlyLagrangian (liouvilleSkeleton Z) := by
  cases isEmpty_or_nonempty M
  · exact eq_empty_of_isEmpty (liouvilleSkeleton Z) ▸ isMostlySubmanifold_empty I _ _
  have := h.isProperMap.finiteDimensional_of_manifold I
  have := h.isProperMap.sigmaCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := h.finite_subtype_eq_zero
  obtain ⟨W, hW⟩ := h.exists_isLiouvilleCompletion
  have hclosed := (hW.isCompact_liouvilleSkeleton h.interior_eq).isClosed
  rw [SmoothTwoForm.IsNondegenerate.isMostlyLagrangian_iff_isIsotropic]
  rw [h.liouvilleSkeleton_eq_biUnion, biUnion_eq_iUnion] at hclosed ⊢
  refine isMostlySubmanifold_iUnion
    (fun q ↦ h.isEmbeddedSubmanifoldWith_setOf_tendsto hσ (q : M)) hclosed
    (fun q _ ↦ ?_) fun q r hq hrq ↦
      h.disjoint_closure_setOf_tendsto (Subtype.coe_ne_coe.2 hrq) (hcocore q q.property ?_)
  · have := h.two_mul_manifoldMorseIndex_le_finrank q.property
    omega
  · have := (hσ.symplecticFormAt (q : M)).even_finrank
    rw [finrank_tangentSpace] at this
    rw [hq, Nat.two_mul_div_two_of_even this]

end TauCeti.IsWeinstein
