/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Holomorphic hulls on Stein manifolds and in complex normed spaces

This file computes the holomorphic hull `TauCeti.mholomorphicHull` for basic geometric subsets of
Stein manifolds and of complex normed spaces.

On any Stein manifold `M`, global holomorphic functions separate points, so shifting a separating
function by its value at `a` shows that the holomorphic hull of a singleton `{a}` is `{a}` itself
(`TauCeti.mholomorphicHull_singleton`).

In an arbitrary complex normed space `E` (with no finite-dimensionality or completeness
assumption), geometric Hahn–Banach separation produces for each point outside `closedConvexHull ℝ K`
a continuous complex-linear functional whose real part strictly separates the point from the closed
real convex hull; composing with the complex exponential shows that
`mholomorphicHull 𝓘(ℂ, E) K ⊆ closedConvexHull ℝ K`
(`TauCeti.mholomorphicHull_subset_closedConvexHull`). Consequently, every closed real-convex set
equals its holomorphic hull (`Convex.mholomorphicHull_eq`), including all closed balls
(`TauCeti.mholomorphicHull_closedBall`) and finite products of closed balls such as closed
polydiscs (`TauCeti.mholomorphicHull_pi_closedBall`). Conversely, when `E` is nontrivial, the
maximum modulus principle on open balls shows that the holomorphic hull of any sphere is the
corresponding closed ball (`TauCeti.mholomorphicHull_sphere`).

The planar hull comparisons `TauCeti.holomorphicHull_subset_closedConvexHull`,
`IsCompact.holomorphicHull_subset_convexHull`, and `Convex.holomorphicHull_eq_inter` follow by
specializing to `ℂ` and restricting the domain. In particular, the entire holomorphic hull of the
real axis is the real axis itself (`TauCeti.holomorphicHull_univ_range_ofReal`).

## Main results

* `TauCeti.mholomorphicHull_singleton`: on a Stein manifold, `mholomorphicHull I {a} = {a}`.
* `TauCeti.mholomorphicHull_subset_closedConvexHull`: in a complex normed space `E`,
  `mholomorphicHull 𝓘(ℂ, E) K ⊆ closedConvexHull ℝ K`.
* `Convex.mholomorphicHull_eq`: a closed real-convex set `K ⊆ E` satisfies
  `mholomorphicHull 𝓘(ℂ, E) K = K`.
* `TauCeti.mholomorphicHull_closedBall` and `TauCeti.mholomorphicHull_pi_closedBall`: closed balls
  and finite products of closed balls equal their holomorphic hulls.
* `TauCeti.mholomorphicHull_sphere`: in a nontrivial complex normed space `E`,
  `mholomorphicHull 𝓘(ℂ, E) (Metric.sphere a r) = Metric.closedBall a r` for every `r : ℝ`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §2.7 and
  §5.1.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §6.
-/

public section

open Metric Set
open scoped Manifold

namespace TauCeti

section SteinManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a Stein manifold, the holomorphic hull of a singleton is the singleton itself. -/
@[simp]
theorem mholomorphicHull_singleton [IsSteinManifold I M] (a : M) :
    mholomorphicHull I {a} = {a} := by
  refine subset_antisymm (fun x hx ↦ by_contra fun hxa ↦ ?_)
    ((mholomorphicHull I).le_closure _)
  rw [mem_singleton_iff] at hxa
  obtain ⟨f, hf, hne⟩ := IsSteinManifold.exists_mdifferentiable_apply_ne (I := I) hxa
  have hg : MDifferentiable I 𝓘(ℂ) (fun y ↦ f y - f a) :=
    (mdifferentiable_iff_differentiable.2
      (differentiable_id.sub (differentiable_const (f a)))).comp hf
  have hle := norm_le_of_mem_mholomorphicHull hx hg (B := 0) (by simp)
  exact sub_ne_zero.2 hne (norm_le_zero_iff.1 hle)

end SteinManifold

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In a complex normed space, the holomorphic hull of any subset lies in its closed real convex
hull. -/
theorem mholomorphicHull_subset_closedConvexHull (K : Set E) :
    mholomorphicHull 𝓘(ℂ, E) K ⊆ closedConvexHull ℝ K := by
  -- Separate an outside point by the real part of a continuous complex-linear functional `l`
  -- and test hull membership against the entire function `w ↦ exp (l w)`.
  intro x hx
  by_contra hxK
  obtain ⟨l, u, hlK, hlx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    convex_closedConvexHull isClosed_closedConvexHull hxK
  have hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun w ↦ Complex.exp (l w)) :=
    mdifferentiable_iff_differentiable.2 (Complex.differentiable_exp.comp l.differentiable)
  have hbound : ∀ w ∈ K, ‖Complex.exp (l w)‖ ≤ Real.exp u := fun w hw ↦ by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (hlK w (subset_closedConvexHull hw)).le
  have hle := norm_le_of_mem_mholomorphicHull hx hf hbound
  rw [Complex.norm_exp, Real.exp_le_exp] at hle
  exact hlx.not_ge hle

/-- A closed real-convex subset of a complex normed space equals its holomorphic hull. -/
theorem _root_.Convex.mholomorphicHull_eq {K : Set E} (hc : Convex ℝ K)
    (hK : IsClosed K) : mholomorphicHull 𝓘(ℂ, E) K = K :=
  subset_antisymm
    ((mholomorphicHull_subset_closedConvexHull K).trans (closedConvexHull_min Subset.rfl hc hK))
    ((mholomorphicHull 𝓘(ℂ, E)).le_closure _)

/-- In a complex normed space, the holomorphic hull of any closed ball is the closed ball
itself. -/
@[simp]
theorem mholomorphicHull_closedBall (a : E) (r : ℝ) :
    mholomorphicHull 𝓘(ℂ, E) (Metric.closedBall a r) = Metric.closedBall a r :=
  (convex_closedBall a r).mholomorphicHull_eq isClosed_closedBall

/-- In a nontrivial complex normed space, the holomorphic hull of a sphere of any real radius is
the corresponding closed ball. -/
@[simp]
theorem mholomorphicHull_sphere [Nontrivial E] (a : E) (r : ℝ) :
    mholomorphicHull 𝓘(ℂ, E) (Metric.sphere a r) = Metric.closedBall a r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [Metric.sphere_zero, ← Metric.closedBall_zero, mholomorphicHull_closedBall]
  refine subset_antisymm
    (((mholomorphicHull 𝓘(ℂ, E)).monotone Metric.sphere_subset_closedBall).trans_eq
      (mholomorphicHull_closedBall a r)) fun x hx ↦ ?_
  rw [mem_mholomorphicHull_iff]
  intro f hf B hB
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball a r) isBounded_ball
    (mdifferentiable_iff_differentiable.1 hf).diffContOnCl (by rwa [frontier_ball a hr])
    ((closure_ball a hr).symm ▸ hx)

end NormedSpace

/-- In a finite product of complex normed spaces, the holomorphic hull of a product of closed balls
(in particular, a closed polydisc in `ι → ℂ`) is the product itself. -/
@[simp]
theorem mholomorphicHull_pi_closedBall {ι : Type*} {F : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)] (a : ∀ i, F i) (r : ι → ℝ) :
    mholomorphicHull 𝓘(ℂ, ∀ i, F i) (Set.pi Set.univ fun i ↦ Metric.closedBall (a i) (r i)) =
      Set.pi Set.univ fun i ↦ Metric.closedBall (a i) (r i) :=
  (convex_pi fun i _ ↦ convex_closedBall (a i) (r i)).mholomorphicHull_eq
    (isClosed_set_pi fun _ _ ↦ isClosed_closedBall)

/-! ### Convex hull comparison -/

/-- The `Ω`-holomorphic hull of any set lies in its closed real convex hull. -/
theorem holomorphicHull_subset_closedConvexHull (Ω K : Set ℂ) :
    holomorphicHull Ω K ⊆ closedConvexHull ℝ K :=
  (holomorphicHull_mono_left (subset_univ Ω)).trans
    ((mholomorphicHull_eq_holomorphicHull_univ K).symm ▸ mholomorphicHull_subset_closedConvexHull K)

/-- For compact `K ⊆ ℂ`, the `Ω`-holomorphic hull of `K` lies in its ordinary convex hull
`convexHull ℝ K`. -/
theorem _root_.IsCompact.holomorphicHull_subset_convexHull {Ω K : Set ℂ} (hK : IsCompact K) :
    holomorphicHull Ω K ⊆ convexHull ℝ K := by
  have hcl : closedConvexHull ℝ K = convexHull ℝ K := by
    rw [closedConvexHull_eq_closure_convexHull, (hK.convexHull (𝕜 := ℝ)).isClosed.closure_eq]
  exact hcl ▸ holomorphicHull_subset_closedConvexHull Ω K

/-- For a closed real-convex set `K ⊆ ℂ`, the `Ω`-holomorphic hull of `K` is `K ∩ Ω`. -/
theorem _root_.Convex.holomorphicHull_eq_inter {Ω K : Set ℂ} (hconv : Convex ℝ K)
    (hcl : IsClosed K) :
    TauCeti.holomorphicHull Ω K = K ∩ Ω :=
  Subset.antisymm
    (subset_inter
      ((holomorphicHull_mono_left (subset_univ Ω)).trans_eq
        ((mholomorphicHull_eq_holomorphicHull_univ K).symm.trans (hconv.mholomorphicHull_eq hcl)))
      (holomorphicHull_subset_left Ω K))
    (inter_subset_holomorphicHull Ω K)

/-- For a closed real-convex set `K ⊆ Ω`, the `Ω`-holomorphic hull of `K` is `K` itself. -/
theorem _root_.Convex.holomorphicHull_eq {Ω K : Set ℂ} (hconv : Convex ℝ K) (hcl : IsClosed K)
    (hKΩ : K ⊆ Ω) :
    TauCeti.holomorphicHull Ω K = K := by
  rw [hconv.holomorphicHull_eq_inter hcl, inter_eq_left.mpr hKΩ]

/-- The entire holomorphic hull of the real axis `ℝ ⊆ ℂ` is `ℝ` itself. -/
@[simp]
theorem holomorphicHull_univ_range_ofReal :
    holomorphicHull univ (range Complex.ofReal) = range Complex.ofReal := by
  have hrange : (LinearMap.range Complex.ofRealLI.toLinearMap : Set ℂ) = range Complex.ofReal := by
    ext z
    simp
  exact Convex.holomorphicHull_eq
    (hrange ▸ (LinearMap.range Complex.ofRealLI.toLinearMap).convex)
    Complex.isometry_ofReal.isClosedEmbedding.isClosed_range (subset_univ _)

end TauCeti
