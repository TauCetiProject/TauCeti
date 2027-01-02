/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.Topology.Sets.OuterInnerLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Distance
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.MetricSpace.SetConvergence

/-!
# Convexity of inner and Kuratowski limits

`TauCeti.convex_innerLimit` and `TauCeti.IsKuratowskiLimit.convex` show that eventual convexity
passes to the inner and Kuratowski limits from `TauCeti.Topology.Sets.OuterInnerLimit` when
addition and multiplication by fixed scalars are continuous. The Kuratowski result assumes
a nontrivial index filter.

In a finite-dimensional real normed space, convex sets fill the interior of their inner limit
locally uniformly: a compact subset of that interior eventually lies in the interior of the sets of
the family (`IsCompact.eventually_subset_interior_of_subset_interior_innerLimit`). In particular,
convex sets that converge in the Hausdorff distance eventually contain each compact subset of the
interior of their limit. Finite dimension is needed, since the inner limit of an increasing sequence
of finite-dimensional subspaces with dense union is the whole space.

Consequently, if functions `F i` converge pointwise on a convex subset of the interior of the inner
limit of sets `C i`, and `F i` is frequently convex on `C i`, then the limit function is convex
there (`Convex.convexOn_of_tendsto_of_subset_interior_innerLimit`).

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Proposition 4.15 (p. 119).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X] {l : Filter ι} {C : ι → Set X} {D : Set X}
variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid X] [SMul 𝕜 X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

/-- The inner limit of an eventually convex family of sets is convex. Addition and multiplication
by fixed scalars suffice for passing convex combinations to the limit. This generalizes the
inner-limit assertion of Rockafellar–Wets, Proposition 4.15. -/
theorem convex_innerLimit (hC : ∀ᶠ i in l, Convex 𝕜 (C i)) : Convex 𝕜 (innerLimit l C) := by
  intro x hx y hy a b ha hb hab
  exact map_mem_innerLimit₂ (f := fun u v ↦ a • u + b • v)
    ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).continuousAt
    (hC.mono fun _ h _ hu _ hv ↦ h hu hv ha hb hab) hx hy

/-- A Kuratowski limit of an eventually convex family of sets along a nontrivial filter is convex,
since it equals the inner limit. -/
theorem IsKuratowskiLimit.convex [l.NeBot] (h : IsKuratowskiLimit l C D)
    (hC : ∀ᶠ i in l, Convex 𝕜 (C i)) : Convex 𝕜 D :=
  h.innerLimit_eq ▸ convex_innerLimit hC

/-- **Convex sets fill the interior of their inner limit.** In a finite-dimensional real normed
space, a compact subset of the interior of the inner limit of an eventually convex family of sets
eventually lies in the interior of the sets of the family. -/
theorem _root_.IsCompact.eventually_subset_interior_of_subset_interior_innerLimit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : ι → Set E} {K : Set E}
    (hK : IsCompact K) (hC : ∀ᶠ i in l, Convex ℝ (C i)) (hKC : K ⊆ interior (innerLimit l C)) :
    ∀ᶠ i in l, K ⊆ interior (C i) := by
  -- If `C i` comes within `δ / 2` of every point of the `δ`-neighbourhood of `K`, its closure
  -- contains every ball of radius `δ / 2` about a point of `K`.
  obtain ⟨δ, hδ, hδC⟩ := hK.exists_cthickening_subset_open isOpen_interior hKC
  have hKδ := hK.cthickening.totallyBounded.eventually_subset_thickening_of_subset_innerLimit
    (hδC.trans interior_subset) (half_pos hδ)
  filter_upwards [hC, hKδ] with i hi hiδ x hx
  rw [← hi.interior_closure]
  refine mem_interior.2 ⟨ball x (δ / 2), fun y hy ↦ ?_, isOpen_ball, mem_ball_self (half_pos hδ)⟩
  refine hi.mem_closure_of_ball_subset_cthickening (half_pos hδ) fun z hz ↦
    thickening_subset_cthickening _ _ (hiδ (mem_cthickening_of_dist_le z x δ K hx ?_))
  linarith [dist_triangle z y x, mem_ball.1 hy, mem_ball.1 hz]

/-- **A pointwise limit of convex functions on converging domains is convex.** In a
finite-dimensional real normed space, let `s` be a convex set contained in the interior of the inner
limit of the sets `C i`. If the functions `F i` are frequently convex on `C i` and converge to `f`
at every point of `s`, then `f` is convex on `s`.

The inner limit itself is not enough: the points of `s` that belong to no `C i` could carry
arbitrary values. -/
theorem _root_.Convex.convexOn_of_tendsto_of_subset_interior_innerLimit {E β : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommMonoid β]
    [PartialOrder β] [SMul ℝ β] [TopologicalSpace β] [OrderClosedTopology β] [ContinuousAdd β]
    [ContinuousConstSMul ℝ β] {C : ι → Set E} {F : ι → E → β} {f : E → β} {s : Set E}
    (hs : Convex ℝ s) (hsC : s ⊆ interior (innerLimit l C))
    (hF : ∃ᶠ i in l, ConvexOn ℝ (C i) (F i))
    (hf : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (f x))) : ConvexOn ℝ s f := by
  -- Along the indices where `F i` is convex on `C i`, the sets `C i` are convex, and their inner
  -- limit can only grow.
  have := hF.neBot'
  have hF' : ∀ᶠ i in l ⊓ 𝓟 {i | ConvexOn ℝ (C i) (F i)}, ConvexOn ℝ (C i) (F i) :=
    mem_inf_of_right (mem_principal_self _)
  have hsC' := hsC.trans (interior_mono (innerLimit_subset_innerLimit_comp C
    (tendsto_id.mono_left (inf_le_left (b := 𝓟 {i | ConvexOn ℝ (C i) (F i)})))))
  exact hs.convexOn_of_tendsto_of_forall_eventually_mem (fun _ hx =>
    (isCompact_singleton.eventually_subset_interior_of_subset_interior_innerLimit
      (hF'.mono fun _ h => h.1) (singleton_subset_iff.2 (hsC' hx))).mono
        fun _ h => interior_subset (h rfl)) hF'.frequently
    fun x hx => (hf x hx).mono_left inf_le_left

end TauCeti
