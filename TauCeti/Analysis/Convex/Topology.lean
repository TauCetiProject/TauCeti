/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Topology.Algebra.Affine.Span

/-!
# Topological properties of convex sets and segment unions

In a Hausdorff finite-dimensional real topological vector space, the interior of the closure of a
convex set equals its interior (`Convex.interior_closure`, Rockafellar, *Convex Analysis*,
Theorem 6.3); unlike Mathlib's `Convex.interior_closure_eq_interior_of_nonempty_interior`, no
nonempty-interior assumption is needed, because an affine subspace in finite dimension is closed and
so a convex set with empty interior lies in a closed proper affine subspace. Hence a convex set and
its closure have the same frontier (`Convex.frontier_closure`), so measurements of the frontier of a
bounded convex set, such as its surface area, may be computed on its compact closure.

A closed simplex in a finite-dimensional real normed space has nonempty interior exactly when its
vertices span the whole space
(`Affine.Simplex.interior_closedInterior_nonempty_iff_affineSpan_eq_top`), in particular when it
is full-dimensional (`Affine.Simplex.interior_closedInterior_nonempty`).

A convex set symmetric about the origin has `0` in its interior if and only if its interior is
nonempty. This lets volume arguments obtain the neighbourhood of the origin needed to use the
gauge of a symmetric convex set.

The interior of a convex set is convex over any partially ordered semiring of scalars, if addition
is continuous (`Convex.interior_of_continuousAdd`). In a real or complex topological vector space,
a convex set with nonempty interior is contained in the closure of its interior
(`Convex.subset_closure_interior_of_nonempty_interior`).

The interior of a sum of two convex sets with nonempty interiors is the sum of their
interiors. In particular, this describes the interior of the sum of two interval supports.

The interior of a convex set together with one point of its closure is convex
(`Convex.insert_interior`); in particular, in a real normed space an open ball together with one
point of the closed ball is convex (`TauCeti.convex_insert_ball`).

A closed segment `segment 𝕜 x y` is compact, being the continuous image of `Icc 0 1`
(`TauCeti.isCompact_segment`). More generally, for maps `f` and `g` continuous on a compact set `K`,
the union `⋃ x ∈ K, segment 𝕜 (f x) (g x)` is compact
(`IsCompact.biUnion_segment_of_continuousOn`). For segments from a fixed apex `x₀`, the union
`⋃ x ∈ K, segment 𝕜 x₀ x` is compact (`IsCompact.biUnion_segment`), and if a
closed set `C` misses `⋃ x ∈ s, segment 𝕜 x₀ x` for an arbitrary set `s`, then `C` also misses
`[x₀, y]` for all `y` in a neighbourhood of `s` (`IsClosed.eventually_disjoint_segment`). In a
topological additive group, the convex join of any two compact sets is compact
(`IsCompact.convexJoin`), so every compact set `K` lies in a compact set star-convex about any
given point `y`, the union of the segments from `y` to `y` and to the points of `K`
(`TopologicalSpace.Compacts.starHull`). For an inducing map `j : U → E` whose range is star-convex
about `y ∈ range j`, the preimages of these star hulls are cofinal among the compact subsets of `U`
(`Topology.IsInducing.exists_compacts_le_starConvex_image`). Over a linearly ordered field with
compact closed intervals (`CompactIccSpace`), in a Hausdorff space with continuous addition and
scalar multiplication, if `convexHull 𝕜 K` is compact and contains `s`, then the closed convex hull
of `insert x s` lies in any set containing `x` and star-convex about every point of `K`
(`IsCompact.closure_convexHull_insert_subset_of_forall_starConvex`). Over a linearly ordered field
with compact closed intervals (`CompactIccSpace`), in a topological vector space, the
convex hull of a finite union of sets with compact convex hulls is compact
(`TauCeti.isCompact_convexHull_union`, `Finset.isCompact_convexHull_biUnion`), although the convex
hull of a single compact set need not be in infinite dimension.

If the unit ray `t • x`, for `t ∈ [0, 1]`, lies in an open set, it has an open parameter
neighborhood whose rays stay in the set throughout a common closed time interval
(`IsOpen.exists_open_radialParameterSet`).

In a Hausdorff space with continuous addition and scalar multiplication over a division ring
with an additive linear order and compact closed intervals, any
preconnected subset of a closed segment `segment 𝕜 x y` containing both endpoints equals the whole
segment (`IsPreconnected.segment_subset`).
-/

public section

open Filter Set
open scoped Pointwise Topology

private lemma interior_closure_eq_interior_normed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {t : Set F} (ht : Convex ℝ t) :
    interior (closure t) = interior t := by
  by_cases hne : (interior t).Nonempty
  · exact ht.interior_closure_eq_interior_of_nonempty_interior hne
  · refine subset_antisymm (fun x hx ↦ False.elim (hne ?_)) (interior_mono subset_closure)
    rw [ht.interior_nonempty_iff_affineSpan_eq_top, ← top_le_iff,
      ← ht.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨x, hx⟩, affineSpan_le]
    exact TauCeti.closure_subset_affineSpan t

/-- In a Hausdorff finite-dimensional real topological vector space, the interior of the closure of
a convex set equals its interior (Rockafellar, *Convex Analysis*, Theorem 6.3). Both hypotheses on
the ambient space are necessary: in the indiscrete topology on `ℝ` the singleton `{0}` is convex
with empty interior and closure `univ`, and in an infinite-dimensional Banach space a dense proper
subspace is convex with empty interior and closure `univ`. -/
theorem Convex.interior_closure {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Convex ℝ s) : interior (closure s) = interior s := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  apply e.toHomeomorph.injective.image_injective
  rw [e.toHomeomorph.image_interior, e.toHomeomorph.image_closure, e.toHomeomorph.image_interior]
  exact interior_closure_eq_interior_normed (hs.linear_image e.toLinearMap)

/-- In a Hausdorff finite-dimensional real topological vector space, a convex set and its closure
have the same frontier, since they have the same interior (`Convex.interior_closure`). -/
theorem Convex.frontier_closure {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Convex ℝ s) : frontier (closure s) = frontier s := by
  rw [frontier, frontier, closure_closure, hs.interior_closure]

/-- The interior of a convex set is convex, for scalars in any partially ordered semiring and
without continuity of scalar multiplication. Mathlib's `Convex.interior` assumes a field that acts
continuously. -/
theorem Convex.interior_of_continuousAdd {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] {s : Set E}
    (hs : Convex 𝕜 s) : Convex 𝕜 (interior s) := by
  intro x hx y hy a b ha hb hab
  -- For small `v` both `x + v` and `y + v` lie in `s`, hence so does `a • x + b • y + v`.
  have hmem {z : E} (hz : z ∈ interior s) : ∀ᶠ v in 𝓝 (0 : E), z + v ∈ s :=
    (continuous_const_add z).tendsto' 0 z (add_zero z) (mem_interior_iff_mem_nhds.mp hz)
  have hcomb (v : E) : a • (x + v) + b • (y + v) = a • x + b • y + v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hlim : Tendsto (-(a • x + b • y) + ·) (𝓝 (a • x + b • y)) (𝓝 0) :=
    (continuous_const_add _).tendsto' _ _ (neg_add_cancel _)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hlim.eventually (hmem hx), hlim.eventually (hmem hy)] with z hxz hyz
  simpa only [hcomb, add_neg_cancel_left] using hs hxz hyz ha hb hab

open scoped ComplexOrder in
/-- In a real or complex topological vector space, a convex set with nonempty interior is contained
in the closure of its interior. -/
theorem Convex.subset_closure_interior_of_nonempty_interior {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    {s : Set E} (hs : Convex 𝕜 s) (hne : (interior s).Nonempty) : s ⊆ closure (interior s) := by
  have : ContinuousNeg E := .of_continuousConstSMul 𝕜 E
  have : IsTopologicalAddGroup E := { }
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [(convex_RCLike_iff_convex_real.mp hs).closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

/-- The interior of a sum of convex sets with nonempty interiors is the sum of their
interiors. -/
theorem Convex.interior_add {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {s t : Set E} (hs : Convex 𝕜 s)
    (ht : Convex 𝕜 t) (hsne : (interior s).Nonempty) (htne : (interior t).Nonempty) :
    interior (s + t) = interior s + interior t := by
  have hopen : IsOpen (interior s + interior t) := isOpen_interior.add_left
  have hne : (interior (interior s + interior t)).Nonempty := by
    rw [hopen.interior_eq]
    exact add_nonempty.mpr ⟨hsne, htne⟩
  have hs' : s ⊆ closure (interior s) := by
    rw [hs.closure_interior_eq_closure_of_nonempty_interior hsne]
    exact subset_closure
  have ht' : t ⊆ closure (interior t) := by
    rw [ht.closure_interior_eq_closure_of_nonempty_interior htne]
    exact subset_closure
  have hsub : s + t ⊆ closure (interior s + interior t) := by
    rw [← add_image_prod, ← add_image_prod]
    exact (image_mono (Set.prod_mono hs' ht')).trans (by
      rw [← closure_prod_eq]
      exact image_closure_subset_closure_image (continuous_fst.add continuous_snd))
  refine subset_antisymm ?_ subset_interior_add
  calc
    interior (s + t) ⊆ interior (closure (interior s + interior t)) := interior_mono hsub
    _ = interior s + interior t := by
      rw [(hs.interior.add ht.interior).interior_closure_eq_interior_of_nonempty_interior hne,
        hopen.interior_eq]

/-- A convex set symmetric about the origin has the origin in its interior if and only if its
interior is nonempty. Only continuity of addition on `E` is assumed: neither negation nor scalar
multiplication need be continuous. -/
theorem Convex.zero_mem_interior_iff_interior_nonempty {𝕜 E : Type*} [DivisionSemiring 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set E} (hs : Convex 𝕜 s) (hsymm : ∀ x ∈ s, -x ∈ s) :
    (0 : E) ∈ interior s ↔ (interior s).Nonempty := by
  refine ⟨fun h ↦ ⟨0, h⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  -- Every `v` near `0` has `v + v + x ∈ s`, and is the midpoint of `-x ∈ s` and `v + v + x`.
  have hU : (fun v : E ↦ v + v + x) ⁻¹' interior s ∈ 𝓝 (0 : E) :=
    (by fun_prop : Continuous fun v : E ↦ v + v + x).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_interior.mem_nhds hx)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset hU fun v hv ↦ ?_
  have h2 : (0 : 𝕜) ≤ 1 / 2 := by positivity
  have hv' : (1 / 2 : 𝕜) • -x + (1 / 2 : 𝕜) • (v + v + x) = v := by
    rw [← smul_add, neg_add_cancel_comm_assoc]
    simp [← two_smul 𝕜]
  exact hv' ▸ hs (hsymm x (interior_subset hx)) (interior_subset hv) h2 h2 (add_halves 1)

/-- If a linear functional takes a larger value at an interior point of a convex set
than at a closure point, the closure point is in the closure of the interior points
where the functional takes a larger value. -/
theorem Convex.mem_closure_interior_inter_linearMap_lt
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : Set V} (hP : Convex ℝ P)
    {p a : V} (hp : p ∈ closure P) (ha : a ∈ interior P) {ν : V →ₗ[ℝ] ℝ}
    (hν : ν p < ν a) : p ∈ closure (interior P ∩ {b | ν p < ν b}) := by
  have hlim : Tendsto (AffineMap.lineMap p a) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using AffineMap.lineMap_continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [mem_closure_iff_nhds]
  intro U hU
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, htU⟩ := (hsmall.and (hlim.eventually hU)).exists
  refine ⟨_, htU, hP.openSegment_closure_interior_subset_interior hp ha
    (lineMap_mem_openSegment ℝ p a ht), ?_⟩
  have hval : ν.toAffineMap (AffineMap.lineMap p a t) ∈ Ioo (ν p) (ν a) := by
    rw [ν.toAffineMap.apply_lineMap]
    simpa only [LinearMap.coe_toAffineMap, openSegment_eq_Ioo hν] using
      lineMap_mem_openSegment ℝ (ν p) (ν a) ht
  simpa only [mem_ofPred_eq, LinearMap.coe_toAffineMap] using hval.1

/-- The interior of a convex set together with one point of its closure is convex. -/
theorem Convex.insert_interior {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {s : Set E} (hs : Convex 𝕜 s) {x : E} (hx : x ∈ closure s) :
    Convex 𝕜 (insert x (interior s)) := by
  have hseg (a : E) (ha : a ∈ insert x (interior s)) (b : E) (hb : b ∈ interior s) :
      openSegment 𝕜 a b ⊆ interior s := by
    refine hs.openSegment_closure_interior_subset_interior ?_ hb
    rcases ha with rfl | ha
    exacts [hx, interior_subset_closure ha]
  refine convex_iff_pairwise_pos.mpr fun a ha b hb hab t u ht hu htu ↦ ?_
  have hmem : t • a + u • b ∈ openSegment 𝕜 a b := ⟨t, u, ht, hu, htu, rfl⟩
  rcases hb with rfl | hb
  · rw [openSegment_symm] at hmem
    exact Or.inr (hseg _ (mem_insert _ _) a (mem_of_mem_insert_of_ne ha hab) hmem)
  · exact Or.inr (hseg a ha b hb hmem)

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- A closed simplex has nonempty interior exactly when its vertices span the whole space. -/
theorem interior_closedInterior_nonempty_iff_affineSpan_eq_top (s : Simplex ℝ E n) :
    (interior s.closedInterior).Nonempty ↔ affineSpan ℝ (range s.points) = ⊤ := by
  rw [← s.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]

/-- A full-dimensional closed simplex has nonempty interior. -/
theorem interior_closedInterior_nonempty (s : Simplex ℝ E n) (hrank : Module.finrank ℝ E = n) :
    (interior s.closedInterior).Nonempty :=
  s.interior_closedInterior_nonempty_iff_affineSpan_eq_top.mpr (s.affineSpan_eq_top hrank)

end Affine.Simplex

namespace TauCeti

/-- A closed segment is compact: it is the continuous image of `Icc 0 1`. -/
theorem isCompact_segment (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [TopologicalSpace 𝕜] [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] (x y : E) :
    IsCompact (segment 𝕜 x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- In a real normed space, an open ball together with one point of the closed ball of the same
center and radius is convex. -/
theorem convex_insert_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x c : E}
    {r : ℝ} (hx : x ∈ Metric.closedBall c r) : Convex ℝ (insert x (Metric.ball c r)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [Metric.ball_zero, insert_empty_eq]
    exact convex_singleton x
  · simpa only [Metric.isOpen_ball.interior_eq] using
      (convex_ball c r).insert_interior (by rwa [closure_ball c hr])

end TauCeti

/-- If every point of the unit-time ray through `x` lies in an open set, the ray has an open
parameter neighborhood whose rays remain in that set throughout a common closed time interval. -/
theorem IsOpen.exists_open_radialParameterSet {V : Type*} [TopologicalSpace V]
    [SMul ℝ V] [ContinuousSMul ℝ V] {U : Set V} (hU : IsOpen U) {x : V}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ∃ l r : ℝ, l < r ∧ ∃ W : Set (ℝ × V), IsOpen W ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (s, x) ∈ W) ∧
      (∀ z ∈ W, z.1 ∈ Icc l r) ∧
      (∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) := by
  let O := {z : ℝ × V | z.1 • z.2 ∈ U}
  have hO : IsOpen O := hU.preimage (continuous_fst.smul continuous_snd)
  have hseg : Icc (0 : ℝ) 1 ×ˢ {x} ⊆ O := by
    rintro ⟨s, y⟩ ⟨hs, rfl : y = x⟩
    exact hx s hs
  obtain ⟨T, N, hT, hN, h01, hxN, hTN⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hseg
  have ht0 := hT.mem_nhds (h01 (left_mem_Icc.mpr zero_le_one))
  have ht1 := hT.mem_nhds (h01 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨l, u, _, h0, hlT⟩ := exists_Icc_mem_subset_of_mem_nhds ht0
  obtain ⟨v, r, _, h1, hrT⟩ := exists_Icc_mem_subset_of_mem_nhds ht1
  have h0' : (0 : ℝ) ∈ Ioo l u := by
    rwa [← interior_Icc, mem_interior_iff_mem_nhds]
  have h1' : (1 : ℝ) ∈ Ioo v r := by
    rwa [← interior_Icc, mem_interior_iff_mem_nhds]
  have hlr : Icc l r ⊆ T := by
    intro t ht
    rcases lt_or_ge t 0 with hneg | hnonneg
    · exact hlT ⟨ht.1, hneg.le.trans h0'.2.le⟩
    rcases le_or_gt t 1 with hone | hlarge
    · exact h01 ⟨hnonneg, hone⟩
    · exact hrT ⟨h1'.1.le.trans hlarge.le, ht.2⟩
  refine ⟨l, r, h0'.1.trans (zero_lt_one.trans h1'.2), Ioo l r ×ˢ N, isOpen_Ioo.prod hN,
    fun t ht ↦ ⟨⟨h0'.1.trans_le ht.1, ht.2.trans_lt h1'.2⟩, hxN (mem_singleton x)⟩,
    fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩, fun z hz s hs ↦ ?_⟩
  exact hTN (a := (s, z.2)) ⟨hlr hs, hz.2⟩

section Segments

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜] [TopologicalSpace 𝕜]
  [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul 𝕜 E]

/-- The union of the segments from `f x` to `g x` over a compact set is compact if `f` and `g` are
continuous on it. -/
theorem IsCompact.biUnion_segment_of_continuousOn {X : Type*} [TopologicalSpace X] {K : Set X}
    {f g : X → E} (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    IsCompact (⋃ x ∈ K, segment 𝕜 (f x) (g x)) := by
  have h : (⋃ x ∈ K, segment 𝕜 (f x) (g x)) =
      (fun p : X × 𝕜 ↦ f p.1 + p.2 • (g p.1 - f p.1)) '' (K ×ˢ Icc (0 : 𝕜) 1) := by
    ext y
    simp only [segment_eq_image', mem_iUnion, mem_image, Prod.exists, mem_prod]
    exact ⟨fun ⟨x, hx, t, ht, h⟩ ↦ ⟨x, t, ⟨hx, ht⟩, h⟩, fun ⟨x, t, ⟨hx, ht⟩, h⟩ ↦ ⟨x, hx, t, ht, h⟩⟩
  rw [h]
  have : ContinuousNeg E := ContinuousNeg.of_continuousConstSMul 𝕜 E
  have : IsTopologicalAddGroup E := ⟨⟩
  have hfst : MapsTo Prod.fst (K ×ˢ Icc (0 : 𝕜) 1) K := fun p hp ↦ hp.1
  have hf := hf.comp continuousOn_fst hfst
  exact (hK.prod isCompact_Icc).image_of_continuousOn
    (hf.add (continuousOn_snd.smul ((hg.comp continuousOn_fst hfst).sub hf)))

/-- The union of segments `[x₀, x]` from a fixed point `x₀` to the points of a compact set is
compact. -/
theorem IsCompact.biUnion_segment {K : Set E} (hK : IsCompact K) (x₀ : E) :
    IsCompact (⋃ x ∈ K, segment 𝕜 x₀ x) :=
  hK.biUnion_segment_of_continuousOn continuousOn_const continuousOn_id

/-- If a closed set `C` is disjoint from every segment `[x₀, x]` for `x ∈ s`, then `C` is disjoint
from `[x₀, y]` for all `y` in a neighbourhood of `s`, with no compactness assumption on `s` or
`C`. -/
theorem IsClosed.eventually_disjoint_segment {x₀ : E} {C s : Set E} (hC : IsClosed C)
    (h : Disjoint C (⋃ x ∈ s, segment 𝕜 x₀ x)) :
    ∀ᶠ y in 𝓝ˢ s, Disjoint C (segment 𝕜 x₀ y) := by
  have hO : IsOpen ((fun p : E × 𝕜 ↦ x₀ + p.2 • (p.1 + -x₀)) ⁻¹' Cᶜ) :=
    hC.isOpen_compl.preimage (by fun_prop)
  rw [eventually_iff_exists_mem]
  refine ⟨{y : E | Disjoint C (segment 𝕜 x₀ y)}, ?_, fun _ hy ↦ hy⟩
  rw [mem_nhdsSet_iff_forall]
  intro x hxs
  have hsub : ({x} : Set E) ×ˢ Icc (0 : 𝕜) 1 ⊆
      (fun p : E × 𝕜 ↦ x₀ + p.2 • (p.1 + -x₀)) ⁻¹' Cᶜ := by
    rintro ⟨y, t⟩ ⟨rfl : y = x, ht⟩ hmem
    refine h.le_bot ⟨hmem, mem_iUnion₂.2 ⟨y, hxs, ?_⟩⟩
    rw [segment_eq_image']
    exact ⟨t, ht, by simp [sub_eq_add_neg]⟩
  obtain ⟨u, v, huo, -, hxu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  refine Filter.mem_of_superset (huo.mem_nhds (hxu (mem_singleton x))) fun y hy ↦
    disjoint_left.2 fun z hzC hzseg ↦ ?_
  rcases segment_eq_image' 𝕜 x₀ y ▸ hzseg with ⟨t, ht, rfl⟩
  have hz : (y, t) ∈ (fun p : E × 𝕜 ↦ x₀ + p.2 • (p.1 + -x₀)) ⁻¹' Cᶜ :=
    huv (mk_mem_prod hy (hv ht))
  exact hz (by simpa [sub_eq_add_neg] using hzC)

end Segments

/-- A preconnected subset of a closed segment `segment 𝕜 x y` that contains both endpoints contains
the entire segment. -/
theorem IsPreconnected.segment_subset {𝕜 E : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜]
    [AddRightMono 𝕜] [TopologicalSpace 𝕜] [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E] [ContinuousAdd E]
    [ContinuousSMul 𝕜 E] {s : Set E} (hs : IsPreconnected s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hsub : s ⊆ segment 𝕜 x y) : segment 𝕜 x y ⊆ s := by
  have : ZeroLEOneClass 𝕜 := by
    obtain ⟨a, b, ha, hb, hab, -⟩ := hsub hx
    exact ⟨hab ▸ hb.trans (le_add_of_nonneg_left ha)⟩
  rcases eq_or_ne x y with rfl | hne
  · simpa only [segment_same, singleton_subset_iff] using hx
  let f : Icc (0 : 𝕜) 1 → E := fun t ↦ AffineMap.lineMap x y (t : 𝕜)
  have hf_inj : Function.Injective f :=
    (AffineMap.lineMap_injective 𝕜 hne).comp Subtype.val_injective
  have hf : Continuous f := by
    have : f = fun t : Icc (0 : 𝕜) 1 ↦ (t : 𝕜) • (y - x) + x :=
      funext fun t ↦ AffineMap.lineMap_apply_module' x y (t : 𝕜)
    rw [this]
    fun_prop
  have hrange : range f = segment 𝕜 x y :=
    ((segment_eq_image_lineMap 𝕜 x y).trans (image_eq_range _ _)).symm
  have hpre : IsPreconnected ((Subtype.val : Icc (0 : 𝕜) 1 → 𝕜) '' (f ⁻¹' s)) :=
    (hs.preimage_of_isClosedMap hf_inj hf.isClosedMap (hrange.symm ▸ hsub)).image _
      continuous_subtypeVal.continuousOn
  have h0 : (0 : 𝕜) ∈ (Subtype.val : Icc (0 : 𝕜) 1 → 𝕜) '' (f ⁻¹' s) :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩,
      by simpa only [mem_preimage, f, AffineMap.lineMap_apply_zero] using hx, rfl⟩
  have h1 : (1 : 𝕜) ∈ (Subtype.val : Icc (0 : 𝕜) 1 → 𝕜) '' (f ⁻¹' s) :=
    ⟨⟨1, right_mem_Icc.2 zero_le_one⟩,
      by simpa only [mem_preimage, f, AffineMap.lineMap_apply_one] using hy, rfl⟩
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨t', ht', rfl⟩ := hpre.Icc_subset h0 h1 ht
  exact ht'

/-- The convex join of two compact sets is compact: it is the image of `s ×ˢ t ×ˢ [0, 1]` under
`((a, b), θ) ↦ a + θ • (b - a)`. -/
theorem IsCompact.convexJoin {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [TopologicalSpace 𝕜] [CompactIccSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin 𝕜 s t) := by
  have : _root_.convexJoin 𝕜 s t = (fun p : (E × E) × 𝕜 ↦ p.1.1 + p.2 • (p.1.2 - p.1.1)) ''
      ((s ×ˢ t) ×ˢ Icc 0 1) := by
    ext x
    simp only [mem_convexJoin, segment_eq_image', mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨a, b, θ, ⟨⟨ha, hb⟩, hθ⟩, rfl⟩
    · rintro ⟨a, b, θ, ⟨⟨ha, hb⟩, hθ⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [this]
  exact ((hs.prod ht).prod isCompact_Icc).image (by fun_prop)

section ConvexHullUnion

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- If two sets have compact convex hulls, so does their union. When both sets are nonempty, its
convex hull is the convex join of the two convex hulls. -/
theorem TauCeti.isCompact_convexHull_union {s t : Set E} (hs : IsCompact (convexHull 𝕜 s))
    (ht : IsCompact (convexHull 𝕜 t)) : IsCompact (convexHull 𝕜 (s ∪ t)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs₀
  · simpa using ht
  rcases t.eq_empty_or_nonempty with rfl | ht₀
  · simpa using hs
  rw [convexHull_union hs₀ ht₀]
  exact hs.convexJoin ht

/-- If finitely many sets have compact convex hulls, so does their union. In particular the convex
hull of a finite union of compact convex sets is compact. -/
theorem Finset.isCompact_convexHull_biUnion {ι : Type*} (s : Finset ι) {t : ι → Set E}
    (ht : ∀ i ∈ s, IsCompact (convexHull 𝕜 (t i))) :
    IsCompact (convexHull 𝕜 (⋃ i ∈ s, t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact TauCeti.isCompact_convexHull_union (ht i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))

end ConvexHullUnion

/-- In a Hausdorff space with continuous addition and scalar multiplication over a linearly ordered
field with compact closed intervals (`CompactIccSpace`), if `convexHull 𝕜 K` is compact and
contains `s`, `x ∈ t`, and `t` is star-convex about every point of `K`, then the closure of the
convex hull of `insert x s` lies in `t`. -/
theorem IsCompact.closure_convexHull_insert_subset_of_forall_starConvex {𝕜 E : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] {s K t : Set E} {x : E}
    (hK : IsCompact (convexHull 𝕜 K)) (hsK : s ⊆ convexHull 𝕜 K) (hx : x ∈ t)
    (h : ∀ y ∈ K, StarConvex 𝕜 y t) :
    closure (convexHull 𝕜 (insert x s)) ⊆ t := by
  have hsub : convexHull 𝕜 (insert x s) ⊆ convexHull 𝕜 (insert x K) := by
    rw [insert_eq x K, ← convexHull_convexHull_union_right, ← insert_eq]
    exact convexHull_mono (insert_subset_insert hsK)
  have hclosed : IsClosed (convexHull 𝕜 (insert x K)) := by
    rcases K.eq_empty_or_nonempty with rfl | hK₀
    · simp
    · rw [convexHull_insert hK₀, convexJoin_singleton_left]
      exact (hK.biUnion_segment x).isClosed
  exact (closure_minimal hsub hclosed).trans
    (TauCeti.convexHull_insert_subset_of_forall_starConvex hx h)

namespace TopologicalSpace.Compacts

variable (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [CompactIccSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] (y : E) (K : Compacts E)

/-- The star hull of a compact set `K` about `y`: the union of the segments from `y` to `y` and to
the points of `K`. It is a compact set containing `y` and `K` and star-convex about `y`. -/
def starHull : Compacts E :=
  ⟨convexJoin 𝕜 {y} (insert y K), isCompact_singleton.convexJoin (K.isCompact.insert y)⟩

@[simp]
theorem coe_starHull : (K.starHull 𝕜 y : Set E) = convexJoin 𝕜 {y} (insert y (K : Set E)) :=
  (rfl)

variable {𝕜 y K} in
/-- A point lies in the star hull of `K` about `y` if and only if it is `y` or lies on a segment
from `y` to a point of `K`. -/
theorem mem_starHull_iff {x : E} :
    x ∈ K.starHull 𝕜 y ↔ x = y ∨ ∃ z ∈ K, x ∈ segment 𝕜 y z := by
  rw [← SetLike.mem_coe, coe_starHull, convexJoin_singleton_left, mem_iUnion₂]
  simp [segment_same]

theorem insert_subset_starHull : insert y (K : Set E) ⊆ K.starHull 𝕜 y :=
  subset_convexJoin_right (singleton_nonempty y)

theorem mem_starHull_self : y ∈ K.starHull 𝕜 y :=
  insert_subset_starHull 𝕜 y K (mem_insert y _)

theorem le_starHull : K ≤ K.starHull 𝕜 y :=
  (subset_insert y _).trans (insert_subset_starHull 𝕜 y K)

theorem singleton_le_starHull : {y} ≤ K.starHull 𝕜 y :=
  singleton_le_iff.2 (mem_starHull_self 𝕜 y K)

theorem starConvex_starHull : StarConvex 𝕜 y (K.starHull 𝕜 y : Set E) :=
  TauCeti.starConvex_convexJoin_singleton_left y _

variable {𝕜 y K} in
/-- The star hull of `K` about `y` is the least set containing `y` and `K` and star-convex about
`y`. -/
theorem starHull_subset {s : Set E} (hs : StarConvex 𝕜 y s) (hy : y ∈ s) (hK : (K : Set E) ⊆ s) :
    (K.starHull 𝕜 y : Set E) ⊆ s := by
  rw [coe_starHull]
  exact hs.convexJoin_singleton_subset (insert_subset hy hK)

end TopologicalSpace.Compacts

open TopologicalSpace in
/-- For an inducing map `j : U → E` whose range is star-convex about one of its points `y`, every
compact subset `K₀` of `U` lies in a compact subset `K` whose image contains `y` and is star-convex
about `y`: the preimage of the star hull about `y` of the image of `K₀`, which lies in the range of
`j`. -/
theorem Topology.IsInducing.exists_compacts_le_starConvex_image {𝕜 E U : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [TopologicalSpace 𝕜] [CompactIccSpace 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [TopologicalSpace U] {j : U → E} (hj : IsInducing j) {y : E} (hU : StarConvex 𝕜 y (range j))
    (hy : y ∈ range j) (K₀ : Compacts U) :
    ∃ K : Compacts U, K₀ ≤ K ∧ StarConvex 𝕜 y (j '' (K : Set U)) ∧ y ∈ j '' (K : Set U) := by
  let S := (K₀.map j hj.continuous).starHull 𝕜 y
  have hS : (S : Set E) ⊆ range j := Compacts.starHull_subset hU hy (image_subset_range _ _)
  have hjS : j '' (j ⁻¹' S) = S := image_preimage_eq_of_subset hS
  refine ⟨⟨j ⁻¹' S, hj.isCompact_preimage' S.isCompact hS⟩,
    fun u hu ↦ Compacts.le_starHull 𝕜 y _ ⟨u, hu, rfl⟩, ?_, ?_⟩
  · rw [Compacts.coe_mk, hjS]
    exact Compacts.starConvex_starHull 𝕜 y _
  · rw [Compacts.coe_mk, hjS]
    exact Compacts.mem_starHull_self 𝕜 y _
