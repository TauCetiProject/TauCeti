/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Intrinsic interior points of compact and convex sets

Follow the ray from a point `p` of a compact set `C` through another point `x` of `C`. The last
point of `C` on this ray lies in the intrinsic frontier of `C`
(`IsCompact.exists_lineMap_mem_intrinsicFrontier`): beyond it the ray leaves `C`, so it cannot be
an intrinsic interior point. No convexity is needed.

In a Hausdorff real topological vector space, a convex set with finite-dimensional affine span has
nonempty intrinsic interior if and only if it is nonempty (`Convex.intrinsicInterior_nonempty`).
Consequently, a nonempty convex subset of a set `t` whose affine span is finite-dimensional, and
whose intrinsic interior misses that of `t` (such as a convex piece of the intrinsic frontier of
`t`), has strictly smaller dimension
(`TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior`): equal dimensions would force equal
affine spans, and the intrinsic interior is monotone on sets with a common affine span
(`TauCeti.intrinsicInterior_mono_of_affineSpan_eq`). Consequently, in a family of convex cells with
pairwise disjoint intrinsic interiors whose intrinsic frontiers are covered by a set `S` and the
smaller cells, every point of a cell lies in `S` or in the intrinsic
interior of a cell contained in it (`TauCeti.mem_intrinsicInterior_or_of_mem`), and the intrinsic
interior of a cell avoiding `S` meets no other cell of smaller or equal dimension
(`TauCeti.eq_or_finrank_lt_of_mem_intrinsicInterior`).

If `s` has the same affine span as `t` and contains the part of `t` in an open set `U`, then the
intrinsic interior points of `t` in `U` are intrinsic interior points of `s`
(`TauCeti.intrinsicInterior_inter_subset_of_affineSpan_eq`). From an intrinsic interior point,
every small move along the affine span stays in the set
(`TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior`), and over an ordered field with the
order topology every point of the affine span can be extended past an intrinsic interior point
along an open segment into the set
(`TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior`). Consequently an affine
function into an ordered vector space
which is nonnegative on a set and vanishes at one of its intrinsic interior points vanishes on the
whole set (`TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior`). In particular, an inequality
`a ≤ b` between affine functions on `s`, which persists on the convex hull of `s`
(`TauCeti.le_of_forall_le_of_mem_convexHull`), is strict on the intrinsic interior of that hull
unless `a = b` on all of it (`TauCeti.eq_of_le_of_mem_intrinsicInterior`). The intrinsic
frontier of a closed set consists of its points outside its intrinsic interior
(`IsClosed.sdiff_intrinsicInterior`). These are the tools for computing intrinsic interiors and
frontiers of concrete cells, such as the bands of `TauCeti/Analysis/Convex/RegionBetween.lean`,
and the cells of a hyperplane arrangement.

Read in the ambient space, `x` is an intrinsic interior point of `s` when it lies in the affine
span of `s` and the points of that span near `x` lie in `s`
(`TauCeti.mem_intrinsicInterior_iff_eventually`). The intrinsic interior of a convex set is
convex (`Convex.intrinsicInterior`). If the set is nonempty with finite-dimensional affine span, a
point is in the intrinsic interior exactly when every segment from a point of the set to it can be
prolonged beyond it within the set
(`Convex.mem_intrinsicInterior_iff_forall_exists_mem_openSegment`; Rockafellar, *Convex Analysis*,
Theorem 6.4). Over an ordered field with the order topology, a subset `u`
of a convex set `s` which meets the
intrinsic interior of `s` has its intrinsic interior inside that of `s`
(`TauCeti.intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty`). Consequently, if the
intrinsic interiors of two convex sets meet, the intrinsic interior of their intersection is the
intersection of their intrinsic interiors (`TauCeti.intrinsicInterior_inter`; Rockafellar,
*Convex Analysis*, Theorem 6.5). This computes the intrinsic interiors of the cells `σ ∩ τ` cut
out by two triangulations.

An affine map sends intrinsic interior points of any set with finite-dimensional affine span to
intrinsic interior points of its image (`AffineMap.image_intrinsicInterior_subset`), because its
linear part maps the direction of the affine span of the set onto that of the image and a
surjective linear map onto a finite-dimensional space is open. For a convex set with
finite-dimensional affine span in a Hausdorff real topological vector space this is an equality:
the intrinsic interior of an affine or linear image is the image of the intrinsic interior
(`AffineMap.intrinsicInterior_image`, `LinearMap.intrinsicInterior_image`; Rockafellar,
*Convex Analysis*, Theorem 6.6). Applied to `(a, b) ↦ a + b` on a product, it gives the intrinsic
interior of a sum of two convex sets (`Convex.intrinsicInterior_add`; Rockafellar, Corollary 6.6.2),
and combining that with negation (`ContinuousLinearEquiv.neg`) gives the intrinsic interior of a
difference (`Convex.intrinsicInterior_sub`). These describe the relative interior of the domain of
an infimal convolution, `dom f + dom g`, or of the value function `y ↦ ⨅ x, f x + g (A x + y)`,
whose domain `dom g - A '' dom f` is handled by combining `Convex.intrinsicInterior_sub` with
`LinearMap.intrinsicInterior_image`.

A closed bounded convex set `C` of a real normed space, with a point `c` of its intrinsic
interior, is homeomorphic to the closed unit ball of the direction `V` of its affine span
(`TauCeti.convexClosedBallHomeomorph`). Translating by `-c` turns `C` into a closed bounded convex
neighbourhood `S` of `0` in `V`, and Mathlib's `gaugeRescaleHomeomorph` rescales each ray of `V`
through the origin to carry the closed unit ball onto `S`. Explicitly, the homeomorphism sends `v`
to `c + (‖v‖ / gauge (-c +ᵥ C) v) • v` (`TauCeti.coe_convexClosedBallHomeomorph_apply`); for a
unit vector `u` of `V` the number `(gauge (-c +ᵥ C) u)⁻¹` is the length of the segment from `c` in
direction `u` inside `C`. No finite-dimensionality is needed. This identifies every nonempty
compact convex set of a finite-dimensional space with a disk, which is how Brouwer's fixed-point
theorem passes from the disk to compact convex sets.

`Convex.inter_affineSpan_subset` says that a convex set meeting a set and avoiding its
intrinsic frontier meets its affine span only inside the set. Its statement and line-segment
argument, and the relative-frontier nowhere-density and local-membership lemmas, are adapted from
`Mei/Analysis/Convex/Intrinsic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Set

section Ray

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {C : Set E} {p x : E}

/-- On the ray from a point `p` of a compact set `C` through another point `x` of `C`, some point
at parameter `T ≥ 1` lies in the intrinsic frontier of `C`. -/
theorem IsCompact.exists_lineMap_mem_intrinsicFrontier (hC : IsCompact C) (hp : p ∈ C)
    (hx : x ∈ C) (hxp : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ AffineMap.lineMap p x T ∈ intrinsicFrontier ℝ C := by
  -- the last parameter `T` at which the ray `f` is still in `C`
  set f : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) p x)
  have hf : Topology.IsClosedEmbedding f := by
    have : f = (· + p) ∘ fun t : ℝ => t • (x - p) := by
      ext t
      simp [f, AffineMap.lineMap_apply]
    rw [this]
    exact (Homeomorph.addRight p).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (sub_ne_zero.2 hxp))
  have hf1 : (1 : ℝ) ∈ f ⁻¹' C ∩ Ici 0 := ⟨by simpa [f] using hx, zero_le_one⟩
  obtain ⟨T, ⟨hTC, hT0⟩, hTmax⟩ :=
    ((hf.isCompact_preimage hC).inter_right isClosed_Ici).exists_isGreatest ⟨1, hf1⟩
  refine ⟨T, hTmax hf1, ?_⟩
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  refine ⟨subset_intrinsicClosure hTC, fun hTi => ?_⟩
  -- an intrinsic interior point would let the ray stay in `C` slightly past `T`
  obtain ⟨z, hz, hzT⟩ := mem_intrinsicInterior.1 hTi
  let g : ℝ → affineSpan ℝ C := fun t => ⟨f t, AffineMap.lineMap_mem t
    (subset_affineSpan ℝ C hp) (subset_affineSpan ℝ C hx)⟩
  have hg : ∀ t, (g t : E) = f t := fun _ => rfl
  have hgT : g T = z := Subtype.ext ((hg T).trans hzT.symm)
  have hgTi : g T ∈ interior ((↑) ⁻¹' C) := hgT ▸ hz
  have hnhds : g ⁻¹' interior ((↑) ⁻¹' C) ∈ nhds T :=
    (isOpen_interior.preimage (hf.continuous.subtype_mk _)).mem_nhds hgTi
  obtain ⟨u, hTu, hsub⟩ := exists_Ico_subset_of_mem_nhds hnhds ⟨T + 1, by linarith⟩
  have hmid : (T + u) / 2 ∈ Ico T u := ⟨by linarith, by linarith⟩
  have hgmid : g ((T + u) / 2) ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)) :=
    interior_subset (hsub hmid)
  have hmemC : f ((T + u) / 2) ∈ C := by
    rw [← hg]
    exact mem_preimage.1 hgmid
  linarith [hTmax ⟨hmemC, mem_Ici.2 (by linarith [mem_Ici.1 hT0])⟩]

end Ray

namespace TauCeti

section AffineSpan

variable {𝕜 V P : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace P]
  [AddTorsor V P] {s t : Set P}

/-- The intrinsic interior of a set lies in its affine span. -/
theorem intrinsicInterior_subset_affineSpan :
    intrinsicInterior 𝕜 s ⊆ (affineSpan 𝕜 s : Set P) :=
  intrinsicInterior_subset.trans (subset_affineSpan 𝕜 s)

/-- The intrinsic interior of a set is open inside its affine span. -/
theorem isOpen_preimage_val_intrinsicInterior :
    IsOpen (((↑) : affineSpan 𝕜 s → P) ⁻¹' intrinsicInterior 𝕜 s) := by
  convert isOpen_interior (s := ((↑) : affineSpan 𝕜 s → P) ⁻¹' s) using 1
  ext y
  simp only [mem_preimage, mem_intrinsicInterior, Subtype.coe_inj, exists_eq_right]

/-- The intrinsic interior is a neighbourhood of each of its points within the affine span. -/
theorem intrinsicInterior_mem_nhdsWithin_affineSpan {x : P} (hx : x ∈ intrinsicInterior 𝕜 s) :
    intrinsicInterior 𝕜 s ∈ nhdsWithin x (affineSpan 𝕜 s) := by
  rw [nhdsWithin_eq_map_subtypeVal (intrinsicInterior_subset_affineSpan hx), Filter.mem_map]
  exact isOpen_preimage_val_intrinsicInterior.mem_nhds (Set.mem_preimage.2 hx)

/-- The intrinsic interior of the whole space is the whole space. -/
@[simp]
theorem intrinsicInterior_univ : intrinsicInterior 𝕜 (univ : Set P) = univ := by
  simp [intrinsicInterior]

/-- The intrinsic interior is monotone on sets with a common affine span. -/
theorem intrinsicInterior_mono_of_affineSpan_eq (hst : s ⊆ t)
    (h : affineSpan 𝕜 s = affineSpan 𝕜 t) : intrinsicInterior 𝕜 s ⊆ intrinsicInterior 𝕜 t := by
  rw [intrinsicInterior, intrinsicInterior, h]
  exact image_mono (interior_mono (preimage_mono hst))

/-- If `s` has the same affine span as `t` and contains the part `t ∩ U` of `t` in an open set
`U`, then the intrinsic interior points of `t` in `U` are intrinsic interior points of `s`. -/
theorem intrinsicInterior_inter_subset_of_affineSpan_eq {U : Set P} (hU : IsOpen U)
    (htU : t ∩ U ⊆ s) (h : affineSpan 𝕜 s = affineSpan 𝕜 t) :
    intrinsicInterior 𝕜 t ∩ U ⊆ intrinsicInterior 𝕜 s := by
  rintro _ ⟨⟨y, hy, rfl⟩, hyU⟩
  rw [intrinsicInterior, h]
  have hsub : interior ((↑) ⁻¹' t) ∩ (↑) ⁻¹' U ⊆ ((↑) ⁻¹' s : Set (affineSpan 𝕜 t)) :=
    fun z hz ↦ htU ⟨(interior_subset hz.1 : z ∈ (↑) ⁻¹' t), hz.2⟩
  exact ⟨y, interior_maximal hsub (isOpen_interior.inter (hU.preimage continuous_subtypeVal))
    ⟨hy, hyU⟩, rfl⟩

/-- The intrinsic frontier of a closed set consists of its points outside its intrinsic
interior. -/
theorem _root_.IsClosed.sdiff_intrinsicInterior (hs : IsClosed s) :
    s \ intrinsicInterior 𝕜 s = intrinsicFrontier 𝕜 s := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior,
    (hs.preimage continuous_subtypeVal).intrinsicClosure]

/-- Membership in the intrinsic interior, read in the ambient space: `x` is an intrinsic interior
point of `s` when it lies in the affine span of `s` and every point of that span close to `x` lies
in `s`. -/
theorem mem_intrinsicInterior_iff_eventually {x : P} :
    x ∈ intrinsicInterior 𝕜 s ↔
      x ∈ affineSpan 𝕜 s ∧ ∀ᶠ y in nhds x, y ∈ affineSpan 𝕜 s → y ∈ s := by
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, ?_, rfl⟩⟩
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 (mem_interior_iff_mem_nhds.1 hz)
    exact hzx ▸ ⟨z.property, Filter.mem_of_superset hu fun y hy hyA ↦ hus (a := ⟨y, hyA⟩) hy⟩
  · exact mem_interior_iff_mem_nhds.2 ((mem_nhds_subtype _ _ _).2 ⟨_, h, fun y hy ↦ hy y.property⟩)

/-- A point in the intrinsic interiors of two sets is in the intrinsic interior of their
intersection. -/
theorem intrinsicInterior_inter_intrinsicInterior_subset :
    intrinsicInterior 𝕜 s ∩ intrinsicInterior 𝕜 t ⊆ intrinsicInterior 𝕜 (s ∩ t) := by
  rintro x ⟨hxs, hxt⟩
  have hx : x ∈ s ∩ t := ⟨intrinsicInterior_subset hxs, intrinsicInterior_subset hxt⟩
  rw [mem_intrinsicInterior_iff_eventually] at hxs hxt ⊢
  refine ⟨subset_affineSpan 𝕜 _ hx, ?_⟩
  filter_upwards [hxs.2, hxt.2] with y hys hyt hy
  exact ⟨hys (affineSpan_mono 𝕜 inter_subset_left hy),
    hyt (affineSpan_mono 𝕜 inter_subset_right hy)⟩

/-- The intrinsic frontier of a closed cell is covered by the other cells contained in it, when
every point of the cell lies in the intrinsic interior of a cell contained in it. -/
theorem intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior {ι : Type*}
    {Q : ι → Set P} (i : ι) (hQc : IsClosed (Q i))
    (h : ∀ x ∈ Q i, ∃ j, x ∈ intrinsicInterior 𝕜 (Q j) ∧ Q j ⊆ Q i) :
    intrinsicFrontier 𝕜 (Q i) ⊆ ⋃ (j) (_ : j ≠ i ∧ Q j ⊆ Q i), Q j := by
  intro x hx
  obtain ⟨j, hxj, hji⟩ := h x (intrinsicFrontier_subset hQc hx)
  have hxi : x ∉ intrinsicInterior 𝕜 (Q i) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hx
    exact hx.2
  exact mem_iUnion₂.2 ⟨j, ⟨fun hji' => hxi (hji' ▸ hxj), hji⟩, intrinsicInterior_subset hxj⟩

/-- The relative boundary of a closed set is nowhere dense in its affine span. -/
theorem _root_.IsClosed.isNowhereDense_preimage_intrinsicFrontier {s : Set P} (hs : IsClosed s)
    {A : AffineSubspace 𝕜 P} (hA : affineSpan 𝕜 s = A) :
    IsNowhereDense ((↑) ⁻¹' intrinsicFrontier 𝕜 s : Set A) := by
  subst hA
  rw [intrinsicFrontier, preimage_image_eq _ Subtype.val_injective,
    isClosed_frontier.isNowhereDense_iff]
  exact interior_frontier (hs.preimage continuous_subtypeVal)

/-- Off the relative boundary of a set, membership in the set is locally constant within
its affine span. -/
theorem eventually_mem_iff_of_notMem_intrinsicFrontier {s : Set P}
    {A : AffineSubspace 𝕜 P} (hA : affineSpan 𝕜 s = A) {x : A}
    (hx : (x : P) ∉ intrinsicFrontier 𝕜 s) :
    ∀ᶠ y : A in nhds x, ((y : P) ∈ s ↔ (x : P) ∈ s) := by
  subst hA
  have hxfr : x ∉ frontier ((↑) ⁻¹' s : Set (affineSpan 𝕜 s)) :=
    fun hfr => hx ⟨x, hfr, rfl⟩
  by_cases hxP : (x : P) ∈ s
  · have hint : x ∈ interior ((↑) ⁻¹' s : Set (affineSpan 𝕜 s)) :=
      (mem_interior_iff_notMem_frontier
        (s := ((↑) ⁻¹' s : Set (affineSpan 𝕜 s))) hxP).mpr hxfr
    filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy
    exact iff_of_true hy hxP
  · have hint : x ∈ interior (((↑) ⁻¹' s : Set (affineSpan 𝕜 s))ᶜ) :=
      (mem_interior_iff_notMem_frontier
        (s := ((↑) ⁻¹' s : Set (affineSpan 𝕜 s))ᶜ) hxP).mpr
        (by rwa [frontier_compl])
    filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy
    exact iff_of_false hy hxP

/-- A point of `C` lying in a set `S` which the intrinsic interior of `C` avoids lies in the
intrinsic frontier of `C`. -/
theorem inter_subset_intrinsicFrontier_of_disjoint {C S : Set P}
    (hint : Disjoint (intrinsicInterior 𝕜 C) S) : C ∩ S ⊆ intrinsicFrontier 𝕜 C :=
  fun x ⟨hxC, hxS⟩ => by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hxC, fun hxi => Set.disjoint_left.1 hint hxi hxS⟩

end AffineSpan

section FiniteDimensional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {s t : Set E}

/-- A convex set with finite-dimensional affine span in a Hausdorff real topological vector space
has nonempty intrinsic interior if and only if it is nonempty. Generalizes Mathlib's
`intrinsicInterior_nonempty` and `Set.Nonempty.intrinsicInterior` (which require a
finite-dimensional normed space), following their proof. -/
theorem _root_.Convex.intrinsicInterior_nonempty [FiniteDimensional ℝ (vectorSpan ℝ s)]
    (hs : Convex ℝ s) : (intrinsicInterior ℝ s).Nonempty ↔ s.Nonempty := by
  refine ⟨Nonempty.mono intrinsicInterior_subset, fun ⟨p, hp⟩ => ?_⟩
  have : Nonempty s := ⟨⟨p, hp⟩⟩
  let pA : affineSpan ℝ s := ⟨p, subset_affineSpan ℝ s hp⟩
  let : Nonempty (affineSpan ℝ s) := ⟨pA⟩
  have : FiniteDimensional ℝ (affineSpan ℝ s).direction := by
    rwa [direction_affineSpan]
  let e : (affineSpan ℝ s).direction ≃L[ℝ]
      (Fin (Module.finrank ℝ (affineSpan ℝ s).direction) → ℝ) :=
    (Module.finBasis ℝ (affineSpan ℝ s).direction).equivFun.toContinuousLinearEquiv
  let φ : (Fin (Module.finrank ℝ (affineSpan ℝ s).direction) → ℝ) ≃ᴬ[ℝ] affineSpan ℝ s :=
    e.symm.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.vaddConst ℝ pA)
  have hu : Convex ℝ (φ ⁻¹' ((↑) ⁻¹' s)) :=
    hs.affine_preimage ((affineSpan ℝ s).subtype.comp φ.toAffineMap)
  have hspan : affineSpan ℝ (φ ⁻¹' ((↑) ⁻¹' s)) = ⊤ := by
    rw [← ContinuousAffineEquiv.coe_coe, ← AffineSubspace.comap_span,
      affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
  obtain ⟨x, hx⟩ := hu.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  rw [← Homeomorph.coe_ofClass φ, ← (Homeomorph.ofClass φ).preimage_interior] at hx
  exact ⟨_, mem_intrinsicInterior.2 ⟨φ x, hx, rfl⟩⟩

/-- A nonempty convex subset `s` of a set `t` with finite-dimensional affine span whose intrinsic
interior is disjoint from that of `t` (for instance a nonempty convex subset of the intrinsic
frontier of `t`) has strictly smaller dimension than `t`. -/
theorem finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    [FiniteDimensional ℝ (vectorSpan ℝ t)] (hs : Convex ℝ s) (hsne : s.Nonempty)
    (hst : s ⊆ t) (hd : Disjoint (intrinsicInterior ℝ s) (intrinsicInterior ℝ t)) :
    Module.finrank ℝ (vectorSpan ℝ s) < Module.finrank ℝ (vectorSpan ℝ t) := by
  have : FiniteDimensional ℝ (vectorSpan ℝ s) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hst)
  refine (Submodule.finrank_mono (vectorSpan_mono ℝ hst)).lt_of_ne fun h => ?_
  -- equal dimensions force equal affine spans, so the intrinsic interior of `s` lies in that of `t`
  have hspan : affineSpan ℝ s = affineSpan ℝ t := by
    refine AffineSubspace.ext_of_direction_eq ?_ ?_
    · rw [direction_affineSpan, direction_affineSpan]
      exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hst) h
    · obtain ⟨x, hx⟩ := hsne
      exact ⟨x, subset_affineSpan ℝ s hx, subset_affineSpan ℝ t (hst hx)⟩
  obtain ⟨x, hx⟩ := hs.intrinsicInterior_nonempty.2 hsne
  exact Set.disjoint_left.1 hd hx (intrinsicInterior_mono_of_affineSpan_eq hst hspan hx)

section Cells

variable {ι : Type*} {P : ι → Set E} {S : Set E}

/-- A point of a cell lies in its intrinsic interior, in `S`, or in the intrinsic interior of a
smaller-dimensional cell contained in it, when the frontier of every cell is covered by `S` and
the other cells contained in it. -/
theorem mem_intrinsicInterior_or_of_mem (hPv : ∀ i, Convex ℝ (P i))
    (hri : Pairwise fun i j => Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j)))
    (hfr : ∀ i, intrinsicFrontier ℝ (P i) ⊆ S ∪ ⋃ (j) (_ : j ≠ i ∧ P j ⊆ P i), P j)
    {i : ι} [FiniteDimensional ℝ (vectorSpan ℝ (P i))] {x : E} (hx : x ∈ P i) :
    x ∈ intrinsicInterior ℝ (P i) ∨ x ∈ S ∨ ∃ k, Module.finrank ℝ (vectorSpan ℝ (P k)) <
      Module.finrank ℝ (vectorSpan ℝ (P i)) ∧ P k ⊆ P i ∧ x ∈ intrinsicInterior ℝ (P k) := by
  induction hn : Module.finrank ℝ (vectorSpan ℝ (P i)) using Nat.strong_induction_on
    generalizing i with
  | _ n ih =>
  by_cases hxi : x ∈ intrinsicInterior ℝ (P i)
  · exact .inl hxi
  have hxf : x ∈ intrinsicFrontier ℝ (P i) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hx, hxi⟩
  rcases hfr i hxf with hxS | hx'
  · exact .inr (.inl hxS)
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨j, ⟨hji, hjP⟩, hxj⟩ := hx'
  have : FiniteDimensional ℝ (vectorSpan ℝ (P j)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hjP)
  -- the cell `P j` lies in the frontier of `P i`, so it has smaller dimension
  have hj : _ < n :=
    hn ▸ finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hPv j) ⟨x, hxj⟩ hjP (hri hji)
  rcases ih _ hj hxj rfl with h | h | ⟨k, hk, hkj, hxk⟩
  · exact .inr (.inr ⟨j, hj, hjP, h⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨k, hk.trans hj, hkj.trans hjP, hxk⟩)

/-- Under the hypotheses of `TauCeti.mem_intrinsicInterior_or_of_mem`, if the intrinsic
interiors of the cells avoid `S`, the intrinsic interior of a cell meets no other cell of smaller
or equal dimension. -/
theorem eq_or_finrank_lt_of_mem_intrinsicInterior (hPv : ∀ i, Convex ℝ (P i))
    (hri : Pairwise fun i j => Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j)))
    (hfr : ∀ i, intrinsicFrontier ℝ (P i) ⊆ S ∪ ⋃ (j) (_ : j ≠ i ∧ P j ⊆ P i), P j)
    (hS : ∀ i, Disjoint (intrinsicInterior ℝ (P i)) S) {i j : ι}
    [FiniteDimensional ℝ (vectorSpan ℝ (P j))] {x : E}
    (hxi : x ∈ intrinsicInterior ℝ (P i)) (hxj : x ∈ P j) :
    i = j ∨ Module.finrank ℝ (vectorSpan ℝ (P i)) < Module.finrank ℝ (vectorSpan ℝ (P j)) := by
  rcases mem_intrinsicInterior_or_of_mem hPv hri hfr hxj with h | h | ⟨k, hk, -, hxk⟩
  · by_contra hij
    exact Set.disjoint_left.1 (hri fun h => hij (.inl h)) hxi h
  · exact (Set.disjoint_left.1 (hS i) hxi h).elim
  · rcases eq_or_ne i k with rfl | hik
    · exact .inr hk
    · exact (Set.disjoint_left.1 (hri hik) hxi hxk).elim

end Cells

end FiniteDimensional

section Convex

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [PartialOrder F] [IsOrderedAddMonoid F] [PosSMulMono 𝕜 F]

/-- An inequality between two affine functions on a set persists on its convex hull. -/
theorem le_of_forall_le_of_mem_convexHull {a b : E →ᵃ[𝕜] F} {s : Set E}
    (h : ∀ x ∈ s, a x ≤ b x) {x : E} (hx : x ∈ convexHull 𝕜 s) : a x ≤ b x := by
  have hc : Convex 𝕜 {y | a y ≤ b y} := by
    convert (convex_Ici (0 : F)).affine_preimage (b - a) using 1
    ext y
    simp [sub_nonneg]
  exact convexHull_min (fun y hy ↦ h y hy) hc hx

end Convex

open Bornology Metric Topology
open scoped Pointwise

section Displacement

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] {C : Set E} {c : E}

variable (C c) in
/-- The displacements from `c` inside `C`, read in the direction of the affine span of `C`, are
the preimage of the translate `-c +ᵥ C`. -/
lemma setOf_add_mem_eq_preimage :
    {v : (affineSpan 𝕜 C).direction | c + (v : E) ∈ C} =
      (affineSpan 𝕜 C).direction.subtype ⁻¹' ((-c) +ᵥ C) := by
  ext v
  simp [mem_vadd_set_iff_neg_vadd_mem]

/-- For convex `C` and any `c`, the displacements `v` in the direction of `affineSpan 𝕜 C`
with `c + v ∈ C` form a convex set. -/
lemma convex_setOf_add_mem [PartialOrder 𝕜] (hconv : Convex 𝕜 C) :
    Convex 𝕜 {v : (affineSpan 𝕜 C).direction | c + (v : E) ∈ C} := by
  rw [setOf_add_mem_eq_preimage]
  exact (hconv.vadd (-c)).linear_preimage _

section ContinuousAdd

variable [TopologicalSpace E] [ContinuousAdd E]

/-- Displacements from a point into a closed set form a closed set in its affine direction. -/
lemma isClosed_setOf_add_mem (hcl : IsClosed C) :
    IsClosed {v : (affineSpan 𝕜 C).direction | c + (v : E) ∈ C} :=
  hcl.preimage (f := fun v : (affineSpan 𝕜 C).direction ↦ c + (v : E)) (by fun_prop)

/-- For a point `c` of the intrinsic interior of `C`, the displacements `v` in the direction of
the affine span of `C` with `c + v ∈ C` form a neighbourhood of `0`. -/
theorem setOf_add_mem_mem_nhds_of_mem_intrinsicInterior (hc : c ∈ intrinsicInterior 𝕜 C) :
    {v : (affineSpan 𝕜 C).direction | c + (v : E) ∈ C} ∈ 𝓝 0 := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hc
  -- Translating the direction by `y` is a continuous map into the affine span sending `0` to `y`.
  let φ : (affineSpan 𝕜 C).direction → affineSpan 𝕜 C :=
    fun v ↦ ⟨(v : E) + y,
      by simpa using AffineSubspace.vadd_mem_of_mem_direction v.property y.property⟩
  have hφ : Continuous φ := (by fun_prop : Continuous fun v : (affineSpan 𝕜 C).direction ↦
    (v : E) + y).subtype_mk _
  have hφ0 : φ 0 = y := Subtype.ext (zero_add _)
  refine Filter.mem_of_superset
    (hφ.continuousAt.preimage_mem_nhds (hφ0 ▸ isOpen_interior.mem_nhds hy)) fun v hv ↦ ?_
  simpa [φ, add_comm] using interior_subset hv

variable [TopologicalSpace 𝕜] [ContinuousSMul 𝕜 E]

/-- From a point `c` of the intrinsic interior of `C`, every sufficiently small move `ε • v` along
a direction `v` of the affine span of `C` stays in `C`. -/
theorem eventually_add_smul_mem_of_mem_intrinsicInterior (hc : c ∈ intrinsicInterior 𝕜 C)
    {v : E} (hv : v ∈ (affineSpan 𝕜 C).direction) : ∀ᶠ ε in 𝓝 (0 : 𝕜), c + ε • v ∈ C := by
  have hcont : Continuous fun ε : 𝕜 ↦ (ε • ⟨v, hv⟩ : (affineSpan 𝕜 C).direction) := by fun_prop
  simpa using (hcont.tendsto' 0 0 (zero_smul 𝕜 _)).eventually
    (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc)

end ContinuousAdd

/-- `c + v` lies in the intrinsic frontier of `C` iff `v` lies in the frontier, within the
direction of the affine span of `C`, of the displacement set `{w | c + w ∈ C}`. -/
lemma add_mem_intrinsicFrontier_iff [TopologicalSpace E] [IsTopologicalAddGroup E]
    (v : (affineSpan 𝕜 C).direction) :
    c + (v : E) ∈ intrinsicFrontier 𝕜 C ↔
      v ∈ frontier {w : (affineSpan 𝕜 C).direction | c + (w : E) ∈ C} := by
  by_cases hc : c ∈ affineSpan 𝕜 C
  swap
  · -- A displacement `w` in the direction with `c + w` in the span puts `c` in the span.
    have key (w : (affineSpan 𝕜 C).direction) (h : c + (w : E) ∈ affineSpan 𝕜 C) :
        c ∈ affineSpan 𝕜 C := by
      have := AffineSubspace.vadd_mem_of_mem_direction (neg_mem w.property) h
      rwa [vadd_eq_add, show -(w : E) + (c + w) = c by abel] at this
    have hempty : {w : (affineSpan 𝕜 C).direction | c + (w : E) ∈ C} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw ↦ hc (key w (subset_affineSpan 𝕜 C hw))
    rw [hempty, frontier_empty]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, -, hy⟩
    exact hc (key v (hy ▸ y.property))
  let cA : affineSpan 𝕜 C := ⟨c, hc⟩
  let : Nonempty (affineSpan 𝕜 C) := ⟨cA⟩
  let e := Homeomorph.vaddConst cA
  have he (w : (affineSpan 𝕜 C).direction) : (e w : E) = c + (w : E) := by
    simp [e, Homeomorph.vaddConst, cA, add_comm]
  rw [intrinsicFrontier, ← image_frontier_preimage_comp e e.isHomeomorph]
  simp only [Function.comp_def, he]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have : w = v := Subtype.ext (add_left_cancel hwv)
    exact this ▸ hw
  · exact fun hv ↦ ⟨v, hv, rfl⟩

end Displacement

section OrderedFieldModule

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul 𝕜 E] {C : Set E} {c : E}

/-- Any point of the affine span of `C` can be extended past an intrinsic-interior point of `C`
along an open segment into `C`, without convexity or finite dimension. -/
theorem exists_mem_and_mem_openSegment_of_mem_intrinsicInterior (hc : c ∈ intrinsicInterior 𝕜 C)
    {y : E} (hy : y ∈ affineSpan 𝕜 C) : ∃ z ∈ C, c ∈ openSegment 𝕜 y z := by
  have hv : c - y ∈ (affineSpan 𝕜 C).direction :=
    AffineSubspace.vsub_mem_direction (intrinsicInterior_subset_affineSpan hc) hy
  have he := eventually_add_smul_mem_of_mem_intrinsicInterior hc hv
  obtain ⟨ε, hε, hεpos⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hεpos : 0 < ε := mem_Ioi.1 hεpos
  refine ⟨_, hε, mem_openSegment_iff_div.mpr ⟨ε, 1, hεpos, zero_lt_one, ?_⟩⟩
  match_scalars <;> field_simp <;> ring

/-- An affine function into an ordered vector space which is nonnegative on a set `C` and vanishes
at an intrinsic interior point `c` of `C` vanishes on all of `C`. -/
theorem eq_zero_of_nonneg_of_mem_intrinsicInterior {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [PartialOrder F] [IsOrderedAddMonoid F] [PosSMulMono 𝕜 F]
    {g : E →ᵃ[𝕜] F} (hg : ∀ y ∈ C, 0 ≤ g y)
    (hc : c ∈ intrinsicInterior 𝕜 C) (hgc : g c = 0) {y : E} (hy : y ∈ C) : g y = 0 := by
  obtain ⟨z, hz, a, b, ha, hb, hab, he⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hc (subset_affineSpan 𝕜 C hy)
  have heq := congrArg g he
  rw [Convex.combo_affine_apply hab, hgc] at heq
  have hgy : a • g y = 0 :=
    ((add_eq_zero_iff_of_nonneg_left (smul_nonneg ha.le (hg y hy))
      (smul_nonneg hb.le (hg z hz))).1 heq).1
  exact (smul_eq_zero.1 hgy).resolve_left ha.ne'

/-- If `a ≤ b` on `s` for two affine functions, with equality at an intrinsic interior point of
the convex hull of `s`, then `a = b` on the whole convex hull. -/
theorem eq_of_le_of_mem_intrinsicInterior {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [PartialOrder F] [IsOrderedAddMonoid F] [PosSMulMono 𝕜 F]
    {a b : E →ᵃ[𝕜] F} {s : Set E}
    (h : ∀ x ∈ s, a x ≤ b x) {x y : E} (hx : x ∈ intrinsicInterior 𝕜 (convexHull 𝕜 s))
    (hxe : a x = b x) (hy : y ∈ convexHull 𝕜 s) : a y = b y := by
  have := eq_zero_of_nonneg_of_mem_intrinsicInterior (g := b - a)
    (fun z hz ↦ by simpa [sub_nonneg] using le_of_forall_le_of_mem_convexHull h hz) hx
    (by simp [hxe]) hy
  exact (sub_eq_zero.mp this).symm

/-- A subset `u` of a convex set `s` meeting the intrinsic interior of `s` has its intrinsic
interior inside that of `s`. -/
theorem intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty {s u : Set E}
    (hs : Convex 𝕜 s) (hus : u ⊆ s) (h : (u ∩ intrinsicInterior 𝕜 s).Nonempty) :
    intrinsicInterior 𝕜 u ⊆ intrinsicInterior 𝕜 s := by
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul 𝕜 E }
  intro y hy
  obtain ⟨z, hzu, hzs⟩ := h
  obtain ⟨w, hw, hseg⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hy (subset_affineSpan 𝕜 u hzu)
  exact hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hzs
    (subset_intrinsicClosure (hus hw)) hseg

/-- **The intrinsic interior of an intersection** (Rockafellar, Theorem 6.5). If the intrinsic
interiors of two convex sets meet, the intrinsic interior of their intersection is the
intersection of their intrinsic interiors. -/
theorem intrinsicInterior_inter {s t : Set E} (hs : Convex 𝕜 s) (ht : Convex 𝕜 t)
    (h : (intrinsicInterior 𝕜 s ∩ intrinsicInterior 𝕜 t).Nonempty) :
    intrinsicInterior 𝕜 (s ∩ t) = intrinsicInterior 𝕜 s ∩ intrinsicInterior 𝕜 t := by
  obtain ⟨z, hzs, hzt⟩ := h
  have hz : z ∈ s ∩ t := ⟨intrinsicInterior_subset hzs, intrinsicInterior_subset hzt⟩
  exact (subset_inter
    (intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty hs inter_subset_left ⟨z, hz, hzs⟩)
    (intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty ht inter_subset_right
      ⟨z, hz, hzt⟩)).antisymm intrinsicInterior_inter_intrinsicInterior_subset

end OrderedFieldModule

/-! ### A closed bounded convex set as a ball around an intrinsic interior point -/

/-- The gauge of the displacement set agrees with the gauge of the translated set in the
ambient space. -/
lemma gauge_setOf_add_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {c : E}
    (v : (affineSpan ℝ C).direction) :
    gauge {w : (affineSpan ℝ C).direction | c + (w : E) ∈ C} v =
      gauge ((-c) +ᵥ C) (v : E) := by
  rw [setOf_add_mem_eq_preimage]
  exact LinearMap.gauge_preimage _ _ _

/-- Displacements into a bounded set are von Neumann bounded in its affine direction. -/
lemma isVonNBounded_setOf_add_mem {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {C : Set E} {c : E} (hb : IsBounded C) :
    IsVonNBounded 𝕜 {v : (affineSpan 𝕜 C).direction | c + (v : E) ∈ C} := by
  refine NormedSpace.isVonNBounded_of_isBounded 𝕜 ?_
  obtain ⟨r, hr⟩ := hb.subset_closedBall c
  refine (isBounded_closedBall (x := (0 : (affineSpan 𝕜 C).direction)) (r := r)).subset
    fun v hv ↦ ?_
  have hv' := hr hv
  rw [mem_closedBall, dist_self_add_left] at hv'
  rwa [mem_closedBall_zero_iff, ← Submodule.norm_coe]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {c : E}

/-- The gauge of the translated set in its affine direction is positive exactly away from
zero, for a bounded set with an intrinsic interior center. -/
lemma gauge_setOf_add_mem_pos_iff (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C)
    (v : (affineSpan ℝ C).direction) :
    0 < gauge {w : (affineSpan ℝ C).direction | c + (w : E) ∈ C} v ↔ v ≠ 0 :=
  gauge_pos (absorbent_nhds_zero (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc))
    (isVonNBounded_setOf_add_mem hb)

/-- **A closed bounded convex set is a ball around each intrinsic interior point.** For a closed
bounded convex set `C` of a real normed space and a point `c` of its intrinsic interior, the closed
unit ball of the direction of the affine span of `C` is homeomorphic to `C`. The homeomorphism
sends `0` to `c` and `v` to `c + (‖v‖ / gauge (-c +ᵥ C) v) • v`
(`TauCeti.coe_convexClosedBallHomeomorph_apply`): it rescales the ray through `v` by Mathlib's
`gaugeRescaleHomeomorph`, then translates by `c`. -/
noncomputable def convexClosedBallHomeomorph (hconv : Convex ℝ C) (hcl : IsClosed C)
    (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C) :
    closedBall (0 : (affineSpan ℝ C).direction) 1 ≃ₜ C :=
  let V := (affineSpan ℝ C).direction
  let S : Set V := {v | c + (v : E) ∈ C}
  have hcspan : c ∈ affineSpan ℝ C := subset_affineSpan ℝ C (intrinsicInterior_subset hc)
  -- The gauge rescaling carries the closed unit ball of `V` onto the closed set `S`.
  have hg := image_gaugeRescaleHomeomorph_closure (convex_closedBall (0 : V) 1)
    (closedBall_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_closedBall ℝ V 1)
    (convex_setOf_add_mem hconv) (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc)
    (isVonNBounded_setOf_add_mem hb)
  have hgS : _ '' closedBall (0 : V) 1 = S := by
    rwa [closure_closedBall, (isClosed_setOf_add_mem hcl).closure_eq] at hg
  ((Homeomorph.image _ _).trans (Homeomorph.setCongr hgS)).trans
    { toFun v := ⟨c + (v : V), v.property⟩
      invFun x := ⟨⟨(x : E) - c, by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C x.property) hcspan⟩,
        by simp [S]⟩
      left_inv v := by ext; simp
      right_inv x := by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The convex-ball homeomorphism is gauge rescaling followed by translation by `c`. -/
theorem coe_convexClosedBallHomeomorph_apply_eq_gaugeRescale (hconv : Convex ℝ C)
    (hcl : IsClosed C) (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C)
    (v : closedBall (0 : (affineSpan ℝ C).direction) 1) :
    (convexClosedBallHomeomorph hconv hcl hb hc v : E) =
      c + ((gaugeRescale (closedBall 0 1)
        {w : (affineSpan ℝ C).direction | c + (w : E) ∈ C} v :
          (affineSpan ℝ C).direction) : E) := (rfl)

/-- `TauCeti.convexClosedBallHomeomorph` in explicit coordinates: `v` is sent to
`c + (‖v‖ / gauge (-c +ᵥ C) v) • v`. -/
theorem coe_convexClosedBallHomeomorph_apply (hconv : Convex ℝ C) (hcl : IsClosed C)
    (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C)
    (v : closedBall (0 : (affineSpan ℝ C).direction) 1) :
    (convexClosedBallHomeomorph hconv hcl hb hc v : E) =
      c + (‖(v : E)‖ / gauge ((-c) +ᵥ C) (v : E)) • (v : E) := by
  rw [coe_convexClosedBallHomeomorph_apply_eq_gaugeRescale,
    gaugeRescale_def, gauge_closedBall zero_le_one, gauge_setOf_add_mem, div_one,
    Submodule.coe_smul, ← Submodule.norm_coe]

/-- `TauCeti.convexClosedBallHomeomorph` sends the centre of the ball to `c`. -/
@[simp]
theorem coe_convexClosedBallHomeomorph_zero (hconv : Convex ℝ C) (hcl : IsClosed C)
    (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C) :
    (convexClosedBallHomeomorph hconv hcl hb hc ⟨0, mem_closedBall_self zero_le_one⟩ : E) = c := by
  simp [coe_convexClosedBallHomeomorph_apply]

/-- The inverse convex-ball homeomorphism translates by `-c`, then rescales by the gauge. -/
theorem coe_convexClosedBallHomeomorph_symm_apply_eq_gaugeRescale (hconv : Convex ℝ C)
    (hcl : IsClosed C) (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C) (x : C) :
    (((convexClosedBallHomeomorph hconv hcl hb hc).symm x : (affineSpan ℝ C).direction) : E) =
      ((gaugeRescale {w : (affineSpan ℝ C).direction | c + (w : E) ∈ C} (closedBall 0 1)
        ⟨(x : E) - c, by
          simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C x.property)
            (subset_affineSpan ℝ C (intrinsicInterior_subset hc))⟩ :
              (affineSpan ℝ C).direction) : E) := (rfl)

/-- The inverse of `TauCeti.convexClosedBallHomeomorph` in explicit coordinates: `x` is sent to
`(gauge (-c +ᵥ C) (x - c) / ‖x - c‖) • (x - c)`. -/
theorem coe_convexClosedBallHomeomorph_symm_apply (hconv : Convex ℝ C) (hcl : IsClosed C)
    (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C) (x : C) :
    (((convexClosedBallHomeomorph hconv hcl hb hc).symm x : (affineSpan ℝ C).direction) : E) =
      (gauge ((-c) +ᵥ C) ((x : E) - c) / ‖(x : E) - c‖) • ((x : E) - c) := by
  rw [coe_convexClosedBallHomeomorph_symm_apply_eq_gaugeRescale,
    gaugeRescale_def, gauge_closedBall zero_le_one, gauge_setOf_add_mem, div_one,
    Submodule.coe_smul, ← Submodule.norm_coe]

/-- The unit sphere corresponds exactly to the intrinsic frontier under the convex-ball
homeomorphism. No full-dimensionality assumption is needed. Use this as an explicit rewrite;
the native simp normal form expands membership in the intrinsic frontier. -/
theorem coe_convexClosedBallHomeomorph_mem_intrinsicFrontier_iff (hconv : Convex ℝ C)
    (hcl : IsClosed C) (hb : IsBounded C) (hc : c ∈ intrinsicInterior ℝ C)
    (v : closedBall (0 : (affineSpan ℝ C).direction) 1) :
    (convexClosedBallHomeomorph hconv hcl hb hc v : E) ∈ intrinsicFrontier ℝ C ↔
      ‖v.val‖ = 1 := by
  rw [coe_convexClosedBallHomeomorph_apply_eq_gaugeRescale,
    add_mem_intrinsicFrontier_iff,
    ← gauge_eq_one_iff_mem_frontier (convex_setOf_add_mem hconv)
      (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc),
    gauge_gaugeRescale _
      (absorbent_nhds_zero (setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc))
      (isVonNBounded_setOf_add_mem hb), gauge_closedBall zero_le_one, div_one]

end TauCeti

namespace Convex

/-- The intrinsic interior of a convex set is convex. -/
protected theorem intrinsicInterior {𝕜 V : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul 𝕜 V]
    {s : Set V} (hs : Convex 𝕜 s) : Convex 𝕜 (intrinsicInterior 𝕜 s) := by
  have : IsTopologicalAddGroup V := { toContinuousNeg := .of_continuousConstSMul 𝕜 V }
  exact convex_iff_forall_pos.2 fun _ hx _ hy a b ha hb hab =>
    hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha, hb, hab, rfl⟩

/-- **Intrinsic interior points by prolongation** (Rockafellar, *Convex Analysis*, Theorem 6.4).
A point `x` is in the intrinsic interior of a nonempty convex set `C` with finite-dimensional
affine span, in a Hausdorff real topological vector space, if and only if every segment from a
point of `C` to `x` can be prolonged beyond `x` within `C`. -/
theorem mem_intrinsicInterior_iff_forall_exists_mem_openSegment {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {C : Set V} [FiniteDimensional ℝ (vectorSpan ℝ C)] (hC : Convex ℝ C) (hne : C.Nonempty)
    {x : V} : x ∈ intrinsicInterior ℝ C ↔ ∀ y ∈ C, ∃ z ∈ C, x ∈ openSegment ℝ y z := by
  refine ⟨fun hx y hy ↦ TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx
    (subset_affineSpan ℝ C hy), fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := hC.intrinsicInterior_nonempty.2 hne
  obtain ⟨z, hz, hx⟩ := h y (intrinsicInterior_subset hy)
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
    (subset_intrinsicClosure hz) hx

/-- A convex set meeting a set and avoiding its intrinsic frontier meets its affine span
only inside that set. Neither set needs to be closed. -/
theorem inter_affineSpan_subset {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {S U : Set V} (hU : Convex ℝ U)
    (hUS : (U ∩ S).Nonempty) (hfr : Disjoint U (intrinsicFrontier ℝ S)) :
    U ∩ affineSpan ℝ S ⊆ S := by
  have : IsTopologicalAddGroup V := { toContinuousNeg := .of_continuousConstSMul ℝ V }
  rintro z ⟨hzU, hzA⟩
  obtain ⟨w, hwU, hwP⟩ := hUS
  let g : unitInterval → affineSpan ℝ S := fun r =>
    ⟨AffineMap.lineMap w z (r : ℝ),
      AffineMap.lineMap_mem _ (subset_affineSpan ℝ S hwP) hzA⟩
  have hg : Continuous g :=
    (AffineMap.lineMap_continuous.comp continuous_subtypeVal).subtype_mk _
  let B : Set (affineSpan ℝ S) := (↑) ⁻¹' S
  have havoid : Set.range g ⊆ (frontier B)ᶜ := by
    rintro _ ⟨r, rfl⟩ hr
    exact hfr.notMem_of_mem_left (hU.lineMap_mem hwU hzU r.property) ⟨g r, hr, rfl⟩
  rw [compl_frontier_eq_union_interior] at havoid
  rcases (isPreconnected_range hg).subset_or_subset isOpen_interior isOpen_interior
      (disjoint_compl_right.mono interior_subset interior_subset) havoid with hin | hout
  · simpa [B, g] using interior_subset (hin (Set.mem_range_self 1))
  · have := interior_subset (hout (Set.mem_range_self 0))
    exact (this (by simpa [B, g] using hwP)).elim

end Convex

/-! ### Intrinsic interiors of affine and linear images -/

namespace AffineMap

open Filter Topology

section FiniteDimensionalDomain

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F]

/-- An affine map sends intrinsic interior points of any set with finite-dimensional affine span,
convex or not, to intrinsic interior points of its image. -/
theorem image_intrinsicInterior_subset (f : E →ᵃ[𝕜] F) (C : Set E)
    [FiniteDimensional 𝕜 (vectorSpan 𝕜 C)] :
    f '' intrinsicInterior 𝕜 C ⊆ intrinsicInterior 𝕜 (f '' C) := by
  have : FiniteDimensional 𝕜 (affineSpan 𝕜 C).direction := by
    rwa [direction_affineSpan]
  rintro _ ⟨x, hx, rfl⟩
  have hspan : (affineSpan 𝕜 C).map f = affineSpan 𝕜 (f '' C) := AffineSubspace.map_span f C
  have hfx : f x ∈ affineSpan 𝕜 (f '' C) :=
    hspan ▸ AffineSubspace.mem_map_of_mem f (TauCeti.intrinsicInterior_subset_affineSpan hx)
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨hfx, ?_⟩
  -- The displacements `v` from `x` inside `C` form a neighbourhood of `0` in the direction of
  -- the affine span of `C`; the linear part of `f` maps it onto a neighbourhood of `0` in the
  -- direction of the affine span of `f '' C`.
  let g := f.linear.submoduleMap (affineSpan 𝕜 C).direction
  have hN := (LinearMap.isOpenMap_of_finiteDimensional g
    (LinearMap.submoduleMap_surjective _ _)).image_mem_nhds
    (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx)
  rw [map_zero, mem_nhds_subtype] at hN
  obtain ⟨U, hU, hUN⟩ := hN
  have ht : Tendsto (fun y ↦ y - f x) (𝓝 (f x)) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  filter_upwards [ht hU] with y hyU hy
  have hyd : y - f x ∈ (affineSpan 𝕜 C).direction.map f.linear := by
    rw [← AffineSubspace.map_direction, hspan]
    exact AffineSubspace.vsub_mem_direction hy hfx
  obtain ⟨v, hv, hvy⟩ := hUN (a := ⟨y - f x, hyd⟩) hyU
  have hfv : f.linear v = y - f x := by
    simpa [g] using congrArg Subtype.val hvy
  refine ⟨x + v, hv, ?_⟩
  rw [add_comm, ← vadd_eq_add, f.map_vadd]
  simp [hfv]

end FiniteDimensionalDomain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] {C : Set E}

/-- **The intrinsic interior of an affine image** (Rockafellar, *Convex Analysis*, Theorem 6.6).
For an affine map `f` and a convex set `C` with finite-dimensional affine span in a Hausdorff
real topological vector space, the
intrinsic interior of `f '' C` is the image of the intrinsic interior of `C`. Convexity is
needed: the unit circle in `ℝ²` has empty intrinsic interior, while its projection to a
coordinate axis is a segment. -/
theorem intrinsicInterior_image (f : E →ᵃ[ℝ] F) [FiniteDimensional ℝ (vectorSpan ℝ C)]
    (hC : Convex ℝ C) :
    intrinsicInterior ℝ (f '' C) = f '' intrinsicInterior ℝ C := by
  refine subset_antisymm (fun y hy ↦ ?_) (f.image_intrinsicInterior_subset C)
  -- Extend the segment from the image `f z` of an intrinsic interior point `z` of `C` a little
  -- past `y`, to some `f x`; then `y` is the image of a point of the open segment from `z` to
  -- `x`, which lies in the intrinsic interior of `C`.
  obtain ⟨z, hz⟩ := hC.intrinsicInterior_nonempty.2
    (image_nonempty.1 ⟨y, intrinsicInterior_subset hy⟩)
  obtain ⟨_, ⟨x, hx, rfl⟩, hyseg⟩ :=
    TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hy
      (subset_affineSpan ℝ _ (mem_image_of_mem f (intrinsicInterior_subset hz)))
  rw [← image_openSegment] at hyseg
  exact image_mono (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
    (subset_intrinsicClosure hx)) hyseg

end AffineMap

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] {C : Set E}

/-- **The intrinsic interior of a linear image** (Rockafellar, *Convex Analysis*, Theorem 6.6).
For a linear map `f` and a convex set `C` with finite-dimensional affine span in a Hausdorff
real topological vector space, the
intrinsic interior of `f '' C` is the image of the intrinsic interior of `C`. -/
theorem intrinsicInterior_image (f : E →ₗ[ℝ] F) [FiniteDimensional ℝ (vectorSpan ℝ C)]
    (hC : Convex ℝ C) :
    intrinsicInterior ℝ (f '' C) = f '' intrinsicInterior ℝ C :=
  f.toAffineMap.intrinsicInterior_image hC

end LinearMap

namespace Convex

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {s t : Set E}

/-- **The intrinsic interior of a sum** (Rockafellar, *Convex Analysis*, Corollary 6.6.2). In a
Hausdorff real topological vector space, the intrinsic interior of the sum of two convex sets
with finite-dimensional affine spans is the
sum of their intrinsic interiors. Unlike `Convex.interior_add`, no nonempty-interior assumption
is needed. -/
theorem intrinsicInterior_add [FiniteDimensional ℝ (vectorSpan ℝ s)]
    [FiniteDimensional ℝ (vectorSpan ℝ t)] (hs : Convex ℝ s) (ht : Convex ℝ t) :
    intrinsicInterior ℝ (s + t) = intrinsicInterior ℝ s + intrinsicInterior ℝ t := by
  have : FiniteDimensional ℝ ((vectorSpan ℝ s).prod (vectorSpan ℝ t)) := by
    rw [← Submodule.range_subtype (vectorSpan ℝ s), ← Submodule.range_subtype (vectorSpan ℝ t),
      ← LinearMap.range_prodMap]
    infer_instance
  have : FiniteDimensional ℝ (vectorSpan ℝ (s ×ˢ t)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_prod_le s t)
  have hf : ⇑(LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) = fun p ↦ p.1 + p.2 := by
    ext; simp
  rw [← add_image_prod, ← add_image_prod, ← intrinsicInterior_prod_eq, ← hf]
  exact (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E).intrinsicInterior_image (hs.prod ht)

/-- **The intrinsic interior of a difference.** In a Hausdorff real topological vector space, the
intrinsic interior of the set of differences of two convex sets with finite-dimensional affine
spans is the set of differences of their intrinsic interiors. -/
theorem intrinsicInterior_sub [FiniteDimensional ℝ (vectorSpan ℝ s)]
    [FiniteDimensional ℝ (vectorSpan ℝ t)] (hs : Convex ℝ s) (ht : Convex ℝ t) :
    intrinsicInterior ℝ (s - t) = intrinsicInterior ℝ s - intrinsicInterior ℝ t := by
  let e : E ≃ᴬ[ℝ] E := (ContinuousLinearEquiv.neg ℝ).toContinuousAffineEquiv
  have hneg : intrinsicInterior ℝ (-t) = -intrinsicInterior ℝ t := by
    simpa [e, Set.image_neg_eq_neg] using e.intrinsicInterior_image t
  have : FiniteDimensional ℝ (vectorSpan ℝ (-t)) := by
    have he : e.toAffineMap '' t = -t := by simp [e, Set.image_neg_eq_neg]
    rw [← he, ← e.toAffineMap.map_vectorSpan]
    infer_instance
  rw [sub_eq_add_neg, sub_eq_add_neg, hs.intrinsicInterior_add ht.neg, hneg]

end Convex
