/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.Connected.Basic
public import TauCeti.Topology.Frontier

import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.Metric
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The local-to-global principle for convexity

Let `f : X → E` be a continuous proper map from a connected Hausdorff space to a
finite-dimensional real normed space. Suppose that `f` is *locally convex*: every point of `X`
lies in an open set `U` (a *convexity chart*, `TauCeti.IsConvexChart f U`) such that

* the image `f '' U` is convex,
* `f` maps every open subset of `U` onto a relatively open subset of `f '' U`, and
* every fibre `U ∩ f ⁻¹' {v}` of `f` in `U` is preconnected.

Then `f` is globally convex: its image is convex
(`IsProperMap.convex_range_of_isConvexChart`) and all of its fibres are preconnected, so connected
over points of the image (`IsProperMap.isPreconnected_preimage_singleton_of_isConvexChart`).
This is the local-to-global principle of Condevaux, Dazord and Molino and of Hilgert, Neeb and
Plank, the global step of their proofs of the convexity theorems of Atiyah, Guillemin–Sternberg and
Kirwan for moment maps: there, near each point, the moment map is open onto a convex cone with
connected fibres, and then a neighbourhood of the point is a convexity chart
(`TauCeti.exists_isConvexChart_inter_preimage_ball`). For a closed embedding `f` it is the theorem
of Tietze and Nakajima that a closed connected locally convex subset of `ℝⁿ` is convex.

More generally, `f` may take its values in a convex open set `W ⊆ E` and be proper only as a map to
`W` (`IsProperMap.convex_range_of_codRestrict_of_isConvexChart`,
`IsProperMap.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart`); the statements
above are the case `W = E`. A proper map restricted to the preimage of a convex open set `W` is of
this kind. This is the form in which the principle enters the proof of Kirwan's convexity theorem,
where it is applied to the torus moment map of a symplectic cross-section, which is proper only as
a map to an open subset of the Weyl chamber.

## Proof

The proof is a metric argument in the spirit of Hilgert, Neeb and Plank. Two points are *linked*
when they lie in a common convexity chart, and the *chain distance* `ρ x y` is the infimum of the
lengths `∑ ‖f xᵢ - f xᵢ₊₁‖` of chains of linked points from `x` to `y`. Connectedness of `X` makes
it finite, and it is at least `‖f x - f y‖`. Its key properties are:

* `ρ` is continuous, and it equals `‖f a - f b‖` for points `a, b` of a common chart.
* (Midpoints.) For `t ∈ [0, 1]` there is a point `m` with `ρ x m = t ρ x y` and
  `ρ m y = (1 - t) ρ x y`: split almost minimal chains at the fraction `t` of their length, and take
  a cluster point of the splitting points. Their images lie in the ellipse
  `{v | ‖f x - v‖ + ‖v - f y‖ ≤ ρ x y + δ}` for small errors `δ`, so they lie in a compact set as
  soon as one such ellipse lies in `W`, `f` being proper into `W`.
* (Local rigidity.) Fibre components of `f` are compact. The convexity charts meeting the fibre
  component `C` of a point `p` glue, after shrinking to the preimage of a small ball, to one
  convexity chart `N` containing `C`, whose fibre through `p` is exactly `C`. Separating `C` from
  the rest of its fibre, a chain from `p` that leaves `N` crosses a frontier through a segment of
  some chart, so points `a` with `ρ p a` small lie in `N`. Then `ρ a b = ‖f a - f b‖` whenever
  `ρ p a` and `ρ p b` are small, uniformly for `p` in a compact set.
* (Straightening.) Repeated midpoints cut `x, y` into `n` steps `zᵢ` of chain length `ρ x y / n`.
  When the steps are shorter than the rigidity radius, the images of three consecutive points are
  spaced by `ρ x y / n` and their outer distance is `2 ρ x y / n`, so in a strictly convex norm the
  steps `f zᵢ₊₁ - f zᵢ` are all equal and `‖f y - f x‖ = ρ x y`.

This applies to every pair `x, y` some ellipse of which, with parameter larger than `ρ x y`, lies in
`W`. The pairs with `ρ x y = ‖f x - f y‖` form a clopen set: it is closed by continuity, and open
because for such a pair the degenerate ellipse with parameter `ρ x y` is the segment `[f x, f y]`,
a compact subset of the convex open set `W`, so the slightly larger ellipses of all nearby pairs
lie in `W` as well. Hence `ρ x y = ‖f x - f y‖` everywhere.

So the image of the midpoint at fraction `t` is the point of `[f x, f y]` at fraction `t`, which
proves convexity, and two points of a fibre have chain distance `0`, so by local rigidity they lie
in the same fibre component. The general finite-dimensional statement follows by transporting the
norm to a Euclidean one.

## Main definitions

* `TauCeti.IsConvexChart f U`: `U` is a convexity chart of `f`.

## Main results

* `TauCeti.IsConvexChart.isPreconnected_inter_preimage`: in a convexity chart, the preimage of a
  preconnected subset of the image is preconnected.
* `TauCeti.exists_isConvexChart_inter_preimage_ball`: a map that is open onto a convex set near a
  point, with preconnected fibres there, has a convexity chart around that point.
* `Convex.linear_image_ball_inter_mem_nhdsWithin`: a real linear functional maps the trace on a
  convex set of a ball around one of its points onto a relative neighbourhood of the image point.
* `TauCeti.IsConvexChart.linearMap_comp`: a convexity chart of a map is one of its composite with
  any real linear functional.
* `TauCeti.IsConvexChart.source_inter_preimage`: convexity charts of a map read in a chart give
  convexity charts of the map.
* `TauCeti.isConvexChart_source_inter_preimage`: a map reading as an open linear map in a chart
  has the preimages of open convex sets as convexity charts.
* `IsProperMap.convex_range_of_codRestrict_of_isConvexChart`: a locally convex map from a
  connected Hausdorff space, proper into a convex open set, has convex image.
* `IsProperMap.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart`: its fibres are
  preconnected, so connected over points of the image.
* `IsProperMap.convex_range_of_isConvexChart`: a proper locally convex map from a connected
  Hausdorff space has convex image.
* `IsProperMap.isPreconnected_preimage_singleton_of_isConvexChart`: its fibres are preconnected,
  so connected over points of the image.
* `IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart`: a proper locally convex function to `ℝ`
  on a connected Hausdorff space attains its minimum at each of its local minima.

## References

* J. Hilgert, K.-H. Neeb, W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180, Section 3 (Theorem 3.10).
* M. Condevaux, P. Dazord, P. Molino, *Géométrie du moment*, Travaux du Séminaire Sud-Rhodanien
  de Géométrie I, Publications du Département de Mathématiques de Lyon (1988), 131–160.
* T. Bjorndahl, Y. Karshon, *Revisiting Tietze–Nakajima: local and global convexity for maps*,
  Canadian Journal of Mathematics 62 (2010), 975–993 (maps proper into a convex target set).
-/

public section

open Filter Function Metric Set Topology

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Going from `p` towards any point `k` for a short time `t ∈ (0, 1]` stays in a given ball around
`p`. -/
theorem exists_pos_le_one_add_smul_sub_mem_ball (p k : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p + t • (k - p) ∈ ball p ε := by
  set t := min 1 (ε / (2 * (‖k - p‖ + 1)))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  refine ⟨t, ht0, min_le_left _ _, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  calc t * ‖k - p‖ ≤ ε / (2 * (‖k - p‖ + 1)) * (‖k - p‖ + 1) := by
        gcongr
        · exact min_le_right _ _
        · linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- A linear functional `ℓ` maps the trace on a convex set `K` of a ball around `p ∈ K` onto a
relative neighbourhood of `ℓ p` in `ℓ '' K`: going a short way from `p` towards a point of `K`
reaches every value between `ℓ p` and a value close to it. -/
theorem _root_.Convex.linear_image_ball_inter_mem_nhdsWithin {K : Set E} (hK : Convex ℝ K) {p : E}
    (hp : p ∈ K) {ε : ℝ} (hε : 0 < ε) (ℓ : E →ₗ[ℝ] ℝ) : ℓ '' (ball p ε ∩ K) ∈ 𝓝[ℓ '' K] (ℓ p) := by
  set S := ℓ '' (ball p ε ∩ K)
  have hS : S.OrdConnected :=
    (((convex_ball p ε).inter hK).linear_image ℓ).ordConnected
  have hpS : ℓ p ∈ S := ⟨p, ⟨mem_ball_self hε, hp⟩, rfl⟩
  -- Going from `p` towards `k ∈ K` for a short time `t > 0` stays in the ball, and reaches the
  -- value `ℓ p + t (ℓ k - ℓ p)`, strictly between `ℓ p` and `ℓ k` when they differ.
  have hstep (k : E) (hk : k ∈ K) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ℓ p + t * (ℓ k - ℓ p) ∈ S := by
    obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_le_one_add_smul_sub_mem_ball p k hε
    exact ⟨t, ht0, ht1, p + t • (k - p), ⟨ht, hK.add_smul_sub_mem hp hk ⟨ht0.le, ht1⟩⟩,
      by simp [map_sub]⟩
  -- Values of `ℓ '' K` above `ℓ p` are reached from some `rUp ∈ S` above `ℓ p`, and values below
  -- from some `rDown ∈ S` below it; between `rDown` and `rUp` everything lies in `S`.
  have hup : ∃ r, ℓ p < r ∧ ∀ c ∈ ℓ '' K, ℓ p ≤ c → c < r → c ∈ S := by
    by_cases h : ∃ k ∈ K, ℓ p < ℓ k
    · obtain ⟨k, hk, hlt⟩ := h
      obtain ⟨t, ht0, -, ht⟩ := hstep k hk
      refine ⟨_, lt_add_of_pos_right _ (mul_pos ht0 (sub_pos.2 hlt)), fun c _ hc hcr ↦ ?_⟩
      exact hS.out hpS ht ⟨hc, hcr.le⟩
    · push Not at h
      refine ⟨ℓ p + 1, lt_add_one _, ?_⟩
      rintro _ ⟨k, hk, rfl⟩ hc -
      rwa [le_antisymm (h k hk) hc]
  have hdown : ∃ r, r < ℓ p ∧ ∀ c ∈ ℓ '' K, c ≤ ℓ p → r < c → c ∈ S := by
    by_cases h : ∃ k ∈ K, ℓ k < ℓ p
    · obtain ⟨k, hk, hlt⟩ := h
      obtain ⟨t, ht0, -, ht⟩ := hstep k hk
      refine ⟨_, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht0 (sub_neg.2 hlt)),
        fun c _ hc hcr ↦ ?_⟩
      exact hS.out ht hpS ⟨hcr.le, hc⟩
    · push Not at h
      refine ⟨ℓ p - 1, sub_one_lt _, ?_⟩
      rintro _ ⟨k, hk, rfl⟩ hc -
      rwa [le_antisymm hc (h k hk)]
  obtain ⟨rUp, hrUp, hSUp⟩ := hup
  obtain ⟨rDown, hrDown, hSDown⟩ := hdown
  refine mem_nhdsWithin.2 ⟨Ioo rDown rUp, isOpen_Ioo, ⟨hrDown, hrUp⟩,
    fun c ⟨⟨hcDown, hcUp⟩, hcK⟩ ↦ ?_⟩
  rcases le_total (ℓ p) c with hc | hc
  · exact hSUp c hcK hc hcUp
  · exact hSDown c hcK hc hcDown

/-- A *convexity chart* of a map `f : X → E` is an open set `U` on which `f` is a convex map onto
its image: the image `f '' U` is convex, `f` sends open subsets of `U` onto relatively open
subsets of `f '' U`, and every fibre of `f` in `U` is preconnected. A map all of whose points lie in
convexity charts is called locally convex; `TauCeti.exists_isConvexChart_inter_preimage_ball`
produces convexity charts from local convexity data, such as a map that is open onto a convex cone
near a point. -/
structure IsConvexChart (f : X → E) (U : Set X) : Prop where
  /-- A convexity chart is open. -/
  isOpen : IsOpen U
  /-- The image of a convexity chart is convex. -/
  convex_image : Convex ℝ (f '' U)
  /-- The map is open from a convexity chart onto its image. -/
  image_mem_nhdsWithin : ∀ W ⊆ U, IsOpen W → ∀ x ∈ W, f '' W ∈ 𝓝[f '' U] (f x)
  /-- The fibres of the map in a convexity chart are preconnected. -/
  isPreconnected_inter_preimage_singleton : ∀ v, IsPreconnected (U ∩ f ⁻¹' {v})

namespace IsConvexChart

variable {f : X → E} {U : Set X}

/-- In a convexity chart `U` of `f`, the preimage `U ∩ f ⁻¹' S` of a preconnected subset `S` of the
image is preconnected: a map that is open onto its image with preconnected fibres has preconnected
preimages of preconnected sets. -/
theorem isPreconnected_inter_preimage (hU : IsConvexChart f U) {S : Set E} (hS : IsPreconnected S)
    (hSU : S ⊆ f '' U) : IsPreconnected (U ∩ f ⁻¹' S) := by
  intro u v hu hv hcover ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  -- Each fibre over `S` is a preconnected subset of `u ∪ v` missing `u ∩ v`, so the images
  -- `f '' (U ∩ u)` and `f '' (U ∩ v)` are disjoint on `S`.
  have hdisj : ∀ s ∈ S, s ∈ f '' (U ∩ u) → s ∉ f '' (U ∩ v) := by
    rintro s hs ⟨x, ⟨hxU, hxu⟩, rfl⟩ ⟨y, ⟨hyU, hyv⟩, hyx⟩
    have hS' : U ∩ f ⁻¹' {f x} ⊆ U ∩ f ⁻¹' S := fun z ⟨hzU, hz⟩ ↦ by
      rw [mem_preimage, mem_singleton_iff] at hz
      exact ⟨hzU, by rwa [mem_preimage, hz]⟩
    obtain ⟨z, hz, hzuv⟩ := hU.isPreconnected_inter_preimage_singleton (f x) u v hu hv
      (hS'.trans hcover) ⟨x, ⟨hxU, rfl⟩, hxu⟩ ⟨y, ⟨hyU, hyx⟩, hyv⟩
    exact hne ⟨z, hS' hz, hzuv⟩
  -- Relatively open pieces of `f '' U` give open sets in `E` with the same trace on `S`.
  have hopen : ∀ w : Set X, IsOpen w → ∀ s ∈ S, s ∈ f '' (U ∩ w) →
      s ∈ interior ((f '' U)ᶜ ∪ f '' (U ∩ w)) := by
    rintro w hw s - ⟨x, hx, rfl⟩
    have := hU.image_mem_nhdsWithin _ inter_subset_left (hU.isOpen.inter hw) x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [mem_nhdsWithin_iff_eventually.1 this] with y hy
    by_cases h : y ∈ f '' U
    · exact Or.inr (hy h)
    · exact Or.inl h
  have htrace : ∀ w : Set X, ∀ s ∈ S, s ∈ interior ((f '' U)ᶜ ∪ f '' (U ∩ w)) →
      s ∈ f '' (U ∩ w) := fun w s hs hsw ↦
    (interior_subset hsw).resolve_left (not_not.2 (hSU hs))
  obtain ⟨s, hs, hsu, hsv⟩ := hS _ _ isOpen_interior isOpen_interior
    (fun s hs ↦ by
      obtain ⟨x, hxU, rfl⟩ := hSU hs
      rcases hcover ⟨hxU, hs⟩ with hxu | hxv
      · exact Or.inl (hopen u hu _ hs ⟨x, ⟨hxU, hxu⟩, rfl⟩)
      · exact Or.inr (hopen v hv _ hs ⟨x, ⟨hxU, hxv⟩, rfl⟩))
    ⟨f a, ha.2, hopen u hu _ ha.2 ⟨a, ⟨ha.1, hau⟩, rfl⟩⟩
    ⟨f b, hb.2, hopen v hv _ hb.2 ⟨b, ⟨hb.1, hbv⟩, rfl⟩⟩
  exact hdisj s hs (htrace u s hs hsu) (htrace v s hs hsv)

/-- In a convexity chart `U` of `f`, the points of `U` lying over a segment between two points of
`f '' U` form a preconnected set. -/
theorem isPreconnected_inter_preimage_segment (hU : IsConvexChart f U) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) : IsPreconnected (U ∩ f ⁻¹' segment ℝ (f x) (f y)) :=
  hU.isPreconnected_inter_preimage (convex_segment _ _).isPreconnected
    (hU.convex_image.segment_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy))

/-- Composing with a continuous linear equivalence `e` preserves convexity charts: a convexity chart
of `f` is one of `e ∘ f`. -/
theorem continuousLinearEquiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsConvexChart f U) (e : E ≃L[ℝ] F) : IsConvexChart (e ∘ f) U where
  isOpen := hU.isOpen
  convex_image := by
    rw [image_comp]
    exact hU.convex_image.linear_image (e : E →ₗ[ℝ] F)
  image_mem_nhdsWithin W hW hWo x hx := by
    have h := e.toHomeomorph.isEmbedding.map_nhdsWithin_eq (f '' U) (f x)
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
    rw [image_comp, image_comp, comp_apply, ← h]
    exact image_mem_map (hU.image_mem_nhdsWithin W hW hWo x hx)
  isPreconnected_inter_preimage_singleton w := by
    convert hU.isPreconnected_inter_preimage_singleton (e.symm w) using 2
    ext x
    simp [e.eq_symm_apply]

/-- Composing with a real linear functional `ℓ` preserves convexity charts: a convexity chart of `f`
is one of `ℓ ∘ f`. The image of `ℓ ∘ f` is an interval, onto which `ℓ ∘ f` is open since `f` is
open onto the convex set `f '' U`. -/
theorem linearMap_comp (hU : IsConvexChart f U) (ℓ : E →ₗ[ℝ] ℝ) : IsConvexChart (ℓ ∘ f) U where
  isOpen := hU.isOpen
  convex_image := by
    rw [image_comp]
    exact hU.convex_image.linear_image ℓ
  image_mem_nhdsWithin W hW hWo x hx := by
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhdsWithin_iff.1 (hU.image_mem_nhdsWithin W hW hWo x hx)
    rw [image_comp, image_comp, comp_apply]
    exact mem_of_superset (hU.convex_image.linear_image_ball_inter_mem_nhdsWithin
      (mem_image_of_mem f (hW hx)) hε ℓ) (image_mono hεW)
  isPreconnected_inter_preimage_singleton w := by
    -- The fibre is the preimage of the convex slice `f '' U ∩ ℓ ⁻¹' {w}` of the image.
    convert hU.isPreconnected_inter_preimage
      (hU.convex_image.inter ((convex_singleton w).linear_preimage ℓ)).isPreconnected
      inter_subset_left using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, comp_apply]
    exact ⟨fun ⟨hxU, hx⟩ ↦ ⟨hxU, mem_image_of_mem f hxU, hx⟩, fun ⟨hxU, _, hx⟩ ↦ ⟨hxU, hx⟩⟩

end IsConvexChart

/-- A cover of `X` by convexity charts of `f` is one by convexity charts of `e ∘ f`. -/
private theorem exists_isConvexChart_continuousLinearEquiv_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E}
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (e : E ≃L[ℝ] F) (x : X) :
    ∃ U, x ∈ U ∧ IsConvexChart (e ∘ f) U :=
  let ⟨U, hx, hU⟩ := hloc x
  ⟨U, hx, hU.continuousLinearEquiv_comp e⟩

/-- **Convexity charts from local convexity data.** Suppose that `f` maps an open set `U` into a
convex set `C`, sending open subsets of `U` onto relative neighbourhoods in `C`, with preconnected
fibres in `U`; for instance `C` may be a convex cone with vertex `f x`, as in a local normal form of
a moment map near `x`. Then `U ∩ f ⁻¹' ball (f x) ε` is a convexity chart of `f` for some
`ε > 0`. -/
theorem exists_isConvexChart_inter_preimage_ball {f : X → E} (hf : Continuous f) {U : Set X}
    (hU : IsOpen U) {C : Set E} (hC : Convex ℝ C) (hUC : f '' U ⊆ C)
    (hopen : ∀ W ⊆ U, IsOpen W → ∀ x ∈ W, f '' W ∈ 𝓝[C] (f x))
    (hfib : ∀ v, IsPreconnected (U ∩ f ⁻¹' {v})) {x : X} (hx : x ∈ U) :
    ∃ ε > 0, IsConvexChart f (U ∩ f ⁻¹' ball (f x) ε) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 (hopen U subset_rfl hU x hx)
  have himage : f '' (U ∩ f ⁻¹' ball (f x) ε) = ball (f x) ε ∩ C := by
    refine Subset.antisymm ?_ fun v hv ↦ ?_
    · rintro _ ⟨y, ⟨hyU, hyB⟩, rfl⟩
      exact ⟨hyB, hUC (mem_image_of_mem f hyU)⟩
    · obtain ⟨y, hyU, rfl⟩ := hεU hv
      exact ⟨y, ⟨hyU, hv.1⟩, rfl⟩
  refine ⟨ε, hε, hU.inter (isOpen_ball.preimage hf), ?_, fun W hW hWo y hy ↦ ?_,
    isPreconnected_inter_preimage_singleton_of_forall_mem_image fun v hv ↦ ?_⟩
  · rw [himage]
    exact (convex_ball _ _).inter hC
  · rw [himage]
    exact nhdsWithin_mono _ inter_subset_right
      (hopen W (hW.trans inter_subset_left) hWo y hy)
  · rw [himage] at hv
    convert hfib v using 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨⟨hyU, _⟩, hyv⟩ ↦ ⟨hyU, hyv⟩, fun ⟨hyU, hyv⟩ ↦ ⟨⟨hyU, hyv ▸ hv.1⟩, hyv⟩⟩

/-- **Convexity charts read in a chart.** Let `e` be a partial homeomorphism from `X` to a
topological space `F`, and let `f` read in `e` as a map `g : F → E`, that is, `f = g ∘ e` on the
source of `e`. Then the preimage under `e` of a convexity chart `B ⊆ e.target` of `g` is a convexity
chart of `f`. This transports local models of `f`, such as the normal forms of the Morse–Bott lemma
or of a moment map, from coordinates to `X`. -/
theorem IsConvexChart.source_inter_preimage {F : Type*} [TopologicalSpace F]
    {e : OpenPartialHomeomorph X F} {g : F → E} {B : Set F} (hB : IsConvexChart g B)
    (hBt : B ⊆ e.target) {f : X → E} (hf : EqOn f (g ∘ e) e.source) :
    IsConvexChart f (e.source ∩ e ⁻¹' B) := by
  have himage : ∀ W ⊆ e.source ∩ e ⁻¹' B, f '' W = g '' (e '' W) := fun W hW ↦ by
    rw [(hf.mono (hW.trans inter_subset_left)).image_eq, image_comp]
  have hB' : e '' (e.source ∩ e ⁻¹' B) = B := by
    rw [← e.symm_image_eq_source_inter_preimage hBt]
    exact e.image_symm_image_of_subset_target hBt
  refine ⟨e.isOpen_inter_preimage hB.isOpen, ?_, fun W hW hWo x hx ↦ ?_, fun v ↦ ?_⟩
  · rw [himage _ subset_rfl, hB']
    exact hB.convex_image
  · rw [himage W hW, himage _ subset_rfl, hB', hf (hW hx).1, comp_apply]
    exact hB.image_mem_nhdsWithin _ (by rw [← hB']; exact image_mono hW)
      (e.isOpen_image_of_subset_source hWo (hW.trans inter_subset_left)) (e x)
      (mem_image_of_mem e hx)
  · -- The fibre is the image under `e⁻¹` of the fibre `B ∩ g⁻¹ {v}` of `g`.
    have hfib : e.source ∩ e ⁻¹' B ∩ f ⁻¹' {v} = e.symm '' (B ∩ g ⁻¹' {v}) := by
      rw [inter_right_comm, hf.inter_preimage_eq, preimage_comp, inter_assoc, ← preimage_inter,
        inter_comm (g ⁻¹' {v}), e.symm_image_eq_source_inter_preimage (inter_subset_left.trans hBt)]
    rw [hfib]
    exact (hB.isPreconnected_inter_preimage_singleton v).image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hBt))

/-- **Convexity charts of a linear map read in a chart.** Let `e` be a partial homeomorphism from
`X` to a real normed space `F`, and let `f` read in `e` as an open linear map `g : F → E`, that is,
`f = g ∘ e` on the source of `e`. Then the preimage under `e` of every open convex subset `B` of the
target of `e` is a convexity chart of `f`: its image is `g '' B`, and its fibres are the images
under `e⁻¹` of the convex slices of `B` by the fibres of `g`. Open linear maps between
finite-dimensional spaces are the surjective ones (`LinearMap.isOpenMap_of_finiteDimensional`),
and a map in submersion normal form reads in this way. -/
theorem isConvexChart_source_inter_preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph X F} {g : F →ₗ[ℝ] E} (hg : IsOpenMap g) {f : X → E}
    (hf : EqOn f (g ∘ e) e.source) {B : Set F} (hBo : IsOpen B) (hBc : Convex ℝ B)
    (hBt : B ⊆ e.target) : IsConvexChart f (e.source ∩ e ⁻¹' B) :=
  IsConvexChart.source_inter_preimage ⟨hBo, hBc.linear_image g,
    fun W _ hWo _ hx ↦ mem_nhdsWithin_of_mem_nhds ((hg W hWo).mem_nhds (mem_image_of_mem g hx)),
    fun v ↦ (hBc.inter ((convex_singleton v).linear_preimage g)).isPreconnected⟩ hBt hf

/-! ### Chains of linked points -/

section Chain

variable {f : X → E}

/-- Two points are linked when they lie in a common convexity chart. -/
private def Linked (f : X → E) (x y : X) : Prop :=
  ∃ U, IsConvexChart f U ∧ x ∈ U ∧ y ∈ U

/-- `Reach f x y ℓ`: there is a chain of linked points from `x` to `y` whose images have total
length `ℓ`. -/
private inductive Reach (f : X → E) (x : X) : X → ℝ → Prop
  | refl : Reach f x x 0
  | tail {y z : X} {ℓ : ℝ} : Reach f x y ℓ → Linked f y z → Reach f x z (ℓ + dist (f y) (f z))

/-- Any two points are joined by a chain of linked points. -/
private def ChainConnected (f : X → E) : Prop :=
  ∀ x y : X, ∃ ℓ : ℝ, Reach f x y ℓ

private theorem Reach.of_eq {x y : X} {ℓ ℓ' : ℝ} (h : Reach f x y ℓ) (e : ℓ = ℓ') :
    Reach f x y ℓ' :=
  e ▸ h

private theorem Linked.reach {x y : X} (h : Linked f x y) : Reach f x y (dist (f x) (f y)) :=
  (Reach.refl.tail h).of_eq (zero_add _)

private theorem Linked.symm {x y : X} (h : Linked f x y) : Linked f y x :=
  let ⟨U, hU, hx, hy⟩ := h
  ⟨U, hU, hy, hx⟩

private theorem Reach.dist_le {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) : dist (f x) (f y) ≤ ℓ := by
  induction h with
  | refl => simp
  | tail _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add_left ih _)

private theorem Reach.nonneg {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) : 0 ≤ ℓ :=
  dist_nonneg.trans h.dist_le

private theorem Reach.trans {x y z : X} {a b : ℝ} (h₁ : Reach f x y a) (h₂ : Reach f y z b) :
    Reach f x z (a + b) := by
  induction h₂ with
  | refl => exact h₁.of_eq (add_zero a).symm
  | tail _ hl ih => exact (ih.tail hl).of_eq (add_assoc _ _ _)

private theorem Reach.symm {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) : Reach f y x ℓ := by
  induction h with
  | refl => exact Reach.refl
  | tail _ hl ih =>
    exact (hl.symm.reach.trans ih).of_eq (by rw [dist_comm, add_comm])

/-- **Splitting a chain.** A chain from `x` to `y` of length `ℓ` passes, at each length
`t ∈ [0, ℓ]`, through a point `m` reached from `x` by a chain of length `t` and from which `y` is
reached by a chain of length `ℓ - t`. -/
private theorem Reach.exists_split {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) {t : ℝ} (ht₀ : 0 ≤ t)
    (htℓ : t ≤ ℓ) : ∃ m, Reach f x m t ∧ Reach f m y (ℓ - t) := by
  induction h generalizing t with
  | refl =>
    obtain rfl : t = 0 := le_antisymm htℓ ht₀
    exact ⟨x, Reach.refl, Reach.refl.of_eq (sub_zero 0).symm⟩
  | @tail y z ℓ h hl ih =>
    by_cases hle : t ≤ ℓ
    · obtain ⟨m, hxm, hmy⟩ := ih ht₀ hle
      exact ⟨m, hxm, (hmy.tail hl).of_eq (by ring)⟩
    · -- The point of the last link at length `t` lies in its chart, whose image is convex.
      rw [not_le] at hle
      obtain ⟨U, hU, hyU, hzU⟩ := hl
      set d := dist (f y) (f z)
      have hd : 0 < d := by linarith
      set θ := (t - ℓ) / d
      have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ₁ : θ ≤ 1 := (div_le_one hd).2 (by linarith)
      obtain ⟨m, hmU, hm⟩ : AffineMap.lineMap (f y) (f z) θ ∈ f '' U :=
        hU.convex_image.segment_subset (mem_image_of_mem f hyU) (mem_image_of_mem f hzU)
          (by rw [segment_eq_image_lineMap]; exact ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩)
      have hθd : θ * d = t - ℓ := div_mul_cancel₀ _ hd.ne'
      have hym : dist (f y) (f m) = t - ℓ := by
        rw [hm, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hθ₀, hθd]
      have hmz : dist (f m) (f z) = ℓ + d - t := by
        rw [hm, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linear_combination -hθd
      exact ⟨m, (h.tail ⟨U, hU, hyU, hmU⟩).of_eq (by rw [hym]; ring),
        (Linked.reach ⟨U, hU, hmU, hzU⟩).of_eq (by rw [hmz])⟩

/-- **Exit through a frontier.** A chain of length `ℓ` from a point of `O` to a point outside `O`
crosses the frontier of `O` at a point whose image lies within `ℓ` of the image of the start. -/
private theorem Reach.exists_mem_frontier {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) {O : Set X}
    (hx : x ∈ O) (hy : y ∉ O) : ∃ s ∈ frontier O, dist (f x) (f s) ≤ ℓ := by
  induction h with
  | refl => exact absurd hx hy
  | @tail y z ℓ h hl ih =>
    by_cases hyO : y ∈ O
    · obtain ⟨U, hU, hyU, hzU⟩ := hl
      obtain ⟨s, ⟨-, hs⟩, hsO⟩ := (hU.isPreconnected_inter_preimage_segment hyU hzU
        ).inter_frontier_nonempty ⟨y, ⟨hyU, left_mem_segment ℝ _ _⟩, hyO⟩
          ⟨z, ⟨hzU, right_mem_segment ℝ _ _⟩, hy⟩
      refine ⟨s, hsO, (dist_triangle _ (f y) _).trans (add_le_add h.dist_le ?_)⟩
      simpa [dist_comm] using segment_subset_closedBall_left (f y) (f z) hs
    · obtain ⟨s, hs, hsd⟩ := ih hyO
      exact ⟨s, hs, hsd.trans (le_add_of_nonneg_right dist_nonneg)⟩

/-- In a preconnected space covered by convexity charts, any two points are joined by a chain of
linked points. -/
private theorem exists_reach [PreconnectedSpace X] (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) :
    ChainConnected f := by
  intro x y
  have hopen : ∀ z, ∃ U, z ∈ U ∧ IsOpen U ∧ ∀ w ∈ U, Linked f z w := fun z ↦
    let ⟨U, hz, hU⟩ := hloc z
    ⟨U, hz, hU.isOpen, fun w hw ↦ ⟨U, hU, hz, hw⟩⟩
  have hS : IsClopen {y | ∃ ℓ, Reach f x y ℓ} := by
    refine ⟨isOpen_compl_iff.1 <| isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_,
      isOpen_iff_forall_mem_open.2 fun z ⟨ℓ, hℓ⟩ ↦ ?_⟩
    · obtain ⟨U, hzU, hU, hlink⟩ := hopen z
      exact ⟨U, fun w hw ⟨ℓ, hℓ⟩ ↦ hz ⟨_, hℓ.tail (hlink w hw).symm⟩, hU, hzU⟩
    · obtain ⟨U, hzU, hU, hlink⟩ := hopen z
      exact ⟨U, fun w hw ↦ ⟨_, hℓ.tail (hlink w hw)⟩, hU, hzU⟩
  exact eq_univ_iff_forall.1 (hS.eq_univ ⟨x, 0, Reach.refl⟩) y

end Chain

/-! ### The chain distance -/

section ChainDist

variable {f : X → E}

/-- The chain distance from `x` to `y`: the infimum of the lengths of chains of linked points. -/
private noncomputable def chainDist (f : X → E) (x y : X) : ℝ :=
  sInf {ℓ | Reach f x y ℓ}

private theorem chainDist_le {x y : X} {ℓ : ℝ} (h : Reach f x y ℓ) : chainDist f x y ≤ ℓ :=
  csInf_le ⟨0, fun _ h ↦ h.nonneg⟩ h

private theorem dist_le_chainDist (hR : ChainConnected f) (x y : X) :
    dist (f x) (f y) ≤ chainDist f x y :=
  le_csInf (hR x y) fun _ h ↦ h.dist_le

private theorem chainDist_nonneg (hR : ChainConnected f) (x y : X) : 0 ≤ chainDist f x y :=
  dist_nonneg.trans (dist_le_chainDist hR x y)

private theorem exists_reach_lt (hR : ChainConnected f) {x y : X} {r : ℝ}
    (h : chainDist f x y < r) :
    ∃ ℓ < r, Reach f x y ℓ := by
  obtain ⟨ℓ, hℓ, hlt⟩ := exists_lt_of_csInf_lt (s := {ℓ | Reach f x y ℓ}) (hR x y) h
  exact ⟨ℓ, hlt, hℓ⟩

private theorem chainDist_triangle (hR : ChainConnected f) (x y z : X) :
    chainDist f x z ≤ chainDist f x y + chainDist f y z := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨a, ha, hxy⟩ := exists_reach_lt hR (lt_add_of_pos_right (chainDist f x y) (half_pos hε))
  obtain ⟨b, hb, hyz⟩ := exists_reach_lt hR (lt_add_of_pos_right (chainDist f y z) (half_pos hε))
  calc chainDist f x z ≤ a + b := chainDist_le (hxy.trans hyz)
    _ < _ := by linarith

private theorem chainDist_comm (hR : ChainConnected f) (x y : X) :
    chainDist f x y = chainDist f y x := by
  have key : ∀ x y : X, chainDist f y x ≤ chainDist f x y := fun x y ↦
    le_csInf (hR x y) fun _ h ↦ chainDist_le h.symm
  exact le_antisymm (key y x) (key x y)

private theorem chainDist_self (hR : ChainConnected f) (x : X) : chainDist f x x = 0 :=
  le_antisymm (chainDist_le Reach.refl) (chainDist_nonneg hR x x)

private theorem Linked.chainDist_eq (hR : ChainConnected f) {x y : X} (h : Linked f x y) :
    chainDist f x y = dist (f x) (f y) :=
  le_antisymm (chainDist_le h.reach) (dist_le_chainDist hR x y)

/-- The chain distance from a fixed point is continuous: near `y`, inside a chart, it moves by at
most the distance of the images. -/
private theorem continuous_chainDist (hR : ChainConnected f)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (hf : Continuous f) (x : X) :
    Continuous (chainDist f x) := by
  refine continuous_iff_continuousAt.2 fun y ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨U, hyU, hU⟩ := hloc y
  filter_upwards [hU.isOpen.mem_nhds hyU,
    hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f y) hε)] with z hzU hz
  have hyz : chainDist f y z < ε :=
    (Linked.chainDist_eq hR ⟨U, hU, hyU, hzU⟩).trans_lt (by rw [dist_comm]; exact hz)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;>
    linarith [chainDist_triangle hR x y z, chainDist_triangle hR x z y, chainDist_comm hR y z]

end ChainDist

/-! ### Ellipses -/

section Ellipse

/-- The closed ellipse `{v | ‖a - v‖ + ‖v - b‖ ≤ r}` with foci `a` and `b`. The images of the points
of almost minimal chains from `x` to `y` lie in a slightly larger ellipse than the one with foci
`f x`, `f y` and parameter `ρ x y`. -/
private def ellipse (a b : E) (r : ℝ) : Set E :=
  {v | dist a v + dist v b ≤ r}

omit [NormedSpace ℝ E] in
@[simp]
private theorem mem_ellipse {a b v : E} {r : ℝ} : v ∈ ellipse a b r ↔ dist a v + dist v b ≤ r :=
  Iff.rfl

omit [NormedSpace ℝ E] in
private theorem ellipse_mono {a b : E} {r r' : ℝ} (h : r ≤ r') : ellipse a b r ⊆ ellipse a b r' :=
  fun _ hv ↦ (mem_ellipse.1 hv).trans h

omit [NormedSpace ℝ E] in
private theorem isClosed_ellipse (a b : E) (r : ℝ) : IsClosed (ellipse a b r) :=
  isClosed_le (by fun_prop) continuous_const

omit [NormedSpace ℝ E] in
private theorem isCompact_ellipse [ProperSpace E] (a b : E) (r : ℝ) : IsCompact (ellipse a b r) :=
  isCompact_of_isClosed_isBounded (isClosed_ellipse a b r) <| isBounded_closedBall.subset
    fun _ hv ↦ mem_closedBall'.2 ((le_add_of_nonneg_right dist_nonneg).trans (mem_ellipse.1 hv))

omit [NormedSpace ℝ E] in
/-- An ellipse inside an open set stays inside it when its parameter grows a little. -/
private theorem exists_pos_ellipse_add_subset [ProperSpace E] {W : Set E} (hW : IsOpen W)
    {a b : E} {r : ℝ} (h : ellipse a b r ⊆ W) : ∃ δ > 0, ellipse a b (r + δ) ⊆ W := by
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact'
    (V := fun n : ℕ ↦ ellipse a b (r + 1 / (n + 1)))
    (Antitone.directed_ge fun m n hmn ↦ ellipse_mono (by gcongr))
    (fun _ ↦ isCompact_ellipse a b _) (fun _ ↦ isClosed_ellipse a b _) <|
    hW.mem_nhdsSet.2 fun v hv ↦ h <| ge_of_tendsto'
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (mem_iInter.1 hv)
  exact ⟨1 / (n + 1), by positivity, hn⟩

/-- In a strictly convex space, the degenerate ellipse with parameter the distance of its foci is
the segment joining them. -/
private theorem ellipse_dist_subset_segment [StrictConvexSpace ℝ E] (a b : E) :
    ellipse a b (dist a b) ⊆ segment ℝ a b := fun _ hv ↦
  (dist_add_dist_eq_iff.1 (le_antisymm (mem_ellipse.1 hv) (dist_triangle _ _ _))).mem_segment

end Ellipse

/-! ### Midpoints -/

section Proper

variable [ProperSpace E] {f : X → E} {W : Set E} {hfW : ∀ x, f x ∈ W}

/-- **Midpoints.** Let `w` lie on a minimal chain from `x` to `y`, in the sense that
`ρ x w + ρ w y ≤ ρ x y`, and let the images of the points of almost minimal chains from `x` to `y`
stay in a compact part of `W`: some ellipse around `f x`, `f y` with parameter larger than `ρ x y`
lies in `W`. Then for every `t ∈ [0, 1]` there is a point at chain distance `t ρ w y` from `w` and
`(1 - t) ρ w y` from `y`. -/
private theorem exists_chainDist_eq_mul (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (hR : ChainConnected f) {x w y : X}
    (hw : chainDist f x w + chainDist f w y ≤ chainDist f x y) {δ : ℝ} (hδ : 0 < δ)
    (hW : ellipse (f x) (f y) (chainDist f x y + δ) ⊆ W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ m, chainDist f w m = t * chainDist f w y ∧
      chainDist f m y = (1 - t) * chainDist f w y := by
  have hfc : Continuous f := hf.continuous_of_codRestrict
  set L := chainDist f w y
  -- Split almost minimal chains at the fraction `t` of their length.
  have hseq : ∀ n : ℕ, ∃ m, chainDist f w m ≤ t * (L + 1 / (n + 1)) ∧
      chainDist f m y ≤ (1 - t) * (L + 1 / (n + 1)) := by
    intro n
    obtain ⟨ℓ, hℓ, h⟩ :=
      exists_reach_lt hR (lt_add_of_pos_right L (Nat.one_div_pos_of_nat (n := n)))
    obtain ⟨m, hxm, hmy⟩ :=
      h.exists_split (mul_nonneg ht.1 h.nonneg) (mul_le_of_le_one_left h.nonneg ht.2)
    refine ⟨m, (chainDist_le hxm).trans (mul_le_mul_of_nonneg_left hℓ.le ht.1),
      (chainDist_le hmy).trans ?_⟩
    rw [show ℓ - t * ℓ = (1 - t) * ℓ by ring]
    exact mul_le_mul_of_nonneg_left hℓ.le (sub_nonneg.2 ht.2)
  choose m hxm hmy using hseq
  -- The splitting points eventually lie over the compact ellipse inside `W`, so they have a cluster
  -- point.
  have hmem : ∀ᶠ n in atTop, m n ∈ f ⁻¹' ellipse (f x) (f y) (chainDist f x y + δ) := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hδ)]
      with n hn
    have hsum := add_le_add (hxm n) (hmy n)
    rw [← add_mul, add_sub_cancel, one_mul] at hsum
    rw [mem_preimage, mem_ellipse]
    calc dist (f x) (f (m n)) + dist (f (m n)) (f y)
        ≤ chainDist f x (m n) + chainDist f (m n) y :=
          add_le_add (dist_le_chainDist hR _ _) (dist_le_chainDist hR _ _)
      _ ≤ chainDist f x y + δ := by linarith [chainDist_triangle hR x w (m n)]
  obtain ⟨m₀, -, hm₀⟩ := (hf.isCompact_preimage_of_codRestrict (isCompact_ellipse _ _ _)
    hW).exists_mapClusterPt_of_frequently hmem.frequently
  -- Bounds holding along the sequence up to errors tending to zero pass to the cluster point.
  have hbound : ∀ g : X → ℝ, Continuous g → ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ n : ℕ, g (m n) ≤ s * (L + 1 / (n + 1))) → g m₀ ≤ s * L := fun g hg s hs hgm ↦
    hm₀.le_of_eventually_le_add hg.lowerSemicontinuous tendsto_one_div_add_atTop_nhds_zero_nat <|
      .of_forall fun n ↦ (hgm n).trans <| by
        rw [mul_add]
        exact add_le_add_right (mul_le_of_le_one_left (by positivity) hs.2) _
  have h₁ := hbound _ (continuous_chainDist hR hloc hfc w) t ht hxm
  have h₂ := hbound _ ((continuous_chainDist hR hloc hfc y).congr
    fun v ↦ chainDist_comm hR y v) (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩ hmy
  have h₃ : L ≤ chainDist f w m₀ + chainDist f m₀ y := chainDist_triangle hR w m₀ y
  have h₄ : (1 - t) * L = L - t * L := by ring
  exact ⟨m₀, by linarith [h₄], by linarith [h₄]⟩

end Proper

/-! ### Gluing charts along a fibre component -/

/-- Convexity charts `U i`, `i ∈ T`, cut down to the preimage of an open convex set `B`, glue to a
convexity chart, provided that any two of them are joined by a chain of charts each of which,
over `B`, maps onto its part of the image of its overlap with the next one. -/
private theorem isConvexChart_biUnion {f : X → E} (hf : Continuous f) {T : Set X} {U : X → Set X}
    (hU : ∀ i ∈ T, IsConvexChart f (U i)) {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B)
    {i₀ : X} (hi₀ : i₀ ∈ T)
    (hchain : ∀ i ∈ T, ∀ j ∈ T, Relation.ReflTransGen
      (fun i j ↦ i ∈ T ∧ j ∈ T ∧ B ∩ f '' U i ⊆ f '' (U i ∩ U j)) i j) :
    IsConvexChart f (⋃ i ∈ T, U i ∩ f ⁻¹' B) := by
  -- Over `B`, all the charts have the same image.
  have hgerm : ∀ i ∈ T, ∀ j ∈ T, B ∩ f '' U i ⊆ f '' U j := by
    intro i hi j hj
    have h := hchain i hi j hj
    clear hj
    induction h with
    | refl => exact inter_subset_right
    | tail _ hkl ih =>
      exact fun v hv ↦ image_mono inter_subset_right (hkl.2.2 ⟨hv.1, ih hv⟩)
  have himage : f '' ⋃ i ∈ T, U i ∩ f ⁻¹' B = B ∩ f '' U i₀ := by
    refine Subset.antisymm ?_ fun v ⟨hvB, x, hx, hxv⟩ ↦
      ⟨x, mem_biUnion hi₀ ⟨hx, by rw [mem_preimage, hxv]; exact hvB⟩, hxv⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxU, hxB⟩ := mem_iUnion₂.1 hx
    exact ⟨hxB, hgerm i hi i₀ hi₀ ⟨hxB, mem_image_of_mem f hxU⟩⟩
  refine ⟨isOpen_biUnion fun i hi ↦ (hU i hi).isOpen.inter (hBo.preimage hf), ?_, ?_,
    isPreconnected_inter_preimage_singleton_of_forall_mem_image fun v hv ↦ ?_⟩
  · rw [himage]
    exact hBc.inter (hU i₀ hi₀).convex_image
  · intro W hW hWo x hx
    obtain ⟨i, hi, hxU, -⟩ := mem_iUnion₂.1 (hW hx)
    have h := (hU i hi).image_mem_nhdsWithin (W ∩ U i) inter_subset_right
      (hWo.inter (hU i hi).isOpen) x ⟨hx, hxU⟩
    rw [himage]
    refine mem_of_superset (nhdsWithin_mono _ (fun v hv ↦ ?_) h) (image_mono inter_subset_left)
    exact hgerm i₀ hi₀ i hi hv
  · rw [himage] at hv
    have hfib : (⋃ i ∈ T, U i ∩ f ⁻¹' B) ∩ f ⁻¹' {v} = ⋃ i ∈ T, U i ∩ f ⁻¹' {v} := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨⟨i, hi, hxU, -⟩, hxv⟩
        exact ⟨i, hi, hxU, hxv⟩
      · rintro ⟨i, hi, hxU, hxv⟩
        exact ⟨⟨i, hi, hxU, hxv ▸ hv.1⟩, hxv⟩
    rw [hfib]
    refine IsPreconnected.biUnion_of_reflTransGen
      (fun i hi ↦ (hU i hi).isPreconnected_inter_preimage_singleton v) fun i hi j hj ↦ ?_
    refine Relation.ReflTransGen.mono (fun k l ⟨hk, _, hkl⟩ ↦ ⟨?_, hk⟩) _ _ (hchain i hi j hj)
    obtain ⟨x, ⟨hxk, hxl⟩, hxv⟩ := hkl ⟨hv.1, hgerm i₀ hi₀ k hk hv⟩
    exact ⟨x, ⟨hxk, hxv⟩, hxl, hxv⟩


section Rigidity

variable [ProperSpace E] {f : X → E} {W : Set E} {hfW : ∀ x, f x ∈ W}

omit [ProperSpace E] in
/-- **The chart of a fibre component.** The convexity charts meeting the connected component `C` of
`p` in its fibre glue, over a small ball around `f p`, to a single convexity chart containing `C`,
whose fibre through `p` is exactly `C`. -/
private theorem exists_isConvexChart_connectedComponentIn (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (p : X) :
    ∃ N, IsConvexChart f N ∧ connectedComponentIn (f ⁻¹' {f p}) p ⊆ N ∧
      N ∩ f ⁻¹' {f p} ⊆ connectedComponentIn (f ⁻¹' {f p}) p := by
  set C := connectedComponentIn (f ⁻¹' {f p}) p
  choose U hxU hU using hloc
  have hCf : ∀ c ∈ C, f c = f p := fun c hc ↦ connectedComponentIn_subset _ _ hc
  -- Finitely many charts, centred at points of `C`, cover `C`.
  obtain ⟨T, hTC, hTfin, hcover⟩ :=
    ((hf.isCompact_preimage_of_codRestrict isCompact_singleton
      (singleton_subset_iff.2 (hfW p))).connectedComponentIn p).elim_finite_subcover_image
      (b := C) (c := U) (fun i _ ↦ (hU i).isOpen) fun c hc ↦ mem_biUnion hc (hxU c)
  have hpC : p ∈ C := mem_connectedComponentIn (mem_singleton (f p))
  obtain ⟨i₀, hi₀, -⟩ := mem_iUnion₂.1 (hcover hpC)
  -- Over a small ball `B` around `f p`, each chart maps onto its overlap with any chart that it
  -- meets in `C`.
  have hevent : ∀ ij ∈ T ×ˢ T, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (U ij.1 ∩ U ij.2 ∩ C).Nonempty →
      ball (f p) ε ∩ f '' U ij.1 ⊆ f '' (U ij.1 ∩ U ij.2) := by
    rintro ⟨i, j⟩ -
    by_cases hij : (U i ∩ U j ∩ C).Nonempty
    · obtain ⟨c, ⟨hci, hcj⟩, hcC⟩ := hij
      have h := (hU i).image_mem_nhdsWithin (U i ∩ U j) inter_subset_left
        ((hU i).isOpen.inter (hU j).isOpen) c ⟨hci, hcj⟩
      rw [hCf c hcC, Metric.mem_nhdsWithin_iff] at h
      obtain ⟨δ, hδ, hδU⟩ := h
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _
      exact (inter_subset_inter_left _ (ball_subset_ball hε.2.le)).trans hδU
    · exact Eventually.of_forall fun _ h ↦ absurd h hij
  obtain ⟨ε, hε, hε0⟩ := (((hTfin.prod hTfin).eventually_all).2 hevent).and
    self_mem_nhdsWithin |>.exists
  have hchain : ∀ i ∈ T, ∀ j ∈ T, Relation.ReflTransGen
      (fun i j ↦ i ∈ T ∧ j ∈ T ∧ ball (f p) ε ∩ f '' U i ⊆ f '' (U i ∩ U j)) i j :=
    fun i hi j hj ↦ Relation.ReflTransGen.mono (fun k l ⟨hk, hl, hkl⟩ ↦
      ⟨hk, hl, hε (k, l) ⟨hk, hl⟩ hkl⟩) _ _
      (isPreconnected_connectedComponentIn.reflTransGen_of_subset_biUnion
        (fun i _ ↦ (hU i).isOpen) hcover hi ⟨i, hxU i, hTC hi⟩ hj ⟨j, hxU j, hTC hj⟩)
  have hN := isConvexChart_biUnion hf.continuous_of_codRestrict
    (fun i _ ↦ hU i) isOpen_ball (convex_ball _ _) hi₀ hchain
  have hCN : C ⊆ ⋃ i ∈ T, U i ∩ f ⁻¹' ball (f p) ε := fun c hc ↦ by
    obtain ⟨i, hi, hcU⟩ := mem_iUnion₂.1 (hcover hc)
    exact mem_biUnion hi ⟨hcU, by simp [hCf c hc, hε0]⟩
  refine ⟨_, hN, hCN, ?_⟩
  exact (hN.isPreconnected_inter_preimage_singleton (f p)).subset_connectedComponentIn
    ⟨hCN hpC, rfl⟩ inter_subset_right

variable [T2Space X]

/-- **Leaving a neighbourhood of a fibre component costs chain length.** If an open set `N`
contains the component `C` of `p` in its fibre, and meets that fibre only in `C`, then points at
small chain distance from `p` lie in `N`. -/
private theorem exists_pos_forall_chainDist_lt_mem (hW : IsOpen W)
    (hf : IsProperMap (W.codRestrict f hfW)) (hR : ChainConnected f) {N : Set X} (hN : IsOpen N)
    (p : X) (hCN : connectedComponentIn (f ⁻¹' {f p}) p ⊆ N)
    (hNC : N ∩ f ⁻¹' {f p} ⊆ connectedComponentIn (f ⁻¹' {f p}) p) :
    ∃ r > 0, ∀ a, chainDist f p a < r → a ∈ N := by
  set C := connectedComponentIn (f ⁻¹' {f p}) p
  have hfc : Continuous f := hf.continuous_of_codRestrict
  have hfib : IsCompact (f ⁻¹' {f p}) :=
    hf.isCompact_preimage_of_codRestrict isCompact_singleton (singleton_subset_iff.2 (hfW p))
  -- A closed ball around `f p` lies in `W`, so its preimage is compact.
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW (f p) (hfW p)
  have hK : IsCompact (f ⁻¹' closedBall (f p) (ε / 2)) :=
    hf.isCompact_preimage_of_codRestrict (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hε)).trans hεW)
  -- Separate `C` from the rest of its fibre.
  obtain ⟨O₁, O₂, hO₁, hO₂, hCO₁, hEO₂, hO₁₂⟩ := SeparatedNhds.of_isCompact_isCompact
    (hfib.connectedComponentIn p) (hfib.diff hN)
    (disjoint_left.2 fun c hc hc' ↦ hc'.2 (hCN hc))
  set O := O₁ ∩ N
  have hpO : p ∈ O := ⟨hCO₁ (mem_connectedComponentIn (mem_singleton (f p))),
    hCN (mem_connectedComponentIn (mem_singleton (f p)))⟩
  suffices ∃ r > 0, ∀ a, chainDist f p a < r → a ∈ O from
    let ⟨r, hr, h⟩ := this
    ⟨r, hr, fun a ha ↦ (h a ha).2⟩
  by_contra! hcon
  -- Otherwise chains from `p` of length tending to zero leave `O`, crossing its frontier at points
  -- whose images converge to `f p`.
  have hseq : ∀ n : ℕ, ∃ s ∈ frontier O, dist (f p) (f s) ≤ 1 / (n + 1) := fun n ↦ by
    obtain ⟨a, ha, haO⟩ := hcon _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨ℓ, hℓ, h⟩ := exists_reach_lt hR ha
    obtain ⟨s, hs, hsd⟩ := h.exists_mem_frontier hpO haO
    exact ⟨s, hs, hsd.trans hℓ.le⟩
  choose s hsO hsd using hseq
  obtain ⟨s₀, -, hs₀⟩ := hK.exists_mapClusterPt_of_frequently <| Eventually.frequently <|
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds (half_pos hε))).mono
      fun n hn ↦ mem_closedBall'.2 ((hsd n).trans hn)
  have hs₀O : s₀ ∈ frontier O := isClosed_frontier.mem_of_mapClusterPt hs₀ (.of_forall hsO)
  have hfs₀ : f s₀ = f p := dist_le_zero.1 <|
    hs₀.le_of_eventually_le_add (g := fun w ↦ dist (f w) (f p))
      (hfc.dist continuous_const).lowerSemicontinuous
      tendsto_one_div_add_atTop_nhds_zero_nat <| .of_forall fun n ↦ by
        rw [dist_comm, zero_add]
        exact hsd n
  by_cases hs₀N : s₀ ∈ N
  · -- The limit lies in `C ⊆ O`, which is open and so misses its frontier.
    have : s₀ ∈ O := ⟨hCO₁ (hNC ⟨hs₀N, hfs₀⟩), hs₀N⟩
    exact (hO₁.inter hN).inter_frontier_eq.subset ⟨this, hs₀O⟩
  · -- The limit lies in the rest of the fibre, inside `O₂`, which misses the closure of `O₁`.
    exact disjoint_left.1 (hO₁₂.closure_left hO₂)
      (closure_mono inter_subset_left (frontier_subset_closure hs₀O)) (hEO₂ ⟨hfs₀, hs₀N⟩)

/-- **Local rigidity.** Near each point `p`, for the chain distance: any two points at small chain
distance from `p` have chain distance equal to the distance of their images. -/
private theorem exists_pos_chainDist_eq_dist (hW : IsOpen W)
    (hf : IsProperMap (W.codRestrict f hfW)) (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U)
    (hR : ChainConnected f) (p : X) : ∃ r > 0, ∀ a b, chainDist f p a < r →
      chainDist f p b < r → chainDist f a b = dist (f a) (f b) := by
  obtain ⟨N, hN, hCN, hNC⟩ := exists_isConvexChart_connectedComponentIn hf hloc p
  obtain ⟨r, hr, hrN⟩ := exists_pos_forall_chainDist_lt_mem hW hf hR hN.isOpen p hCN hNC
  exact ⟨r, hr, fun a b ha hb ↦ Linked.chainDist_eq hR ⟨N, hN, hrN a ha, hrN b hb⟩⟩

/-- **Uniform local rigidity** on a compact set. -/
private theorem exists_pos_chainDist_eq_dist_of_isCompact (hW : IsOpen W)
    (hf : IsProperMap (W.codRestrict f hfW)) (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U)
    (hR : ChainConnected f) {K : Set X} (hK : IsCompact K) : ∃ r > 0, ∀ w ∈ K, ∀ a b,
      chainDist f w a < r → chainDist f w b < r → chainDist f a b = dist (f a) (f b) := by
  choose r hr hrig using exists_pos_chainDist_eq_dist hW hf hloc hR
  obtain ⟨T, -, hTfin, hcover⟩ := hK.elim_finite_subcover_image (b := K)
    (c := fun p ↦ {w | chainDist f p w < r p / 2})
    (fun p _ ↦ isOpen_lt (continuous_chainDist hR hloc
      hf.continuous_of_codRestrict p) continuous_const)
    fun w _ ↦ mem_biUnion (x := w) ‹_› (by simp [chainDist_self hR, hr w])
  obtain ⟨ρ, hρ, hρ0⟩ := ((hTfin.eventually_all (l := 𝓝[>] (0 : ℝ))
    (p := fun p ρ ↦ ρ ≤ r p / 2)).2 fun p _ ↦
      mem_of_superset (Ioo_mem_nhdsGT (half_pos (hr p))) fun _ h ↦ h.2.le).and
    self_mem_nhdsWithin |>.exists
  refine ⟨ρ, hρ0, fun w hw a b ha hb ↦ ?_⟩
  obtain ⟨p, hp, hpw⟩ := mem_iUnion₂.1 (hcover hw)
  have hρp := hρ p hp
  exact hrig p a b (by linarith [chainDist_triangle hR p w a, hpw.out])
    (by linarith [chainDist_triangle hR p w b, hpw.out])

omit [T2Space X] in
/-- **Subdivision.** If some ellipse around `f x`, `f y` with parameter larger than `ρ x y` lies in
`W`, repeated midpoints cut `x, y` into `n` steps `zᵢ` of chain length `ρ x y / n`, with
`ρ x zᵢ = i ρ x y / n` and `ρ zᵢ y = ρ x y - i ρ x y / n`. -/
private theorem exists_subdivision (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (hR : ChainConnected f) {x y : X} {δ : ℝ}
    (hδ : 0 < δ) (hW : ellipse (f x) (f y) (chainDist f x y + δ) ⊆ W) {n : ℕ} (hn : 0 < n) :
    ∃ z : ℕ → X, z 0 = x ∧
      (∀ i ≤ n, chainDist f x (z i) = i * (chainDist f x y / n) ∧
        chainDist f (z i) y = chainDist f x y - i * (chainDist f x y / n)) ∧
      ∀ i < n, chainDist f (z i) (z (i + 1)) = chainDist f x y / n := by
  choose! g hg₁ hg₂ using fun w (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : chainDist f x w + chainDist f w y ≤ chainDist f x y) ↦
      exists_chainDist_eq_mul hf hloc hR hw hδ hW hs
  set L := chainDist f x y with hxy
  set q := L / n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hLq : L = n * q := (mul_div_cancel₀ L hn'.ne').symm
  clear_value q L
  let z : ℕ → X := fun i ↦ Nat.rec x (fun k w ↦ g w (1 / ((n : ℝ) - k))) i
  have hzs : ∀ k, z (k + 1) = g (z k) (1 / ((n : ℝ) - k)) := fun _ ↦ rfl
  have hpos : ∀ k < n, (0 : ℝ) < n - k := fun k hk ↦ sub_pos.2 (by exact_mod_cast hk)
  have hs : ∀ k < n, 1 / ((n : ℝ) - k) ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by have := hpos k hk; positivity, by
      rw [div_le_one (hpos k hk)]
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith⟩
  -- A step from `w` towards `y`, with `ρ w y = L - k q`, has chain length `q`.
  have hq : ∀ k < n, 1 / ((n : ℝ) - k) * (L - k * q) = q := fun k hk ↦ by
    have := (hpos k hk).ne'
    field_simp
    linear_combination hLq
  -- Along the subdivision, `ρ zₖ y = L - k q` and `ρ x zₖ ≤ k q`, so each `zₖ` lies on a minimal
  -- chain from `x` to `y` and the next midpoint can be taken.
  have hind : ∀ k ≤ n, chainDist f (z k) y = L - k * q ∧ chainDist f x (z k) ≤ k * q := by
    intro k hk
    induction k with
    | zero => simp [z, ← hxy, chainDist_self hR]
    | succ k ih =>
      have hk' : k < n := hk
      obtain ⟨ih₁, ih₂⟩ := ih hk'.le
      have hw : chainDist f x (z k) + chainDist f (z k) y ≤ L := by linarith
      have h₁ := hg₁ _ _ (hs k hk') hw
      rw [ih₁, hq k hk'] at h₁
      refine ⟨?_, ?_⟩
      · rw [hzs, hg₂ _ _ (hs k hk') hw, ih₁, sub_mul, one_mul, hq k hk']
        push_cast
        ring
      · rw [hzs]
        push_cast
        linarith [chainDist_triangle hR x (z k) (g (z k) (1 / ((n : ℝ) - k)))]
  have hstep : ∀ k < n, chainDist f (z k) (z (k + 1)) = q := fun k hk ↦ by
    obtain ⟨ih₁, ih₂⟩ := hind k hk.le
    have hw : chainDist f x (z k) + chainDist f (z k) y ≤ L := by linarith
    rw [hzs, hg₁ _ _ (hs k hk) hw, ih₁, hq k hk]
  refine ⟨z, rfl, fun i hi ↦ ⟨le_antisymm (hind i hi).2 ?_, (hind i hi).1⟩, hstep⟩
  linarith [chainDist_triangle hR x (z i) y, (hind i hi).1]

/-- **Rigid subdivision.** If some ellipse around `f x`, `f y` with parameter larger than `ρ x y`
lies in `W`, the points `x, y` are cut into `n` steps `zᵢ` of chain length `q = ρ x y / n`, short
enough for local rigidity: consecutive images are `q` apart and images two steps apart are `2 q`
apart. -/
private theorem exists_rigid_subdivision (hW : IsOpen W) (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (hR : ChainConnected f) {x y : X} {δ : ℝ}
    (hδ : 0 < δ) (hWE : ellipse (f x) (f y) (chainDist f x y + δ) ⊆ W) :
    ∃ (n : ℕ) (q : ℝ) (z : ℕ → X), 0 < n ∧ chainDist f x y = n * q ∧ z 0 = x ∧
      f (z n) = f y ∧ (∀ i < n, dist (f (z i)) (f (z (i + 1))) = q) ∧
      ∀ i, i + 2 ≤ n → dist (f (z i)) (f (z (i + 2))) = 2 * q := by
  set L := chainDist f x y with hL'
  have hL : 0 ≤ L := chainDist_nonneg hR x y
  -- The points of the subdivision lie over the ellipse with parameter `L`, a compact part of `W`.
  obtain ⟨r, hr, hrig⟩ := exists_pos_chainDist_eq_dist_of_isCompact hW hf hloc hR
    (hf.isCompact_preimage_of_codRestrict (isCompact_ellipse (f x) (f y) L)
      ((ellipse_mono (le_add_of_nonneg_right hδ.le)).trans hWE))
  obtain ⟨n, hn⟩ := exists_nat_gt (L / r)
  have hn0 : 0 < n := by exact_mod_cast (div_nonneg hL hr.le).trans_lt hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hq : L / n < r := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hr] at hn
    linarith
  obtain ⟨z, hz0, hzi, hstep⟩ := exists_subdivision hf hloc hR hδ hWE hn0
  rw [← hL'] at hzi hstep
  set q := L / n
  have hLq : L = n * q := (mul_div_cancel₀ L hn'.ne').symm
  clear_value q
  have hzK : ∀ i ≤ n, z i ∈ f ⁻¹' ellipse (f x) (f y) L := fun i hi ↦ by
    rw [mem_preimage, mem_ellipse]
    calc dist (f x) (f (z i)) + dist (f (z i)) (f y)
        ≤ chainDist f x (z i) + chainDist f (z i) y :=
          add_le_add (dist_le_chainDist hR _ _) (dist_le_chainDist hR _ _)
      _ = L := by rw [(hzi i hi).1, (hzi i hi).2]; ring
  -- Consecutive images are `q` apart, and images two steps apart are `2 q` apart.
  have hd : ∀ i < n, dist (f (z i)) (f (z (i + 1))) = q := fun i hi ↦ by
    rw [← hrig (z i) (hzK i hi.le) _ _ (by rw [chainDist_self hR]; exact hr)
      (by rw [hstep i hi]; exact hq), hstep i hi]
  have hd₂ : ∀ i, i + 2 ≤ n → dist (f (z i)) (f (z (i + 2))) = 2 * q := fun i hi ↦ by
    rw [← hrig (z (i + 1)) (hzK _ (by omega)) _ _
      (by rw [chainDist_comm hR, hstep i (by omega)]; exact hq)
      (by rw [hstep (i + 1) (by omega)]; exact hq)]
    have h₁ := chainDist_triangle hR x (z i) (z (i + 2))
    have h₂ := chainDist_triangle hR (z i) (z (i + 1)) (z (i + 2))
    rw [(hzi i (by omega)).1, (hzi (i + 2) hi).1] at h₁
    rw [hstep i (by omega), hstep (i + 1) (by omega)] at h₂
    push_cast at h₁
    linarith
  have hzn : chainDist f (z n) y = 0 := by rw [(hzi n le_rfl).2, hLq]; ring
  exact ⟨n, q, z, hn0, hLq, hz0, dist_le_zero.1 ((dist_le_chainDist hR _ _).trans hzn.le), hd,
    hd₂⟩

/-- **The chain distance is the distance of the images**, for a pair of points `x, y` such that
some ellipse around `f x`, `f y` with parameter larger than `ρ x y` lies in `W`, in a strictly
convex space. -/
private theorem chainDist_eq_dist_of_ellipse_subset [StrictConvexSpace ℝ E] (hW : IsOpen W)
    (hf : IsProperMap (W.codRestrict f hfW)) (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U)
    (hR : ChainConnected f) {x y : X} {δ : ℝ} (hδ : 0 < δ)
    (hWE : ellipse (f x) (f y) (chainDist f x y + δ) ⊆ W) :
    chainDist f x y = dist (f x) (f y) := by
  obtain ⟨n, q, z, hn0, hLq, hz0, hfzn, hd, hd₂⟩ := exists_rigid_subdivision hW hf hloc hR hδ hWE
  -- In a strictly convex space the steps `f zᵢ₊₁ - f zᵢ` are all equal.
  set v : ℕ → E := fun i ↦ f (z (i + 1)) - f (z i)
  have hv : ∀ i, i + 1 < n → v (i + 1) = v i := fun i hi ↦ by
    have h₁ : ‖v i‖ = q := by rw [← dist_eq_norm', hd i (by omega)]
    have h₂ : ‖v (i + 1)‖ = q := by rw [← dist_eq_norm', hd (i + 1) hi]
    have h₃ : ‖v i + v (i + 1)‖ = ‖v i‖ + ‖v (i + 1)‖ := by
      rw [show v i + v (i + 1) = f (z (i + 2)) - f (z i) by simp only [v]; abel,
        ← dist_eq_norm', hd₂ i (by omega), h₁, h₂, two_mul]
    exact (eq_of_norm_eq_of_norm_add_eq (h₁.trans h₂.symm) h₃).symm
  have hv₀ : ∀ i < n, v i = v 0 := fun i hi ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [hv i hi, ih (by omega)]
  have htel : f y - f x = n • v 0 := by
    rw [← hfzn, ← hz0, ← Finset.sum_range_sub (fun i ↦ f (z i)),
      Finset.sum_congr rfl fun i hi ↦ hv₀ i (Finset.mem_range.1 hi), Finset.sum_const,
      Finset.card_range]
  rw [dist_eq_norm', htel, hLq, ← hd 0 hn0, dist_eq_norm']
  simp [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, v]

omit [T2Space X] in
/-- When the chain distance of `x, y` is the distance of their images, the ellipses around
`f x`, `f y` with parameter slightly larger than it lie in the convex open set `W`: the degenerate
ellipse is the segment `[f x, f y] ⊆ W`. -/
private theorem exists_pos_ellipse_add_subset_of_chainDist_eq [StrictConvexSpace ℝ E]
    (hW : IsOpen W) (hWc : Convex ℝ W) {x y : X} (hxW : f x ∈ W) (hyW : f y ∈ W)
    (h : chainDist f x y = dist (f x) (f y)) :
    ∃ δ > 0, ellipse (f x) (f y) (chainDist f x y + δ) ⊆ W :=
  exists_pos_ellipse_add_subset hW <| by
    rw [h]
    exact (ellipse_dist_subset_segment _ _).trans (hWc.segment_subset hxW hyW)

/-- **The chain distance is the distance of the images**, for a map proper into a convex open set
of a strictly convex space. The pairs `x, y` for which this holds form a clopen set: it is closed by
continuity, and open because the segment `[f x, f y]` has a compact neighbourhood in `W`, so the
ellipses of nearby pairs lie in `W`. -/
private theorem chainDist_eq_dist [StrictConvexSpace ℝ E] [PreconnectedSpace X] (hW : IsOpen W)
    (hWc : Convex ℝ W) (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (x y : X) :
    chainDist f x y = dist (f x) (f y) := by
  have hR := exists_reach hloc
  have hfc : Continuous f := hf.continuous_of_codRestrict
  have hc := continuous_chainDist hR hloc hfc x
  set A := {y | chainDist f x y = dist (f x) (f y)}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun y hy ↦ by
    obtain ⟨δ, hδ, hδW⟩ := exists_pos_ellipse_add_subset_of_chainDist_eq hW hWc (hfW x) (hfW y) hy
    have hδ₃ : 0 < δ / 3 := by positivity
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ₃),
      hfc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ₃)] with y' h₁ h₂
    refine chainDist_eq_dist_of_ellipse_subset hW hf hloc hR hδ₃ fun v hv ↦ hδW ?_
    rw [mem_ellipse] at hv ⊢
    rw [mem_preimage, mem_ball, Real.dist_eq, abs_sub_lt_iff] at h₁
    rw [mem_preimage, mem_ball] at h₂
    linarith [dist_triangle v (f y') (f y)]
  have hAc : IsClopen A := ⟨isClosed_eq hc (continuous_const.dist hfc), hA⟩
  exact eq_univ_iff_forall.1 (hAc.eq_univ ⟨x, by simp [A, chainDist_self hR]⟩) y

end Rigidity

/-! ### The local-to-global principle -/

section Main

variable [T2Space X] [PreconnectedSpace X] [ProperSpace E] [StrictConvexSpace ℝ E] {f : X → E}
  {W : Set E} {hfW : ∀ x, f x ∈ W}

/-- The local-to-global principle in a strictly convex proper space, for a map proper into a convex
open set: the image is convex. -/
private theorem convex_range_of_strictConvexSpace (hW : IsOpen W) (hWc : Convex ℝ W)
    (hf : IsProperMap (W.codRestrict f hfW)) (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) :
    Convex ℝ (range f) := by
  have hR := exists_reach hloc
  rw [convex_iff_segment_subset]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  have hxy := chainDist_eq_dist hW hWc hf hloc x y
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_ellipse_add_subset_of_chainDist_eq hW hWc (hfW x) (hfW y) hxy
  obtain ⟨m, hxm, hmy⟩ := exists_chainDist_eq_mul hf hloc hR
    (by rw [chainDist_self hR, zero_add]) hδ hδW ht
  rw [chainDist_eq_dist hW hWc hf hloc, chainDist_eq_dist hW hWc hf hloc] at hxm hmy
  exact ⟨m, eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hxm hmy⟩

/-- The local-to-global principle in a strictly convex proper space, for a map proper into a convex
open set: the fibres are preconnected, so connected over points of the image. -/
private theorem isPreconnected_preimage_singleton_of_strictConvexSpace (hW : IsOpen W)
    (hWc : Convex ℝ W) (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (v : E) : IsPreconnected (f ⁻¹' {v}) := by
  have hR := exists_reach hloc
  rcases eq_empty_or_nonempty (f ⁻¹' {v}) with h | ⟨p, rfl⟩
  · rw [h]
    exact isPreconnected_empty
  -- Every point of the fibre is at chain distance `0` from `p`, hence in the component of `p`.
  obtain ⟨N, hN, hCN, hNC⟩ := exists_isConvexChart_connectedComponentIn hf hloc p
  obtain ⟨r, hr, hrN⟩ := exists_pos_forall_chainDist_lt_mem hW hf hR hN.isOpen p hCN hNC
  convert (isPreconnected_connectedComponentIn (F := f ⁻¹' {f p}) (x := p)) using 1
  refine Subset.antisymm (fun y hy ↦ hNC ⟨hrN y ?_, hy⟩) (connectedComponentIn_subset _ _)
  rw [chainDist_eq_dist hW hWc hf hloc, mem_singleton_iff.1 hy, dist_self]
  exact hr

end Main

end TauCeti

namespace IsProperMap

open TauCeti

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : X → E}

/-- **The local-to-global principle for convexity, for a map proper into a convex open set**
(Condevaux–Dazord–Molino, Hilgert–Neeb–Plank). Let `W` be a convex open subset of a
finite-dimensional real normed space and let `f` be a map from a connected Hausdorff space into
`W` that is proper as a map to `W`. If every point lies in a convexity chart of `f`, then the image
of `f` is convex. -/
theorem convex_range_of_codRestrict_of_isConvexChart {W : Set E} (hW : IsOpen W)
    (hWc : Convex ℝ W) {hfW : ∀ x, f x ∈ W} (hf : IsProperMap (W.codRestrict f hfW))
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) : Convex ℝ (range f) := by
  set e := toEuclidean (E := E)
  have h := convex_range_of_strictConvexSpace (f := e ∘ f) (W := e '' W)
    (hfW := fun x ↦ mem_image_of_mem e (hfW x)) (e.toHomeomorph.isOpenMap W hW)
    (by simpa using hWc.linear_image e.toLinearEquiv.toLinearMap)
    ((e.toHomeomorph.image W).isProperMap.comp hf)
    (exists_isConvexChart_continuousLinearEquiv_comp hloc e)
  rw [range_comp] at h
  simpa [image_image] using h.linear_image (e.symm : _ →ₗ[ℝ] E)

/-- **The local-to-global principle for fibres, for a map proper into a convex open set.** Let `W`
be a convex open subset of a finite-dimensional real normed space and let `f` be a map from a
connected Hausdorff space into `W` that is proper as a map to `W`. If every point lies in a
convexity chart of `f`, then the fibres of `f` are preconnected, so connected over points of the
image. -/
theorem isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart {W : Set E}
    (hW : IsOpen W) (hWc : Convex ℝ W) {hfW : ∀ x, f x ∈ W}
    (hf : IsProperMap (W.codRestrict f hfW)) (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U)
    (v : E) : IsPreconnected (f ⁻¹' {v}) := by
  set e := toEuclidean (E := E)
  have h := isPreconnected_preimage_singleton_of_strictConvexSpace (f := e ∘ f) (W := e '' W)
    (hfW := fun x ↦ mem_image_of_mem e (hfW x)) (e.toHomeomorph.isOpenMap W hW)
    (by simpa using hWc.linear_image e.toLinearEquiv.toLinearMap)
    ((e.toHomeomorph.image W).isProperMap.comp hf)
    (exists_isConvexChart_continuousLinearEquiv_comp hloc e) (e v)
  convert h using 1
  ext x
  simp

/-- **The local-to-global principle for convexity** (Condevaux–Dazord–Molino, Hilgert–Neeb–Plank).
A proper map from a connected Hausdorff space to a finite-dimensional real normed space, every point
of which lies in a convexity chart, has convex image. -/
theorem convex_range_of_isConvexChart (hf : IsProperMap f)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) : Convex ℝ (range f) :=
  convex_range_of_codRestrict_of_isConvexChart isOpen_univ convex_univ
    ((Homeomorph.Set.univ E).symm.isProperMap.comp hf) hloc

/-- **The local-to-global principle for fibres.** A proper map from a connected Hausdorff space to
a finite-dimensional real normed space, every point of which lies in a convexity chart, has
preconnected fibres, so connected fibres over points of the image. -/
theorem isPreconnected_preimage_singleton_of_isConvexChart (hf : IsProperMap f)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart f U) (v : E) : IsPreconnected (f ⁻¹' {v}) :=
  isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart isOpen_univ convex_univ
    ((Homeomorph.Set.univ E).symm.isProperMap.comp hf) hloc v

/-- **Local minima of locally convex functions are global.** A proper function `g` from a connected
Hausdorff space to `ℝ`, every point of which lies in a convexity chart, attains its minimum at each
of its local minima. -/
theorem isMinOn_of_isLocalMin_of_isConvexChart {g : X → ℝ} (hg : IsProperMap g)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsConvexChart g U) {x : X} (hx : IsLocalMin g x) :
    IsMinOn g univ x := by
  -- Write `c = g x`. The points near which `g ≥ c` form an open set `O`.
  set c := g x
  set O : Set X := {y | ∀ᶠ z in 𝓝 y, c ≤ g z}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  -- A convexity chart `U` meeting `O` at a point `y` of the level `c` lies in `{c ≤ g}`: otherwise
  -- the interval `g '' U` contains values below `c`, and a neighbourhood of `y` on which `g ≥ c`
  -- would not be mapped onto a relative neighbourhood of `c`.
  have key {U : Set X} (hU : IsConvexChart g U) {y : X} (hyU : y ∈ U) (hyO : y ∈ O)
      (hyc : g y = c) {z : X} (hzU : z ∈ U) : c ≤ g z := by
    by_contra! hlt
    obtain ⟨N, hNsub, hNo, hyN⟩ := mem_nhds_iff.1 (inter_mem (hU.isOpen.mem_nhds hyU) hyO)
    have hN := hU.image_mem_nhdsWithin N (hNsub.trans inter_subset_left) hNo y hyN
    rw [hyc] at hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hN
    set t := max (g z) (c - ε / 2)
    have htc : t < c := max_lt hlt (by linarith)
    have htU : t ∈ g '' U := hU.convex_image.segment_subset ⟨z, hzU, rfl⟩ ⟨y, hyU, hyc⟩
      (by rw [segment_eq_Icc hlt.le]; exact ⟨le_max_left _ _, htc.le⟩)
    have htball : t ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right (g z) (c - ε / 2)]
    obtain ⟨w, hwN, hw⟩ := hball ⟨htball, htU⟩
    have hcw : c ≤ g w := (hNsub hwN).2
    rw [hw] at hcw
    exact hcw.not_gt htc
  -- Hence the preconnected level `g ⁻¹' {c}` lies in `O`.
  set V : Set X := {y | ∃ U, IsConvexChart g U ∧ y ∈ U ∧ ∃ z ∈ U, g z < c}
  have hV : IsOpen V := isOpen_iff_forall_mem_open.2 fun y ⟨U, hU, hyU, hz⟩ ↦
    ⟨U, fun y' hy' ↦ ⟨U, hU, hy', hz⟩, hU.isOpen, hyU⟩
  have hcover : g ⁻¹' {c} ⊆ O ∪ V := fun y _ ↦ by
    obtain ⟨U, hyU, hU⟩ := hloc y
    by_cases hz : ∃ z ∈ U, g z < c
    · exact Or.inr ⟨U, hU, hyU, hz⟩
    · push Not at hz
      exact Or.inl (Filter.mem_of_superset (hU.isOpen.mem_nhds hyU) hz)
  have hdisj : g ⁻¹' {c} ∩ (O ∩ V) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y ⟨hyc, hyO, U, hU, hyU, z, hzU, hz⟩ ↦ ?_
    exact (key hU hyU hyO hyc hzU).not_gt hz
  have hlevel : g ⁻¹' {c} ⊆ O := by
    rcases isPreconnected_iff_subset_of_disjoint.1
      (hg.isPreconnected_preimage_singleton_of_isConvexChart hloc c) O V hO hV hcover hdisj with
      h | h
    · exact h
    · exact absurd hdisj (ne_empty_iff_nonempty.2 ⟨x, rfl, hx, h rfl⟩)
  -- Hence `{c ≤ g} = O` is open and closed, so it is everything.
  have hS : {y | c ≤ g y} = O := by
    refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ hy.self_of_nhds
    have hy' : c ≤ g y := hy
    rcases hy'.lt_or_eq with hlt | heq
    · exact (hg.continuous.continuousAt.eventually (lt_mem_nhds hlt)).mono fun _ ↦ le_of_lt
    · exact hlevel heq.symm
  have huniv : {y | c ≤ g y} = univ :=
    IsClopen.eq_univ ⟨isClosed_le continuous_const hg.continuous, hS ▸ hO⟩ ⟨x, le_refl c⟩
  exact isMinOn_univ_iff.2 fun y ↦ (huniv ▸ mem_univ y : y ∈ {y | c ≤ g y})

end IsProperMap
