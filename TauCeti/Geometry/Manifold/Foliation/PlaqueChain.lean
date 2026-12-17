/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.GoodCover
public import TauCeti.Geometry.Manifold.Foliation.Sliding
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Plaque chains in a good cover

A finite list of intermediate charts determines a partial diffeomorphism between the transverse
coordinates of two charts of a good cover. Its source consists of the plaques that can be
followed along the entire chain. For a countable cover these composites form a countable family.

In the namespace `TauCeti.Foliation.IsGoodFoliationCover`:

* `exists_transitionChain_of_isSliding` gives a single composite computing the transverse
  coordinates of the endpoints of a sliding for all nearby parameters.
* `exists_isSliding_of_transitionChain` realizes a composite by a sliding between prescribed
  continuous families of endpoints. The path at the base parameter is constructed along the
  chain, so this does not prescribe a sliding of a given path.
* `sameLeaf_iff_exists_transitionChain` identifies the leaves with the orbits of these maps
  in transverse coordinates.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008),
  §2.2, arXiv:math/0504095v2, pp. 8–11 (holonomy and transverse transition maps).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation.IsGoodFoliationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω} {α : Type*} {F : Foliation I n M k}
  {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
  (h : F.IsGoodFoliationCover φ)

/-- Compose transverse transitions from `i` to `j`, visiting the listed intermediate charts
in order. The empty list gives the direct transition on the overlap of `i` and `j`. -/
def transitionChain (h : F.IsGoodFoliationCover φ) (i j : α) :
    List α → PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) Q Q m
  | [] => h.transition i j
  | a :: l => (h.transition i a).trans (transitionChain h a j l)

/-- With no intermediate charts the chain consists of just one transition. -/
@[simp] theorem transitionChain_nil (i j : α) :
    h.transitionChain i j [] = h.transition i j := (rfl)

/-- The first intermediate chart gives the first step in a composite. -/
@[simp] theorem transitionChain_cons (i j a : α) (l : List α) :
    h.transitionChain i j (a :: l) = (h.transition i a).trans (h.transitionChain a j l) := (rfl)

variable {N₀ N₁ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {ι₁ : N₁ → M}
  {γ : ℝ → M} {z₀ : N₀} {U : Set N₀} {Γ : N₀ → ℝ → M} {f : N₀ → N₁} {i j : α}

/-- In the transverse coordinates of any charts at the ends, a single chain of transitions
computes the endpoint map of a sliding near its base parameter. Neither endpoint map into the
manifold has to be an embedding. -/
theorem exists_transitionChain_of_isSliding (hm : m ≠ 0) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ f)
    (hi : ι₀ z₀ ∈ (φ i).source) (hj : ι₁ (f z₀) ∈ (φ j).source) :
    ∃ l, ∀ᶠ z in 𝓝 z₀, (φ i (ι₀ z)).2 ∈ (h.transitionChain i j l).source ∧
      h.transitionChain i j l (φ i (ι₀ z)).2 = (φ j (ι₁ (f z))).2 := by
  -- As in the uniqueness proof in Foliation.Holonomy, propagate a locally constant property
  -- of times. Here the property is the existence of a chain to the final chart.
  let A (t : unitInterval) (a : α) :=
    ∃ l, ∀ᶠ z in 𝓝 z₀, (φ a (Γ z t)).2 ∈ (h.transitionChain a j l).source ∧
      h.transitionChain a j l (φ a (Γ z t)).2 = (φ j (ι₁ (f z))).2
  let B (t : unitInterval) := ∃ a, γ t ∈ (φ a).source ∧ A t a
  have htest (t : unitInterval) (a : α) (ha : γ t ∈ (φ a).source) : B t ↔ A t a := by
    refine ⟨?_, fun ht ↦ ⟨a, ha, ht⟩⟩
    rintro ⟨b, hb, l, hl⟩
    refine ⟨b :: l, ?_⟩
    filter_upwards [hs.eventually_apply_mem t ((φ a).open_source.mem_nhds ha),
      hs.eventually_apply_mem t ((φ b).open_source.mem_nhds hb), hl] with z hza hzb hz
    rw [h.transitionChain_cons, PartialDiffeomorph.trans_source, PartialDiffeomorph.coe_trans,
      mem_inter_iff, mem_preimage, Function.comp_apply, h.transition_apply hza hzb]
    exact ⟨⟨h.snd_mem_transition_source hza hzb, hz.1⟩, hz.2⟩
  have hloc : IsLocallyConstant B := (IsLocallyConstant.iff_eventually_eq B).mpr fun t ↦ by
    obtain ⟨a, ha⟩ := iUnion_eq_univ_iff.mp h.iUnion_source (γ t)
    have hc : Continuous (fun u : unitInterval ↦ γ u) :=
      continuousOn_iff_continuous_domRestrict.mp hs.isLeafwisePath_path.continuousOn
    filter_upwards [hc.continuousAt ((φ a).open_source.mem_nhds ha),
      hs.eventually_snd_eq (h.isFoliationChart a) hm ha] with s hs' he
    rw [eq_iff_iff, htest s a hs', htest t a ha]
    constructor <;> rintro ⟨l, hl⟩ <;> refine ⟨l, ?_⟩ <;>
      filter_upwards [hl, he] with z hz hez
    · exact hez ▸ hz
    · exact hez.symm ▸ hz
  have h1 : B 1 := by
    rw [htest 1 j (hs.path_one ▸ hj)]
    refine ⟨[], ?_⟩
    filter_upwards [hs.eventually_apply_mem 1 ((φ j).open_source.mem_nhds (hs.path_one ▸ hj)),
      hs.isOpen.mem_nhds hs.mem] with z hz hu
    rw [h.transitionChain_nil, Set.Icc.coe_one, ← hs.apply_one z hu]
    exact ⟨h.snd_mem_transition_source hz hz, h.transition_apply hz hz⟩
  obtain ⟨l, hl⟩ := (htest 0 i (hs.path_zero ▸ hi)).mp
    ((hloc.apply_eq_of_preconnectedSpace 0 1).mpr h1)
  refine ⟨l, ?_⟩
  filter_upwards [hl, hs.isOpen.mem_nhds hs.mem] with z hz hu
  rwa [Set.Icc.coe_zero, hs.apply_zero z hu] at hz

-- Use horizontal segments to slide between continuously varying points in the same plaque.
include h in
private theorem exists_isSliding_in_chart (hm : 1 ≤ m)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt (ι₁ ∘ f) z)
    (he : ∀ᶠ z in 𝓝 z₀, ι₀ z ∈ (φ i).source ∧ ι₁ (f z) ∈ (φ i).source ∧
      (φ i (ι₀ z)).2 = (φ i (ι₁ (f z))).2) :
    ∃ γ U Γ, F.IsSliding ι₀ ι₁ γ z₀ U Γ f := by
  obtain ⟨U, hU, ho, hz₀⟩ := eventually_nhds_iff.mp (he.and (h₀.and h₁))
  let a := φ i ∘ ι₀
  let b := φ i ∘ (ι₁ ∘ f)
  have ha : ContinuousOn a U := (φ i).contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hU z hz).2.1.continuousWithinAt) (fun z hz ↦ (hU z hz).1.1)
  have hb : ContinuousOn b U := (φ i).contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hU z hz).2.2.continuousWithinAt) (fun z hz ↦ (hU z hz).1.2.1)
  obtain ⟨c, r, _, ht⟩ := h.target_eq_ball i
  have hconv : Convex ℝ (φ i).target := ht ▸ convex_ball c r
  have hseg (z) (hz : z ∈ U) : segment ℝ (a z) (b z) ⊆ (φ i).target :=
    hconv.segment_subset ((φ i).map_source (hU z hz).1.1) ((φ i).map_source (hU z hz).1.2.1)
  let Δ (z : N₀) := (φ i).symm ∘ AffineMap.lineMap (a z) (b z) (k := ℝ)
  refine ⟨Δ z₀, U, Δ, ho, hz₀, ?_, fun z hz ↦
    (h.isFoliationChart i).isLeafwisePath_symm_comp_lineMap hm (hU z hz).1.2.2 (hseg z hz),
    ?_, ?_, eqOn_refl _ _⟩
  · have hc : ContinuousOn (fun p : N₀ × ℝ ↦ (a p.1, b p.1, p.2)) (U ×ˢ Icc 0 1) :=
      (ha.comp continuousOn_fst mapsTo_fst_prod).prodMk
        ((hb.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd)
    have hline := (AffineMap.lineMap_continuous_uncurry (P := P × Q) (R := ℝ)).comp_continuousOn hc
    exact (φ i).symm.contMDiffOn.continuousOn.comp hline
      (fun p hp ↦ hseg p.1 hp.1 (lineMap_mem_segment ℝ _ _ hp.2))
  · intro z hz
    simp [Δ, a, (hU z hz).1.1]
  · intro z hz
    simp [Δ, b, (hU z hz).1.2.1]

-- To pass to the next chart, lift the initial transverse coordinates continuously into the
-- overlap through a chosen intersection point, then slide to that lift in the initial chart.
private theorem exists_isSliding_to_overlap (hm : 1 ≤ m)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hi : ι₀ z₀ ∈ (φ i).source)
    (hv : (φ i (ι₀ z₀)).2 ∈ (h.transition i j).source) :
    ∃ σ : N₀ → M, (∃ γ U Γ, F.IsSliding ι₀ σ γ z₀ U Γ id) ∧
      (∀ᶠ z in 𝓝 z₀, ContinuousAt σ z) ∧ σ z₀ ∈ (φ j).source ∧
      ∀ᶠ z in 𝓝 z₀, (φ j (σ z)).2 = h.transition i j (φ i (ι₀ z)).2 := by
  rw [h.transition_source] at hv
  obtain ⟨x, hx, he⟩ := hv
  let s (z : N₀) := ((φ i x).1, (φ i (ι₀ z)).2)
  have hs : s z₀ = φ i x := Prod.ext rfl he.symm
  have hi' := h₀.self_of_nhds ((φ i).open_source.mem_nhds hi)
  have hc : ∀ᶠ z in 𝓝 z₀, ContinuousAt s z := by
    filter_upwards [h₀, hi'] with z hz hz'
    exact continuousAt_const.prodMk
      (((φ i).contMDiffOn.continuousOn.continuousAt
        ((φ i).open_source.mem_nhds hz')).comp hz).snd
  let σ := (φ i).symm ∘ s
  have ht := hc.self_of_nhds ((φ i).open_target.mem_nhds (hs ▸ (φ i).map_source hx.1))
  have hσ : ∀ᶠ z in 𝓝 z₀, ContinuousAt σ z := by
    filter_upwards [hc, ht] with z hz hz'
    exact ((φ i).symm.contMDiffOn.continuousOn.continuousAt
      ((φ i).open_target.mem_nhds hz')).comp hz
  have hxσ : σ z₀ = x := by simp [σ, hs, hx.1]
  have hj : σ z₀ ∈ (φ j).source := hxσ ▸ hx.2
  have heq : ∀ᶠ z in 𝓝 z₀, σ z ∈ (φ i).source ∧ (φ i (σ z)).2 = (φ i (ι₀ z)).2 := by
    filter_upwards [ht] with z hz
    exact ⟨(φ i).map_target hz, (congrArg Prod.snd ((φ i).right_inv hz) : (φ i (σ z)).2 = (s z).2)⟩
  refine ⟨σ, h.exists_isSliding_in_chart (i := i) hm h₀ hσ ?_, hσ, hj, ?_⟩
  · filter_upwards [hi', heq] with z hz hez
    exact ⟨hz, hez.1, hez.2.symm⟩
  · filter_upwards [heq, hσ.self_of_nhds ((φ j).open_source.mem_nhds hj)] with z hz hz'
    rw [← hz.2, h.transition_apply hz.1 hz']

/-- If two locally continuous families of points are related in transverse coordinates by
a fixed transition chain near the base parameter, there is a sliding between them with the
prescribed endpoint map. On the target side continuity is required only of the composite
`ι₁ ∘ f`. -/
theorem exists_isSliding_of_transitionChain (hm : 1 ≤ m)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt (ι₁ ∘ f) z)
    (hi : ι₀ z₀ ∈ (φ i).source) (hj : ι₁ (f z₀) ∈ (φ j).source) {l : List α}
    (hv : (φ i (ι₀ z₀)).2 ∈ (h.transitionChain i j l).source)
    (hl : ∀ᶠ z in 𝓝 z₀, h.transitionChain i j l (φ i (ι₀ z)).2 = (φ j (ι₁ (f z))).2) :
    ∃ γ U Γ, F.IsSliding ι₀ ι₁ γ z₀ U Γ f := by
  induction l generalizing i ι₀ with
  | nil =>
    rw [h.transitionChain_nil] at hv hl
    obtain ⟨σ, ⟨_, _, _, hs⟩, hc, hσ, he⟩ :=
      h.exists_isSliding_to_overlap hm h₀ hi hv
    obtain ⟨_, _, _, ht⟩ := h.exists_isSliding_in_chart (i := j) hm hc h₁ (by
      filter_upwards [hc.self_of_nhds ((φ j).open_source.mem_nhds hσ),
        h₁.self_of_nhds ((φ j).open_source.mem_nhds hj), he, hl] with z hz hz' hze hzl
      exact ⟨hz, hz', hze.trans hzl⟩)
    exact ⟨_, _, _, hs.trans ht continuousOn_id⟩
  | cons a l ih =>
    rw [h.transitionChain_cons, PartialDiffeomorph.trans_source] at hv
    simp only [h.transitionChain_cons, PartialDiffeomorph.coe_trans, Function.comp_apply] at hl
    obtain ⟨σ, ⟨_, _, _, hs⟩, hc, hσ, he⟩ :=
      h.exists_isSliding_to_overlap hm h₀ hi hv.1
    have hmem : (φ a (σ z₀)).2 ∈ (h.transitionChain a j l).source := by
      rw [he.self_of_nhds]
      exact hv.2
    obtain ⟨_, _, _, ht⟩ := ih hc hσ hmem (by
      filter_upwards [he, hl] with z hze hzl
      rwa [hze])
    exact ⟨_, _, _, hs.trans ht continuousOn_id⟩

/-- The orbits of the transverse transitions recover the leaf relation. For any charts
containing the two points, one may start and finish the chain in those charts. -/
theorem sameLeaf_iff_exists_transitionChain (hm : 1 ≤ m) {x y : M}
    (hx : x ∈ (φ i).source) (hy : y ∈ (φ j).source) :
    F.SameLeaf x y ↔ ∃ l, (φ i x).2 ∈ (h.transitionChain i j l).source ∧
      h.transitionChain i j l (φ i x).2 = (φ j y).2 := by
  -- A single path is a family over a one-point parameter space.
  constructor
  · intro hxy
    obtain ⟨c, hc, hcx, hcy⟩ := joinedByTangentCurve_iff.mp
      (sameLeaf_iff_joinedByTangentCurve.mp hxy)
    have hs : F.IsSliding (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) c () univ (fun _ ↦ c) id :=
      ⟨isOpen_univ, mem_univ _, hc.continuousOn.comp continuousOn_snd mapsTo_snd_prod,
        fun _ _ ↦ hc, fun _ _ ↦ hcx, fun _ _ ↦ hcy, eqOn_refl _ _⟩
    obtain ⟨l, hl⟩ := h.exists_transitionChain_of_isSliding (zero_lt_one.trans_le hm).ne' hs hx hy
    exact ⟨l, hl.self_of_nhds⟩
  · rintro ⟨l, hl⟩
    obtain ⟨_, _, _, hs⟩ := h.exists_isSliding_of_transitionChain
      (ι₀ := fun _ : Unit ↦ x) (ι₁ := fun _ : Unit ↦ y) (f := id) (z₀ := ()) (l := l) hm
      (Eventually.of_forall fun _ ↦ continuousAt_const)
      (Eventually.of_forall fun _ ↦ continuousAt_const) hx hy hl.1
      (Eventually.of_forall fun _ ↦ hl.2)
    exact hs.sameLeaf hs.mem

end TauCeti.Foliation.IsGoodFoliationCover
