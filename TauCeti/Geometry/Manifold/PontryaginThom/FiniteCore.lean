/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.Point
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The Pontryagin–Thom collapse of finitely many framed points

Let `M` be a compact oriented `k`-manifold, `k ≥ 1`, and `τ : S × ℝᵏ → M` a framed tube around a
finite set of points: a core `f : S → M` with `S` finite and discrete. Each point `f s` is itself
the core of the framed tube `v ↦ τ (s, v)` (`TauCeti.IsFramedTube.comp_prodMap_const`), whose
collapse `M → Sᵏ` has degree `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`); this sign
records whether the framing at `f s` agrees with the orientation of `M`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`).

The collapse of the whole tube has as degree the sum of these signs
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`): it is the signed count of the
framed points. Indeed the degree is the sum of the local indices of the collapse over its fibre
above the image of the origin, which is the core
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex`), and near `f s` the
collapse of `τ` agrees with the collapse of the tube around the single point `f s`, since both
read the normal coordinate on the open set `τ ({s} × ℝᵏ)`. Reading each sign against one
orientation of `ℝᵏ`, the degree is the sign of the chart `ℝᵏ → Sᵏ` of the complement of the
basepoint times the sum of the signs of the framings
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`). In particular the
degree has the parity of the number of points
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`): the mod-2 degree of the
collapse counts the framed points without orientations.

For instance, for two points of the circle with framings of the same orientation the collapse has
degree twice the sign of either framing, `2` when the framings agree with the orientation of the
circle (`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube`), and with opposite
orientations it has degree `0` (`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube'`).

## Main results

* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`: the collapse of a framed tube with
  finite core has degree the sum of the degrees of the collapses of its points.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`: this degree is the
  sign of the chart of the sphere times the sum of the signs of the framings.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`: this degree is congruent to
  the number of points modulo `2`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7 (the Pontryagin construction) and §5 (the degree as a signed count of preimages).
-/

public section

open Function Metric Module Set Topology

namespace TauCeti

namespace IsFramedTube

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}
  (o : HomologicalOrientation M E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

/-- **The degree of a collapse is the signed count of the framed points.** Let `τ : S × ℝᵏ → M`
be a framed tube in a compact oriented `k`-manifold, `k ≥ 1`, around a finite discrete core `S`.
Then the degree of the Pontryagin–Thom collapse `M → Sᵏ` is the sum, over `s ∈ S`, of the degrees
of the collapses of the tubes `v ↦ τ (s, v)` around the single points `f s`, each of which is `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). -/
theorem degree_pontryaginThomSphereMap_eq_sum {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      ∑ s, o.degree o' hE (pontryaginThomSphereMap
        (h.comp_prodMap_const (isOpen_discrete {s})).isOpenEmbedding s₀) := by
  have hfin : (ContinuousMap.id M ⁻¹' range f).Finite := by simpa using finite_range f
  have hset : hfin.toFinset = Finset.univ.map ⟨f, h.isEmbedding.injective⟩ := by ext; simp
  have hdeg := h.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex o o' hE s₀ hk
    (ContinuousMap.id M) hfin
  rw [ContinuousMap.comp_id, hset, Finset.sum_map] at hdeg
  simp only [Function.Embedding.coeFn_mk] at hdeg
  rw [hdeg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Near `f s` the two collapses agree, so their local indices there agree.
  rw [degree_pontryaginThomSphereMap_point_eq_localIndex o o' hE
    (h.comp_prodMap_const (isOpen_discrete {s})) s₀ hk]
  refine o.localIndex_congr o' finrank_euclideanSpace_fin ?_
  have hc := h.pontryaginThomCollapse_eventuallyEq_comp_prodMap_const (isOpen_discrete {s})
  filter_upwards [hc] with m hm
  simp [coe_pontryaginThomSphereMap, hm]

/-- **The degree of a collapse is the signed count of the framings.** Let `τ : S × ℝᵏ → M` be a
framed tube in a compact oriented `k`-manifold, `k ≥ 1`, around a finite discrete core `S`, and
`oV` an orientation of `ℝᵏ`. Then the degree of the Pontryagin–Thom collapse `M → Sᵏ` is the sign
of the chart `ℝᵏ → Sᵏ` of the complement of the basepoint times the sum, over `s ∈ S`, of the
signs of the framings `v ↦ τ (s, v)`, all read against `oV`. -/
theorem degree_pontryaginThomSphereMap_eq_localIndex_mul_sum
    (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) {S : Type} [TopologicalSpace S]
    [Fintype S] [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M}
    (h : IsFramedTube f τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      oV.localIndex o' ((onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
          ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩) 0 *
        ∑ s, oV.localIndex o
          ⟨fun v ↦ τ (s, v), h.isOpenEmbedding.continuous.comp (.prodMk_right s)⟩ 0 := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Finset.mul_sum]
  -- The framing of the tube `τ ∘ Prod.map (fun _ ↦ s) id` around `f s` is `v ↦ τ (s, v)` by
  -- definition of the composite.
  exact Finset.sum_congr rfl fun s _ ↦ (h.comp_prodMap_const (isOpen_discrete {s}))
    |>.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex o o' hE oV s₀ hk

/-- **The mod-2 degree of a collapse counts the framed points.** The Pontryagin–Thom collapse
`M → Sᵏ` of a framed tube around a finite discrete core `S` in a compact oriented `k`-manifold,
`k ≥ 1`, has degree congruent modulo `2` to the number of points of `S`. -/
theorem degree_pontryaginThomSphereMap_modEq_card {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) ≡ Fintype.card S [ZMOD 2] := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Fintype.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]
  refine Int.ModEq.sum fun s _ ↦ ?_
  -- Each framed point contributes `±1`, which is `1` modulo `2`.
  rcases (h.comp_prodMap_const (isOpen_discrete {s}))
    |>.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one o o' hE s₀ hk with hs | hs <;>
    simp [hs, Int.ModEq]

end IsFramedTube

end TauCeti
