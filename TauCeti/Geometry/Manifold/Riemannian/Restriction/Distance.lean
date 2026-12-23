/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Topology.EMetricSpace.Component

/-!
# Local distance in open Riemannian submanifolds

Let `U` be an open subset of a Riemannian manifold `M`, and give `U` the restricted metric.
Restriction cannot decrease intrinsic distances
(`TopologicalSpace.Opens.riemannianEDist_le_riemannianEDist_subtype`), and the converse holds
locally: if the ambient ball `B(p, r)` lies in `U` and `d(p, q) < r`, then the Riemannian distance
of `U` between `p` and `q` is `d(p, q)`. Indeed, an ambient curve from `p` to `q` of length less
than `r` stays in `B(p, r)`, so it is a curve in `U` of the same length. No completeness or
connectedness of `U` or of `M` is used; distances and radii are extended, so points in different
components may be at infinite distance.

If the ambient extended distance is the Riemannian distance, `B(p, R) ⊆ U` and `r < R`, the
closed ball of radius `r` about `p` in `U` is the ambient closed ball of radius `r`. One is compact
exactly when the other is. This lets arguments that need compact closed balls, such as the
continuation of geodesics, run in `U` under a compactness hypothesis on a ball of `M`.

## Main results

* `TopologicalSpace.Opens.riemannianEDist_open_eq_of_riemannianEDist_lt_subset`: the intrinsic
  distances in `U` and `M` agree from `p` on any ambient intrinsic ball contained in `U`.
* `TopologicalSpace.Opens.image_val_setOfPred_riemannianEDist_lt`: the inclusion maps the
  intrinsic open ball in `U` onto the ambient intrinsic ball when that ball is contained in `U`.
* `TopologicalSpace.Opens.riemannianEDist_open_eq_edist_of_eball_subset`: the distance of `U` from
  `p` is the ambient distance on an ambient ball around `p` contained in `U`.
* `TopologicalSpace.Opens.image_val_setOfPred_riemannianEDist_open_le`: if `B(p, R) ⊆ U` and
  `r < R`, the points of `U` at distance at most `r` from `p` in `U` form the ambient closed ball
  of radius `r`.
* `TopologicalSpace.Opens.isCompact_setOfPred_riemannianEDist_open_le_iff`: that set is compact
  if and only if the ambient closed ball of radius `r` is.
* `TopologicalSpace.Opens.eventually_riemannianEDist_open_eq_edist`: the distance of `U` from `p`
  is the ambient distance near `p`.
* `TopologicalSpace.Opens.exists_eball_riemannianEDist_open_eq_edist`: the distance of `U` is the
  ambient distance between any two points of a small ball around `p`.
* `TopologicalSpace.Opens.exists_nhds_riemannianEDist_open_eq`: on a neighborhood of any point
  of `U`, the restricted Riemannian distance equals the ambient Riemannian distance.
* `TopologicalSpace.Opens.instIsRiemannianManifoldEBallTopOpens`: the inherited distance of a
  finite-distance component `TauCeti.eballTopOpens p` is its own Riemannian distance.
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti.Manifold
open scoped ENNReal Manifold Topology TauCeti

namespace TopologicalSpace.Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*}

section Intrinsic

variable [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- If the ambient intrinsic ball about `p` lies in `U` and contains `q`, the intrinsic distance
between `p` and `q` calculated in `U` equals the ambient intrinsic distance. -/
theorem riemannianEDist_open_eq_of_riemannianEDist_lt_subset (U : Opens M) (p q : U) {r : ℝ≥0∞}
    (hball : {x : M | riemannianEDist I (p : M) x < r} ⊆ U)
    (hq : riemannianEDist I (p : M) q < r) :
    riemannianEDist I p q = riemannianEDist I (p : M) q := by
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_)
    (U.riemannianEDist_le_riemannianEDist_subtype p q)
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hc hq)
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    apply hball
    rw [Set.mem_ofPred_eq, ← h0]
    exact ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2))
      rfl rfl ht.1).trans (pathELength_mono le_rfl ht.2)).trans_lt
        (hlen.trans_le (min_le_right _ _))
  let η : ℝ → U := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hmap t ht⟩ else p
  have heq : EqOn ((Subtype.val : U → M) ∘ η) γ (Icc 0 1) := by
    intro t ht
    simp only [Function.comp_apply, η, ht, ↓reduceDIte]
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) := fun t ht ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp
      ((hγ t ht).congr_of_mem heq ht)
  have hη0 : η 0 = p := Subtype.ext ((heq (by simp : (0 : ℝ) ∈ Icc 0 1)).trans h0)
  have hη1 : η 1 = q := Subtype.ext ((heq (by simp : (1 : ℝ) ∈ Icc 0 1)).trans h1)
  have hηlen : pathELength I η 0 1 = pathELength I γ 0 1 := by
    rw [pathELength_subtypeVal_comp]
    exact pathELength_congr heq
  exact (riemannianEDist_le_pathELength hη hη0 hη1 zero_le_one).trans_lt
    (hηlen.trans_lt (hlen.trans_le (min_le_left _ _)))

/-- The inclusion maps an intrinsic ball for the restricted metric onto the ambient intrinsic
ball whenever that ambient ball lies in the open submanifold. -/
theorem image_val_setOfPred_riemannianEDist_lt (U : Opens M) (p : U) {r : ℝ≥0∞}
    (hball : {q : M | riemannianEDist I (p : M) q < r} ⊆ U) :
    Subtype.val '' {q : U | riemannianEDist I p q < r} =
      {q : M | riemannianEDist I (p : M) q < r} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact (U.riemannianEDist_le_riemannianEDist_subtype p q).trans_lt hq
  · refine ⟨⟨x, hball hx⟩, ?_, rfl⟩
    exact (U.riemannianEDist_open_eq_of_riemannianEDist_lt_subset p _ hball hx).trans_lt hx

end Intrinsic

variable [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- If the ambient ball `B(p, r)` lies in the open set `U` and `d(p, q) < r`, then the Riemannian
distance of `U` between `p` and `q` is their ambient distance. -/
theorem riemannianEDist_open_eq_edist_of_eball_subset (U : Opens M) (p q : U) {r : ℝ≥0∞}
    (hball : Metric.eball (p : M) r ⊆ U) (hq : edist (p : M) q < r) :
    riemannianEDist I p q = edist (p : M) q := by
  rw [IsRiemannianManifold.out (I := I) (M := M)] at hq ⊢
  exact U.riemannianEDist_open_eq_of_riemannianEDist_lt_subset p q
    (fun _ hx ↦ hball (Metric.mem_eball'.mpr (by
      simpa only [Set.mem_ofPred_eq, IsRiemannianManifold.out (I := I) (M := M)] using hx))) hq

/-- If the ambient ball `B(p, R)` lies in the open set `U` and `r < R`, then the Riemannian
distance of `U` between `p` and `q` is at most `r` if and only if `d(p, q) ≤ r`. -/
theorem riemannianEDist_open_le_iff_edist_le (U : Opens M) (p q : U) {r R : ℝ≥0∞}
    (hball : Metric.eball (p : M) R ⊆ U) (hr : r < R) :
    riemannianEDist I p q ≤ r ↔ edist (p : M) q ≤ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsRiemannianManifold.out (I := I) (M := M)]
    exact (U.riemannianEDist_le_riemannianEDist_subtype p q).trans h
  · rwa [U.riemannianEDist_open_eq_edist_of_eball_subset p q hball (h.trans_lt hr)]

/-- The inclusion maps an intrinsic open ball of the restricted metric onto the corresponding
ambient ball whenever the latter lies in the open submanifold. -/
theorem image_val_setOfPred_riemannianEDist_open_lt (U : Opens M) (p : U) {r : ℝ≥0∞}
    (hball : Metric.eball (p : M) r ⊆ U) :
    Subtype.val '' {q : U | riemannianEDist I p q < r} = Metric.eball (p : M) r := by
  have heq : {q : M | riemannianEDist I (p : M) q < r} = Metric.eball (p : M) r := by
    ext q
    rw [Set.mem_ofPred_eq, Metric.mem_eball', ← IsRiemannianManifold.out (I := I) (M := M)]
  rw [← heq] at hball ⊢
  exact U.image_val_setOfPred_riemannianEDist_lt p hball

/-- If the ambient ball `B(p, R)` lies in the open set `U` and `r < R`, then the points of `U` at
Riemannian distance at most `r` from `p` in `U` form the ambient closed ball of radius `r` about
`p`. -/
theorem image_val_setOfPred_riemannianEDist_open_le (U : Opens M) (p : U) {r R : ℝ≥0∞}
    (hball : Metric.eball (p : M) R ⊆ U) (hr : r < R) :
    Subtype.val '' {q : U | riemannianEDist I p q ≤ r} = Metric.closedEBall (p : M) r := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact Metric.mem_closedEBall'.mpr
      ((U.riemannianEDist_open_le_iff_edist_le p q hball hr).mp hq)
  · rw [Metric.mem_closedEBall'] at hx
    exact ⟨⟨x, hball (Metric.mem_eball'.mpr (hx.trans_lt hr))⟩,
      (U.riemannianEDist_open_le_iff_edist_le p _ hball hr).mpr hx, rfl⟩

/-- If the ambient ball `B(p, R)` lies in the open set `U` and `r < R`, then the set of points of
`U` at Riemannian distance at most `r` from `p` in `U` is compact if and only if the ambient closed
ball of radius `r` about `p` is compact. No completeness of `U` is used. -/
theorem isCompact_setOfPred_riemannianEDist_open_le_iff (U : Opens M) (p : U) {r R : ℝ≥0∞}
    (hball : Metric.eball (p : M) R ⊆ U) (hr : r < R) :
    IsCompact {q : U | riemannianEDist I p q ≤ r} ↔ IsCompact (Metric.closedEBall (p : M) r) := by
  rw [Subtype.isCompact_iff, U.image_val_setOfPred_riemannianEDist_open_le p hball hr]

/-- Near each point `p` of an open set `U`, the Riemannian distance of `U` from `p` is the ambient
distance, even when `U` is not complete. -/
theorem eventually_riemannianEDist_open_eq_edist (U : Opens M) (p : U) :
    ∀ᶠ q : U in 𝓝 p, riemannianEDist I p q = edist (p : M) q := by
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp (U.isOpen.mem_nhds p.property)
  have hnear : ∀ᶠ q : U in 𝓝 p, edist (p : M) q < r :=
    (continuous_const.edist continuous_subtypeVal).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  exact hnear.mono fun q hq ↦ U.riemannianEDist_open_eq_edist_of_eball_subset p q hball hq

/-- Around each point `p` of an open set `U` there is a ball on which the Riemannian distance of
`U` between any two points is their ambient distance. -/
theorem exists_eball_riemannianEDist_open_eq_edist (U : Opens M) (p : U) :
    ∃ r > 0, ∀ x y : U, edist (x : M) p < r → edist (y : M) p < r →
      riemannianEDist I x y = edist (x : M) y := by
  obtain ⟨R, hR, hball⟩ := EMetric.mem_nhds_iff.mp (U.isOpen.mem_nhds p.property)
  refine ⟨R / 2 / 2, ENNReal.half_pos (ENNReal.half_pos hR.ne').ne', fun x y hx hy ↦ ?_⟩
  have hsubset : Metric.eball (x : M) (R / 2) ⊆ U := fun z hz ↦ hball <|
    calc edist z (p : M) ≤ edist z x + edist (x : M) p := edist_triangle _ _ _
      _ < R / 2 + R / 2 := ENNReal.add_lt_add hz (hx.trans_le ENNReal.half_le_self)
      _ = R := ENNReal.add_halves R
  have hxy : edist (x : M) y < R / 2 :=
    calc edist (x : M) y ≤ edist (x : M) p + edist (y : M) p := edist_triangle_right _ _ _
      _ < R / 2 / 2 + R / 2 / 2 := ENNReal.add_lt_add hx hy
      _ = R / 2 := ENNReal.add_halves _
  exact U.riemannianEDist_open_eq_edist_of_eball_subset x y hsubset hxy

/-- On a neighborhood of a point of an open subset, its restricted Riemannian distance agrees
with the ambient Riemannian distance. -/
theorem exists_nhds_riemannianEDist_open_eq (U : Opens M) (z : U) :
    ∃ W ∈ 𝓝 z.val, ∃ hW : W ⊆ U, ∀ x (hx : x ∈ W) y (hy : y ∈ W),
      riemannianEDist I (⟨x, hW hx⟩ : U) ⟨y, hW hy⟩ = riemannianEDist I x y := by
  obtain ⟨r, hr, hd⟩ := U.exists_eball_riemannianEDist_open_eq_edist (I := I) z
  refine ⟨Metric.eball z.val r ∩ U, inter_mem (Metric.eball_mem_nhds _ hr)
    (U.isOpen.mem_nhds z.property), inter_subset_right, ?_⟩
  intro x hx y hy
  rw [← IsRiemannianManifold.out (I := I) (M := M)]
  exact hd ⟨x, hx.2⟩ ⟨y, hy.2⟩ hx.1 hy.1

/-- The finite-distance component of `p`, with the restricted Riemannian metric, has its inherited
distance as its Riemannian distance. -/
instance instIsRiemannianManifoldEBallTopOpens (p : M) :
    IsRiemannianManifold I (TauCeti.eballTopOpens p) := by
  refine ⟨fun x y ↦ ((TauCeti.eballTopOpens p).riemannianEDist_open_eq_edist_of_eball_subset x y
    ?_ (edist_lt_top x y)).symm⟩
  rw [TauCeti.coe_eballTopOpens,
    TauCeti.eball_top_eq_of_edist_ne_top (TauCeti.mem_eballTopOpens.1 x.property).ne]

end TopologicalSpace.Opens
