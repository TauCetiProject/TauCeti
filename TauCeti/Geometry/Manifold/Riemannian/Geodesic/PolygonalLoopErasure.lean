/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.Path.Variation
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.UnitInterval.Basic

/-!
# Loop erasure of a minimizing geodesic polygon

A finite polygon made of minimizing geodesic edges contains a simple polygon between
its endpoints, of no greater length or edge count. At each step, the last point of a
new edge on the current simple prefix determines the portion to keep.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A polygon edge is the restriction of a minimizing Riemannian geodesic to the unit interval. -/
def IsMinimizingPolygonEdge {x y : M} (p : Path x y) : Prop :=
  ∃ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) ∧ IsGeodesicSegment γ x y ∧
    ∀ t : unitInterval, p t = γ t

namespace IsMinimizingPolygonEdge

variable {x y : M} {p : Path x y}

/-- A portion of a minimizing edge is a minimizing edge. -/
theorem subpath (hp : IsMinimizingPolygonEdge I p) (a b : unitInterval) :
    IsMinimizingPolygonEdge I (p.subpath a b) := by
  obtain ⟨γ, hγ, hmetric, hEq⟩ := hp
  let f : ℝ → ℝ := AffineMap.lineMap (a : ℝ) b
  have hf (u : ℝ) : f u = ((b : ℝ) - a) * u + a := by
    change AffineMap.lineMap (a : ℝ) b u = _
    rw [AffineMap.lineMap_apply_ring]
    ring
  have hmap : MapsTo f (Icc 0 1) (Icc 0 1) :=
    (convex_Icc 0 1).mapsTo_lineMap a.property b.property
  have hgeo : IsGeodesicCurveOn I (γ ∘ f) (Icc 0 1) := by
    have he : f = fun u : ℝ ↦ ((b : ℝ) - a) * u + a := funext hf
    rw [he]
    exact hγ.comp_affine _ _ (uniqueDiffOn_Icc zero_lt_one) (hmap.congr fun u _ ↦ hf u)
  exact ⟨γ ∘ f, hgeo, by
    rw [hEq a, hEq b]
    exact hmetric.comp_lineMap a.property b.property, fun t ↦ by
    change p (Icc.convexComb a b t) = γ (f t)
    rw [hEq]
    congr 1
    rw [Icc.coe_convexComb, hf]
    ring⟩

/-- A minimizing edge between distinct points has no self-intersections. -/
theorem injective (hp : IsMinimizingPolygonEdge I p) (hxy : x ≠ y) : Injective p := by
  obtain ⟨γ, -, hmetric, heq⟩ := hp
  intro a b hab
  have h := hmetric.dist_eq a a.property b b.property
  rw [← heq a, ← heq b, hab, dist_self] at h
  have hab' := (mul_eq_zero.mp h.symm).resolve_right (dist_ne_zero.mpr hxy)
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hab'))

/-- The length of a minimizing edge is its endpoint distance. -/
theorem eVariationOn_eq_edist (hp : IsMinimizingPolygonEdge I p) :
    eVariationOn p univ = edist x y := by
  obtain ⟨γ, -, hmetric, heq⟩ := hp
  have h : EqOn p.extend γ (Icc 0 1) := fun t ht ↦
    (p.extend_extends' ⟨t, ht⟩).trans (heq ⟨t, ht⟩)
  rw [← Path.eVariationOn_extend, eVariationOn.eq_of_eqOn h]
  exact hmetric.eVariationOn_eq

/-- A Riemannian geodesic realizing its endpoint distance is a minimizing polygon edge. -/
theorem of_pathELength_eq [IsRiemannianManifold I M]
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1))
    (he : ∀ t : unitInterval, p t = γ t) (hL : pathELength I γ 0 1 = edist x y) :
    IsMinimizingPolygonEdge I p := by
  have h0 : γ 0 = x := (he 0).symm.trans p.source
  have h1 : γ 1 = y := (he 1).symm.trans p.target
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hspeed : ‖curveVelocityWithin I γ (Icc 0 1) 0‖ₑ = edist x y := by
    simpa using (hγ.pathELength_eq isPreconnected_Icc hzero hone hzero).symm.trans hL
  refine ⟨γ, hγ, isGeodesicSegment_of_dist_le h0 h1 ?_, he⟩
  intro a ha b hb hab
  have hdiff : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) :=
    (hγ.contMDiffOn.of_le (by simp)).mono (Icc_subset_Icc ha.1 hb.2)
  have h := IsRiemannianManifold.edist_le_pathELength (I := I) hdiff hab
  rw [hγ.pathELength_eq isPreconnected_Icc ha hb hzero, hspeed, edist_dist x y,
    ← ENNReal.ofReal_mul dist_nonneg, edist_dist] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg (sub_nonneg.mpr hab))).mp h
  simpa only [mul_comm] using h'

private theorem cast (hp : IsMinimizingPolygonEdge I p) {x' y' : M}
    (hx : x' = x) (hy : y' = y) : IsMinimizingPolygonEdge I (p.cast hx hy) := by
  subst x' y'
  exact hp

end IsMinimizingPolygonEdge

variable (I) in
/-- A finite geodesic polygon with its number of edges. A constant polygon can have no edges. -/
inductive IsGeodesicPolygonalPath :
    {x y : M} → Path x y → ℕ → Prop
  | refl (x : M) : IsGeodesicPolygonalPath (Path.refl x) 0
  | edge {x y : M} {p : Path x y} (hp : IsMinimizingPolygonEdge I p) :
      IsGeodesicPolygonalPath p 1
  | snoc {x y z : M} {p : Path x y} {q : Path y z} {n : ℕ}
      (hp : IsGeodesicPolygonalPath p n) (hq : IsMinimizingPolygonEdge I q) :
      IsGeodesicPolygonalPath (p.trans q) (n + 1)

namespace IsGeodesicPolygonalPath

variable {x y : M} {p : Path x y} {n : ℕ}

/-- Transporting the endpoints preserves the polygon and its edge count. -/
theorem cast (hp : IsGeodesicPolygonalPath I p n) {x' y' : M} (hx : x' = x) (hy : y' = y) :
    IsGeodesicPolygonalPath I (p.cast hx hy) n := by
  subst x' y'
  exact hp

section PathTools

variable {X : Type*} [TopologicalSpace X] {a b c : X}

private def leftHalfParam (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

private def rightHalfParam (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

private theorem trans_apply_leftHalf (p : Path a b) (q : Path b c) (t : unitInterval) :
    (p.trans q) (leftHalfParam t) = p t := by
  have h : (leftHalfParam t : ℝ) ≤ 1 / 2 := by
    change (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.property.2]
  have hx := p.extend_trans_of_le_half q h
  rw [show (2 : ℝ) * (leftHalfParam t : ℝ) = t by
    change 2 * ((t : ℝ) / 2) = t
    ring] at hx
  simpa only [Path.extend_extends'] using hx

private theorem trans_apply_rightHalf (p : Path a b) (q : Path b c) (t : unitInterval) :
    (p.trans q) (rightHalfParam t) = q t := by
  have h : 1 / 2 ≤ (rightHalfParam t : ℝ) := by
    change 1 / 2 ≤ ((t : ℝ) + 1) / 2
    linarith [t.property.1]
  have hx := p.extend_trans_of_half_le q h
  rw [show (2 : ℝ) * (rightHalfParam t : ℝ) - 1 = t by
    change 2 * (((t : ℝ) + 1) / 2) - 1 = t
    ring] at hx
  simpa only [Path.extend_extends'] using hx

private theorem injective_parts_of_injective_trans (p : Path a b) (q : Path b c)
    (h : Injective (p.trans q)) :
    Injective p ∧ Injective q ∧ range p ∩ range q = {b} := by
  refine ⟨?_, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro s t hst
    have hst' := h ((trans_apply_leftHalf p q s).trans
      (hst.trans (trans_apply_leftHalf p q t).symm))
    have he := congrArg Subtype.val hst'
    change (s : ℝ) / 2 = (t : ℝ) / 2 at he
    exact Subtype.ext (by linarith)
  · intro s t hst
    have hst' := h ((trans_apply_rightHalf p q s).trans
      (hst.trans (trans_apply_rightHalf p q t).symm))
    have he := congrArg Subtype.val hst'
    change ((s : ℝ) + 1) / 2 = ((t : ℝ) + 1) / 2 at he
    exact Subtype.ext (by linarith)
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have hst' := h ((trans_apply_leftHalf p q s).trans
      (ht.symm.trans (trans_apply_rightHalf p q t).symm))
    have he := congrArg Subtype.val hst'
    change (s : ℝ) / 2 = ((t : ℝ) + 1) / 2 at he
    have hs : s = 1 := by
      apply Subtype.ext
      change (s : ℝ) = 1
      linarith [s.property.2, t.property.1]
    simp only [hs, p.target, mem_singleton_iff]
  · rintro _ rfl
    exact ⟨p.target_mem_range, q.source_mem_range⟩

end PathTools

section SubpathBounds

variable {X : Type*} [MetricSpace X] {a b : X} (p : Path a b) (s t : unitInterval)

private theorem range_subpath_subset : range (p.subpath s t) ⊆ range p := by
  rw [Path.range_subpath]
  exact image_subset_range _ _

private theorem eVariationOn_subpath_le :
    eVariationOn (p.subpath s t) univ ≤ eVariationOn p univ := by
  rw [Path.eVariationOn_subpath]
  exact eVariationOn.mono _ (subset_univ _)

private theorem injective_subpath (hp : Injective p) (hst : s ≠ t) :
    Injective (p.subpath s t) :=
  hp.comp (Icc.convexComb_injective hst)

end SubpathBounds

/-- A prefix can be represented as a polygon with no more edges or length, and it remains
injective when the original path is injective and the prefix has positive duration. -/
theorem exists_polygonal_prefix (hp : IsGeodesicPolygonalPath I p n) (t : unitInterval) :
    ∃ k ≤ n, ∃ q : Path x (p t), IsGeodesicPolygonalPath I q k ∧ range q ⊆ range p ∧
      eVariationOn q univ ≤ eVariationOn p univ ∧ (Injective p → t ≠ 0 → Injective q) := by
  induction hp generalizing t with
  | refl =>
    refine ⟨0, le_rfl, Path.refl x, .refl x, subset_rfl, le_rfl, fun h _ ↦ ?_⟩
    exact (zero_ne_one (h (show Path.refl x 0 = Path.refl x 1 from rfl))).elim
  | @edge y p hp =>
    let q : Path x (p t) := (p.subpath 0 t).cast p.source.symm rfl
    have hq : (q : unitInterval → M) = p.subpath 0 t := Path.cast_coe _ _ _
    refine ⟨1, le_rfl, q, .edge ((hp.subpath 0 t).cast p.source.symm rfl), ?_, ?_, ?_⟩
    · rw [hq]
      exact range_subpath_subset p 0 t
    · rw [hq]
      exact eVariationOn_subpath_le p 0 t
    · rw [hq]
      exact fun hp ht ↦ injective_subpath p 0 t hp ht.symm
  | @snoc y z p q n hp hq ih =>
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let u : unitInterval := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
      have htu : t = leftHalfParam u := by
        apply Subtype.ext
        change (t : ℝ) = (2 * (t : ℝ)) / 2
        ring
      have he : (p.trans q) t = p u := by rw [htu, trans_apply_leftHalf]
      obtain ⟨k, hk, r, hr, hR, hL, hI⟩ := ih u
      let r' := r.cast rfl he
      have hr' : (r' : unitInterval → M) = r := Path.cast_coe _ _ _
      refine ⟨k, hk.trans (Nat.le_succ n), r', hr.cast rfl he, ?_, ?_, ?_⟩
      · rw [hr', Path.trans_range]
        exact hR.trans subset_union_left
      · rw [hr', Path.eVariationOn_trans]
        exact hL.trans le_self_add
      · intro hp' ht'
        rw [hr']
        apply hI (injective_parts_of_injective_trans p q hp').1
        intro h
        apply ht'
        rw [htu, h]
        apply Subtype.ext
        change (0 : ℝ) / 2 = 0
        exact zero_div _
    · let u : unitInterval := ⟨2 * (t : ℝ) - 1, ⟨by linarith [lt_of_not_ge ht],
        by linarith [t.property.2]⟩⟩
      have htu : t = rightHalfParam u := by
        apply Subtype.ext
        change (t : ℝ) = (2 * (t : ℝ) - 1 + 1) / 2
        ring
      have he : (p.trans q) t = q u := by rw [htu, trans_apply_rightHalf]
      let r := (q.subpath 0 u).cast q.source.symm he
      have hr : (r : unitInterval → M) = q.subpath 0 u := Path.cast_coe _ _ _
      have hR : range r ⊆ range q := hr ▸ range_subpath_subset q 0 u
      refine ⟨n + 1, le_rfl, p.trans r, hp.snoc ((hq.subpath 0 u).cast q.source.symm he),
        ?_, ?_, ?_⟩
      · rw [Path.trans_range, Path.trans_range]
        exact union_subset_union Subset.rfl hR
      · rw [Path.eVariationOn_trans, Path.eVariationOn_trans, hr]
        exact add_le_add le_rfl (eVariationOn_subpath_le q 0 u)
      · intro hp' _
        obtain ⟨hi₁, hi₂, his⟩ := injective_parts_of_injective_trans p q hp'
        have hu : (0 : unitInterval) ≠ u := fun h ↦ ht (by
          rw [htu, ← h]
          change (0 + 1 : ℝ) / 2 ≤ 1 / 2
          norm_num)
        refine Path.injective_trans hi₁ (hr ▸ injective_subpath q 0 u hi₂ hu) ?_
        refine Set.Subset.antisymm ((inter_subset_inter_right (range p) hR).trans_eq his) ?_
        rintro _ rfl
        exact ⟨p.target_mem_range, r.source_mem_range⟩

/-- Erasing the loops of a finite minimizing geodesic polygon between distinct
endpoints gives an injective polygon with the same endpoints. Its trace is contained
in the original trace, and neither its length nor its number of edges increases. -/
theorem exists_injective_of_ne (hp : IsGeodesicPolygonalPath I p n) (hxy : x ≠ y) :
    ∃ k ≤ n, ∃ q : Path x y, IsGeodesicPolygonalPath I q k ∧ Injective q ∧
      range q ⊆ range p ∧ eVariationOn q univ ≤ eVariationOn p univ := by
  induction hp with
  | refl => exact (hxy rfl).elim
  | @edge y p hp => exact ⟨1, le_rfl, p, .edge hp, hp.injective hxy, subset_rfl, le_rfl⟩
  | @snoc y z p q n hp hq ih =>
    have hpR : range p ⊆ range (p.trans q) := by
      rw [Path.trans_range]
      exact subset_union_left
    have hqR : range q ⊆ range (p.trans q) := by
      rw [Path.trans_range]
      exact subset_union_right
    have hpL : eVariationOn p univ ≤ eVariationOn (p.trans q) univ := by
      rw [Path.eVariationOn_trans]
      exact le_self_add
    have hqL : eVariationOn q univ ≤ eVariationOn (p.trans q) univ := by
      rw [Path.eVariationOn_trans]
      exact le_add_self
    by_cases hxy' : x = y
    · subst y
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), q, .edge hq, hq.injective hxy, hqR, hqL⟩
    obtain ⟨j, hj, P, hP, hPi, hPR, hPL⟩ := ih hxy'
    by_cases hyz : y = z
    · subst z
      exact ⟨j, hj.trans (Nat.le_succ n), P, hP, hPi, hPR.trans hpR, hPL.trans hpL⟩
    obtain ⟨u, ⟨t, htu⟩, hlast⟩ := q.exists_last_mem_of_isClosed
      (isCompact_range P.continuous).isClosed ⟨y, q.source_mem_range, P.target_mem_range⟩
    obtain ⟨k, hk, A, hA, hAR, hAL, hAi⟩ := hP.exists_polygonal_prefix t
    by_cases hu : u = 1
    · have hEnd : z = P t := by simpa only [hu, q.target] using htu.symm
      have ht : t ≠ 0 := fun h ↦ hxy (hEnd.trans (h ▸ P.source)).symm
      let S : Path x z := A.cast rfl hEnd
      have hS : (S : unitInterval → M) = A := Path.cast_coe _ _ _
      refine ⟨k, (hk.trans hj).trans (Nat.le_succ n), S, hA.cast rfl hEnd, ?_, ?_, ?_⟩
      · rw [hS]
        exact hAi hPi ht
      · rw [hS]
        exact hAR.trans (hPR.trans hpR)
      · rw [hS]
        exact hAL.trans (hPL.trans hpL)
    let B : Path (P t) z := (q.subpath u 1).cast htu q.target.symm
    have hB : IsMinimizingPolygonEdge I B := (hq.subpath u 1).cast htu q.target.symm
    have hBc : (B : unitInterval → M) = q.subpath u 1 := Path.cast_coe _ _ _
    have hBR : range B ⊆ range q := by
      rw [hBc]
      exact range_subpath_subset q u 1
    have hBL : eVariationOn B univ ≤ eVariationOn q univ := by
      rw [hBc]
      exact eVariationOn_subpath_le q u 1
    have hBi : Injective B := by
      rw [hBc]
      exact injective_subpath q u 1 (hq.injective hyz) hu
    by_cases ht : t = 0
    · have hs : x = P t := by rw [ht, P.source]
      let β : Path x z := B.cast hs rfl
      have hβ : (β : unitInterval → M) = B := Path.cast_coe _ _ _
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le n), β, .edge (hB.cast hs rfl), ?_, ?_, ?_⟩
      · rwa [hβ]
      · rw [hβ]
        exact hBR.trans hqR
      · rw [hβ]
        exact hBL.trans hqL
    have hmeet : range A ∩ range B = {P t} := by
      refine Set.Subset.antisymm ?_ (fun _ hz ↦ ?_)
      · intro w hw
        have hwB := hw.2
        rw [hBc, Path.range_subpath_of_le _ _ _ (show u ≤ (1 : unitInterval) from u.property.2)]
          at hwB
        obtain ⟨r, hr, rfl⟩ := hwB
        have hru : r = u := hr.1.eq_of_not_lt (fun h ↦ hlast r h (hAR hw.1)) |>.symm
        simp only [hru, ← htu, mem_singleton_iff]
      · rw [mem_singleton_iff] at hz
        subst hz
        exact ⟨A.target_mem_range, B.source_mem_range⟩
    refine ⟨k + 1, Nat.succ_le_succ (hk.trans hj), A.trans B, hA.snoc hB,
      Path.injective_trans (hAi hPi ht) hBi hmeet, ?_, ?_⟩
    · rw [Path.trans_range, Path.trans_range]
      exact union_subset_union (hAR.trans hPR) hBR
    · rw [Path.eVariationOn_trans, Path.eVariationOn_trans]
      exact add_le_add (hAL.trans hPL) hBL

/-- The native concatenation of a chain of minimizing edges is a geodesic polygon with
one edge for each member of the chain. -/
theorem of_concat {n : ℕ} (v : Fin (n + 1) → M)
    (p : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (hp : ∀ i, IsMinimizingPolygonEdge I (p i)) :
    IsGeodesicPolygonalPath I (Path.concat v p) n := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    exact .refl _
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih (v ∘ Fin.castSucc) (fun k ↦ p k.castSucc) fun k ↦ hp k.castSucc).snoc
      (hp (Fin.last n))

end IsGeodesicPolygonalPath

/-- A chain of minimizing geodesic edges with distinct first and last vertices has a simple
polygonal replacement of no greater edge count or total length, lying in the original trace.
The original chain may contain constant edges. -/
theorem exists_injective_minimizing_polygon_of_chain {n : ℕ} (v : Fin (n + 1) → M)
    (p : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (hp : ∀ i, IsMinimizingPolygonEdge I (p i)) (hne : v 0 ≠ v (Fin.last n)) :
    ∃ k ≤ n, ∃ q : Path (v 0) (v (Fin.last n)),
      IsGeodesicPolygonalPath I q k ∧ Injective q ∧ range q ⊆ range (Path.concat v p) ∧
      eVariationOn q univ ≤ ∑ i : Fin n, edist (v i.castSucc) (v i.succ) := by
  obtain ⟨k, hk, q, hq, hqi, hqR, hqL⟩ :=
    (IsGeodesicPolygonalPath.of_concat v p hp).exists_injective_of_ne hne
  refine ⟨k, hk, q, hq, hqi, hqR, hqL.trans_eq ?_⟩
  rw [Path.eVariationOn_concat]
  exact Finset.sum_congr rfl fun i _ ↦ (hp i).eVariationOn_eq_edist

end TauCeti.Manifold
