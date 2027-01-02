/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.HodgeVector
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Raw

/-!
# The Hodge polygon and the special Hodge vector

This file defines the Hodge polygon of a hypergeometric parameter pair and the special Hodge
vector at `t = 1` of a cyclotomic datum.  The Hodge polygon packages the Hodge numbers
`h^{p,w-p}` as finite slope data, with vertices `(∑_{p < k} h^{p,w-p}, ∑_{p < k} p h^{p,w-p})`
and endpoint `(d, w d / 2)` for pairs stable under negation.  The special Hodge vector at
`t = 1` records the expected Hodge numbers of the degenerate motive at `t = 1`: the middle Hodge
number is decreased by `1` in even weight, or the two middle Hodge numbers by `1` in odd weight.

## Main results

* `TauCeti.Hypergeometric.Parameters.hodgePolygon`, with `hodgePolygon_slopeMultiset`,
  `count_slopeMultiset_hodgePolygon`, `hodgePolygon_heights_vertex`, `hodgePolygon_heights_degree`,
  `hodgePolygon_heights_degree_of_neg_eq`, `isConvexSeq_heights_hodgePolygon` and
  `hodgePolygon_vadd`.
* `TauCeti.Hypergeometric.Parameters.specialHodgeVector` and its cyclotomic counterpart, with
  `specialHodgeVector_def`, `length_specialHodgeVector`, `getElem_specialHodgeVector`,
  `sum_specialHodgeVector` and `specialHodgeVector_of_degree_eq_zero`; for cyclotomic data also
  `hodgePolygon_def`, `hodgePolygon_length` and `hodgePolygon_heights_degree`.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §2 (the Hodge numbers) and §9, p. 9 (the special Hodge vector at `t = 1`).
* C. F. Doran, T. L. Kelly, A. Salerno, S. Sperber, J. Voight and M. Whitcher, *Zeta functions
  of hypergeometric motives*.
-/

public section

open scoped BigOperators

namespace TauCeti.Hypergeometric

namespace Parameters

/-! ### The Hodge polygon -/

/-- The Hodge lengths: slope `p` has length `h^{p,w-p}`. -/
private noncomputable def hodgeLengths (P : Parameters) : ℝ →₀ ℕ := by
  classical
  exact ∑ p ∈ Finset.range (P.weight + 1), Finsupp.single (p : ℝ) (P.hodgeNumber p)

/-- The compressed Hodge polygon before expansion. -/
private noncomputable def hodgeCompressed (P : Parameters) : FiniteCompressedSlopeData ℝ where
  start := 0
  initialHeight := 0
  lengths := hodgeLengths P

/-- **The Hodge polygon** of a parameter pair: the unit-slope presentation with slopes `p`
occurring `h^{p,w-p}` times, anchored at `(0, 0)`. -/
noncomputable def hodgePolygon (P : Parameters) : FiniteSlopeData ℝ :=
  (⟨0, 0, ∑ p ∈ Finset.range (P.weight + 1),
    Finsupp.single (p : ℝ) (P.hodgeNumber p)⟩ : FiniteCompressedSlopeData ℝ).expand

private theorem hodgePolygon_eq_expand (P : Parameters) :
    P.hodgePolygon = (hodgeCompressed P).expand := rfl

@[simp]
theorem hodgePolygon_start (P : Parameters) : P.hodgePolygon.start = 0 := by
  rw [hodgePolygon, FiniteCompressedSlopeData.expand_start]

@[simp]
theorem hodgePolygon_initialHeight (P : Parameters) : P.hodgePolygon.initialHeight = 0 := by
  rw [hodgePolygon, FiniteCompressedSlopeData.expand_initialHeight]

private theorem hodgeLengths_apply (P : Parameters) (p : ℕ) :
    hodgeLengths P (p : ℝ) = P.hodgeNumber p := by
  classical
  rw [hodgeLengths]
  -- Evaluate the `Finsupp` sum through the evaluation add-monoid homomorphism.
  change (FunLike.evalAddMonoidHom (ℝ →₀ ℕ) (p : ℝ))
    (∑ q ∈ Finset.range (P.weight + 1), Finsupp.single (q : ℝ) (P.hodgeNumber q)) = _
  rw [map_sum]
  simp only [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hne : (p : ℝ) ≠ (q : ℝ) := by exact_mod_cast Ne.symm hqp
    simp [hne]
  · intro hpnot
    have hlt : P.weight < p := by
      by_contra hle
      exact hpnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hle)))
    simp [P.hodgeNumber_eq_zero_of_weight_lt hlt]

/-- The Hodge polygon has length the degree `d`. -/
@[simp]
theorem hodgePolygon_length (P : Parameters) : P.hodgePolygon.length = P.degree := by
  rw [hodgePolygon, FiniteCompressedSlopeData.expand_length]
  dsimp only
  have h := Finsupp.sum_finsetSum_index (s := Finset.range (P.weight + 1))
    (g := fun p : ℕ => Finsupp.single (p : ℝ) (P.hodgeNumber p))
    (h := fun (_ : ℝ) (n : ℕ) => n) (by simp) (by simp)
  calc ((∑ p ∈ Finset.range (P.weight + 1),
        Finsupp.single (p : ℝ) (P.hodgeNumber p)).sum fun (_ : ℝ) (n : ℕ) => n)
      = ∑ p ∈ Finset.range (P.weight + 1),
          (Finsupp.single (p : ℝ) (P.hodgeNumber p)).sum (fun (_ : ℝ) (n : ℕ) => n) := h.symm
    _ = ∑ p ∈ Finset.range (P.weight + 1), P.hodgeNumber p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Finsupp.sum_single_index (h := fun (_ : ℝ) (n : ℕ) => n) (by simp)
    _ = P.degree := P.sum_range_hodgeNumber

/-- The slope multiset of the Hodge polygon is `h^{p,w-p}` copies of each slope `p`. -/
theorem hodgePolygon_slopeMultiset (P : Parameters) :
    P.hodgePolygon.slopeMultiset =
      ∑ p ∈ Finset.range (P.weight + 1), Multiset.replicate (P.hodgeNumber p) (p : ℝ) := by
  rw [hodgePolygon, FiniteCompressedSlopeData.slopeMultiset_expand, Finsupp.toMultiset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton]

/-- For every `p`, the slope `p` occurs `h_p` times in the Hodge polygon. -/
theorem count_slopeMultiset_hodgePolygon (P : Parameters) (p : ℕ) :
    P.hodgePolygon.slopeMultiset.count (p : ℝ) = P.hodgeNumber p := by
  rw [hodgePolygon_slopeMultiset]
  change (Multiset.countAddMonoidHom (p : ℝ))
    (∑ q ∈ Finset.range (P.weight + 1),
      Multiset.replicate (P.hodgeNumber q) (q : ℝ)) = P.hodgeNumber p
  rw [map_sum]
  simp only [Multiset.coe_countAddMonoidHom, Multiset.count_replicate]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hne : (q : ℝ) ≠ (p : ℝ) := by exact_mod_cast hqp
    simp [hne]
  · intro hpnot
    have hlt : P.weight < p := by
      by_contra hle
      exact hpnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hle)))
    simp [P.hodgeNumber_eq_zero_of_weight_lt hlt]

/-- The Hodge polygon is convex. -/
theorem isConvexSeq_heights_hodgePolygon (P : Parameters) :
    IsConvexSeq P.hodgePolygon.heights :=
  P.hodgePolygon.isConvexSeq_heights

/-- The Hodge polygon is finite exactly on `[0, d]`. -/
theorem hodgePolygon_heights_ne_top_iff (P : Parameters) (n : ℕ) :
    P.hodgePolygon.heights n ≠ ⊤ ↔ n ≤ P.degree := by
  rw [FiniteSlopeData.heights_ne_top_iff, hodgePolygon_start, hodgePolygon_length]
  omega

/-- The Hodge polygon is `⊤` exactly beyond the degree. -/
theorem hodgePolygon_heights_eq_top_iff (P : Parameters) (n : ℕ) :
    P.hodgePolygon.heights n = ⊤ ↔ P.degree < n := by
  rw [← not_iff_not, ← ne_eq, hodgePolygon_heights_ne_top_iff]
  omega

private theorem prefixSum_list_get {l : List ℝ} {m : ℕ} (hm : m ≤ l.length) :
    prefixSum m l.get = (l.take m).sum := by
  rw [prefixSum_eq_sum_range_dite]
  have hlen : (l.take m).length = m := by
    simp [List.length_take, Nat.min_eq_left hm]
  let f : ℕ → ℝ := fun i => if h : i < l.length then l.get ⟨i, h⟩ else 0
  change ∑ i ∈ Finset.range m, f i = _
  rw [← Fin.sum_univ_eq_sum_range f m]
  have htake_sum : (l.take m).sum =
      ∑ i : Fin m, (l.take m).get ⟨i, by rw [hlen]; exact i.isLt⟩ := by
    let g : Fin m → ℝ := fun i => (l.take m).get ⟨i, by rw [hlen]; exact i.isLt⟩
    have hof : List.ofFn g = l.take m := by
      apply List.ext_getElem (by simp [hlen])
      intro i h₁ h₂
      simp only [List.getElem_ofFn]
      simp [g, List.get_eq_getElem]
    have h := congrArg List.sum hof
    rw [List.sum_ofFn] at h
    exact h.symm
  rw [htake_sum]
  calc ∑ i : Fin m, f i
      = ∑ i : Fin m, l.get ⟨i, i.isLt.trans_le hm⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f, dite_eq_left (i.isLt.trans_le hm)]
    _ = ∑ i : Fin m, (l.take m).get ⟨i, by rw [hlen]; exact i.isLt⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (List.getElem_take (xs := l) (j := m) (i := (i : ℕ))
          (h := by rw [hlen]; exact i.isLt)).symm

private theorem raw_heights_take (d : RawFiniteSlopeData ℝ) (k : ℕ) :
    d.heights (d.start + ((d.segments.take k).map fun s ↦ (s.2 : ℕ)).sum) =
      ((d.initialHeight + ((d.segments.take k).map fun s ↦ (s.2 : ℕ) • s.1).sum : ℝ) :
        WithTop ℝ) := by
  set m := ((d.segments.take k).map fun s ↦ (s.2 : ℕ)).sum
  set L : List (List ℝ) := d.segments.map fun s ↦ List.replicate (s.2 : ℕ) s.1
  have hflat : d.unitSlopes = L.flatten := by
    rw [RawFiniteSlopeData.unitSlopes_eq_flatMap, List.flatMap_def]
  have hm : m = ((L.map List.length).take k).sum := by
    simp only [m, L, List.map_map, Function.comp_def, List.length_replicate]
    rw [List.map_take]
  have htake : d.unitSlopes.take m = (L.take k).flatten := by
    rw [hflat, hm]
    exact List.take_sum_flatten L k
  have hmle : m ≤ d.unitSlopes.length := by
    have hsum := List.sum_append (l₁ := (L.map List.length).take k)
      (l₂ := (L.map List.length).drop k)
    rw [List.take_append_drop] at hsum
    rw [hflat, List.length_flatten, hm, hsum]
    exact Nat.le_add_right _ _
  have hLtake : L.take k =
      (d.segments.take k).map (fun s ↦ List.replicate (s.2 : ℕ) s.1) := by
    simp [L, List.map_take]
  have hsum : (d.unitSlopes.take m).sum =
      ((d.segments.take k).map fun s ↦ (s.2 : ℕ) • s.1).sum := by
    rw [htake, hLtake, List.sum_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun (s : ℝ × ℕ+) _ ↦ List.sum_replicate (s.2 : ℕ) s.1
  have hprefix : prefixSum m d.unitSlopes.get = (d.unitSlopes.take m).sum :=
    prefixSum_list_get hmle
  rw [RawFiniteSlopeData.heights_def]
  have hcond : d.start ≤ d.start + m ∧ d.start + m ≤ d.start + d.unitSlopes.length :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left hmle _⟩
  simp only [hcond, and_self, ite_true, Nat.add_sub_cancel_left, hprefix, hsum]

private theorem sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {f : ℕ → M} {k n : ℕ}
    (hn : n ≤ k) (hzero : ∀ p, n ≤ p → p < k → f p = 0) :
    ∑ p ∈ Finset.range k, f p = ∑ p ∈ Finset.range n, f p := by
  symm
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro p hp hpn
  exact hzero p (by
    by_contra hlt
    exact hpn (Finset.mem_range.mpr (not_le.mp hlt))) (Finset.mem_range.mp hp)

private theorem hodgeLengths_support (P : Parameters) (hd : 0 < P.degree) :
    (hodgeLengths P).support =
      (Finset.range (P.weight + 1)).image (fun p : ℕ => (p : ℝ)) := by
  ext x
  simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx
    by_contra h
    apply hx
    rw [hodgeLengths]
    -- Evaluate the `Finsupp` sum through the evaluation add-monoid homomorphism.
    change (FunLike.evalAddMonoidHom (ℝ →₀ ℕ) x)
      (∑ q ∈ Finset.range (P.weight + 1), Finsupp.single (q : ℝ) (P.hodgeNumber q)) = 0
    rw [map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hxp : x ≠ (p : ℝ) := fun hxp => h ⟨p, Finset.mem_range.mp hp, hxp.symm⟩
    simp [hxp]
  · rintro ⟨p, hp, rfl⟩
    rw [hodgeLengths_apply P p]
    exact ((P.hodgeNumber_pos_iff hd).mpr (Nat.lt_succ_iff.mp hp)).ne'

private theorem hodgeCompressed_segmentCount (P : Parameters) (hd : 0 < P.degree) :
    (hodgeCompressed P).segmentCount = P.weight + 1 := by
  rw [FiniteCompressedSlopeData.segmentCount_def]
  change (hodgeLengths P).support.card = P.weight + 1
  rw [hodgeLengths_support P hd, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

private noncomputable def hodgeSegment (P : Parameters) (hd : 0 < P.degree)
    (i : Fin (hodgeCompressed P).segmentCount) : ℝ × ℕ+ :=
  (((i : ℕ) : ℝ), ⟨P.hodgeNumber i, (P.hodgeNumber_pos_iff hd).mpr
    (by have hsc := hodgeCompressed_segmentCount P hd; have := i.isLt; omega)⟩)

private theorem hodgeCompressed_toRaw_segments (P : Parameters) (hd : 0 < P.degree) :
    (hodgeCompressed P).toRaw.segments = List.ofFn (hodgeSegment P hd) := by
  have hsupp := hodgeLengths_support P hd
  have hsegSlope : ∀ i : Fin (hodgeCompressed P).segmentCount,
      (hodgeCompressed P).segmentSlope i = ((i : ℕ) : ℝ) := by
    have hfs : ∀ i : Fin (hodgeCompressed P).segmentCount,
        (((i : ℕ) : ℝ)) ∈ (hodgeLengths P).support := by
      intro i
      rw [hsupp]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by
        have hsc := hodgeCompressed_segmentCount P hd
        have := i.isLt; omega), rfl⟩
    have hmono : StrictMono (fun i : Fin (hodgeCompressed P).segmentCount => (((i : ℕ) : ℝ))) :=
      fun a b hab => Nat.cast_lt.mpr hab
    have huniq := Finset.orderEmbOfFin_unique (s := (hodgeLengths P).support)
      (h := (hodgeCompressed P).segmentCount_def.symm)
      (f := fun i : Fin (hodgeCompressed P).segmentCount => (((i : ℕ) : ℝ))) hfs hmono
    intro i
    rw [FiniteCompressedSlopeData.segmentSlope_def]
    exact (congrFun huniq i).symm
  rw [FiniteCompressedSlopeData.toRaw_segments]
  congr 1
  funext i
  apply Prod.ext
  · exact hsegSlope i
  · rw [← PNat.coe_inj]
    simp only [hodgeSegment]
    rw [FiniteCompressedSlopeData.coe_segmentLength, hsegSlope i]
    exact hodgeLengths_apply P i

private theorem hodgePolygon_raw_take_len (P : Parameters) (hd : 0 < P.degree) (k : ℕ) :
    (((hodgeCompressed P).toRaw.segments.take k).map fun s => (s.2 : ℕ)).sum =
      ∑ p ∈ Finset.range k, P.hodgeNumber p := by
  have htake : (((hodgeCompressed P).toRaw.segments.take k).map fun s => (s.2 : ℕ)).sum =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (hodgeCompressed P).segmentCount => (j : ℕ) < k),
        P.hodgeNumber j := by
    rw [hodgeCompressed_toRaw_segments P hd, List.map_take, List.map_ofFn]
    exact List.sum_take_ofFn _ k
  have hfilter : (Finset.range (hodgeCompressed P).segmentCount).filter (· < k) =
      Finset.range (min k (hodgeCompressed P).segmentCount) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [htake, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun p => if p < k then P.hodgeNumber p else 0)
      (hodgeCompressed P).segmentCount,
    ← Finset.sum_filter, hfilter]
  refine (sum_range_eq_of_zero (min_le_left k (hodgeCompressed P).segmentCount) ?_).symm
  intro p hp hpk
  have hgc : (hodgeCompressed P).segmentCount ≤ p := by
    by_contra h
    exact (not_lt_of_ge hp) (lt_min hpk (not_le.mp h))
  rw [hodgeCompressed_segmentCount P hd] at hgc
  exact P.hodgeNumber_eq_zero_of_weight_lt (by omega)

private theorem hodgePolygon_raw_take_slope (P : Parameters) (hd : 0 < P.degree) (k : ℕ) :
    (((hodgeCompressed P).toRaw.segments.take k).map fun s => (s.2 : ℕ) • s.1).sum =
      ∑ p ∈ Finset.range k, (p : ℝ) * (P.hodgeNumber p : ℝ) := by
  have htake :
      (((hodgeCompressed P).toRaw.segments.take k).map fun s => (s.2 : ℕ) • s.1).sum =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (hodgeCompressed P).segmentCount => (j : ℕ) < k),
        (P.hodgeNumber j : ℝ) * (j : ℝ) := by
    rw [hodgeCompressed_toRaw_segments P hd, List.map_take, List.map_ofFn]
    have hcomp : (fun s : ℝ × ℕ+ => (s.2 : ℕ) • s.1) ∘ (hodgeSegment P hd) =
        fun j : Fin (hodgeCompressed P).segmentCount => (P.hodgeNumber j : ℝ) * (j : ℝ) := by
      funext j
      simp [hodgeSegment, nsmul_eq_mul]
    rw [hcomp]
    exact List.sum_take_ofFn _ k
  have hfilter : (Finset.range (hodgeCompressed P).segmentCount).filter (· < k) =
      Finset.range (min k (hodgeCompressed P).segmentCount) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [htake, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range
      (fun p => if p < k then (P.hodgeNumber p : ℝ) * (p : ℝ) else 0)
      (hodgeCompressed P).segmentCount,
    ← Finset.sum_filter, hfilter]
  have h1 := (sum_range_eq_of_zero (f := fun p => (P.hodgeNumber p : ℝ) * (p : ℝ))
    (min_le_left k (hodgeCompressed P).segmentCount) ?_).symm
  · rw [h1]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · intro p hp hpk
    have hgc : (hodgeCompressed P).segmentCount ≤ p := by
      by_contra h
      exact (not_lt_of_ge hp) (lt_min hpk (not_le.mp h))
    rw [hodgeCompressed_segmentCount P hd] at hgc
    have hzero : P.hodgeNumber p = 0 := P.hodgeNumber_eq_zero_of_weight_lt (by omega)
    simp [hzero]

private theorem hodgePolygon_heights_vertex_aux (P : Parameters) (k : ℕ) :
    P.hodgePolygon.heights (∑ p ∈ Finset.range k, P.hodgeNumber p) =
      ((∑ p ∈ Finset.range k, (p : ℝ) * (P.hodgeNumber p : ℝ) : ℝ) : WithTop ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos P.degree with hd0 | hd
  · have h0 : ∑ p ∈ Finset.range k, P.hodgeNumber p = P.hodgePolygon.start := by
      rw [hodgePolygon_start]
      simp [P.hodgeNumber_of_degree_eq_zero hd0]
    rw [h0, P.hodgePolygon.heights_start, hodgePolygon_initialHeight]
    simp [P.hodgeNumber_of_degree_eq_zero hd0]
  let c := hodgeCompressed P
  let d := c.toRaw
  have hheight : d.heights = P.hodgePolygon.heights := by
    rw [← RawFiniteSlopeData.heights_normalize (d := d),
      FiniteCompressedSlopeData.normalize_toRaw, FiniteCompressedSlopeData.heights_def,
      hodgePolygon_eq_expand]
  have hlen_eq := hodgePolygon_raw_take_len P hd k
  have hslope_eq := hodgePolygon_raw_take_slope P hd k
  have hdstart : d.start = 0 := by simp [d, c, hodgeCompressed]
  have hdinit : d.initialHeight = 0 := by simp [d, c, hodgeCompressed]
  have htake := raw_heights_take d k
  rw [hheight, hdstart, zero_add, hlen_eq, hslope_eq, hdinit, zero_add] at htake
  exact htake

/-- **Vertex formula for the Hodge polygon.**  At abscissa `∑_{p < k} h_p`, the height is
`∑_{p < k} p h_p`, for every `k`.  This is the vertex formula of the Hodge polygon, and the
`k = w + 1` case gives its endpoint. -/
theorem hodgePolygon_heights_vertex (P : Parameters) (k : ℕ) :
    P.hodgePolygon.heights (∑ p ∈ Finset.range k, P.hodgeNumber p) =
      ((∑ p ∈ Finset.range k, (p : ℝ) * (P.hodgeNumber p : ℝ) : ℝ) : WithTop ℝ) :=
  hodgePolygon_heights_vertex_aux P k

/-- **Endpoint of the Hodge polygon.**  The height at the degree is `∑ p h_p`. -/
theorem hodgePolygon_heights_degree (P : Parameters) :
    P.hodgePolygon.heights P.degree =
      ((∑ p ∈ Finset.range (P.weight + 1), (p : ℝ) * (P.hodgeNumber p : ℝ) : ℝ) :
        WithTop ℝ) := by
  rw [← P.sum_range_hodgeNumber]
  exact P.hodgePolygon_heights_vertex (P.weight + 1)

private theorem sum_hodgeNumber_mul_of_neg_eq (P : Parameters) (hneg : -P = P) :
    ∑ p ∈ Finset.range (P.weight + 1), (p : ℝ) * (P.hodgeNumber p : ℝ) =
      (P.weight : ℝ) * (P.degree : ℝ) / 2 := by
  let S : ℝ := ∑ p ∈ Finset.range (P.weight + 1), (p : ℝ) * (P.hodgeNumber p : ℝ)
  have hreflect :
      ∑ p ∈ Finset.range (P.weight + 1),
        ((P.weight - p : ℕ) : ℝ) * (P.hodgeNumber (P.weight - p) : ℝ) = S := by
    have h := Finset.sum_range_reflect
      (fun p : ℕ => (p : ℝ) * (P.hodgeNumber p : ℝ)) (P.weight + 1)
    simpa only [Nat.add_sub_cancel] using h
  have hrefl :
      ∑ p ∈ Finset.range (P.weight + 1),
        ((P.weight - p : ℕ) : ℝ) * (P.hodgeNumber p : ℝ) = S := by
    rw [← hreflect]
    exact Finset.sum_congr rfl fun p hp => by
      have hpw : p ≤ P.weight := by simpa using Finset.mem_range.mp hp
      rw [P.hodgeNumber_symm hneg hpw]
  have hdouble : S + S = ∑ p ∈ Finset.range (P.weight + 1),
      ((p : ℝ) + ((P.weight - p : ℕ) : ℝ)) * (P.hodgeNumber p : ℝ) := by
    have hsum : S + S = (∑ p ∈ Finset.range (P.weight + 1),
          (p : ℝ) * (P.hodgeNumber p : ℝ)) +
        ∑ p ∈ Finset.range (P.weight + 1),
          ((P.weight - p : ℕ) : ℝ) * (P.hodgeNumber p : ℝ) := by
      rw [hrefl]
    rw [hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hw : ∀ p ∈ Finset.range (P.weight + 1),
      ((p : ℝ) + ((P.weight - p : ℕ) : ℝ)) = (P.weight : ℝ) := by
    intro p hp
    have hpw : p ≤ P.weight := by simpa using Finset.mem_range.mp hp
    rw [Nat.cast_sub hpw]
    ring
  have h2S : (2 : ℝ) * S = (P.weight : ℝ) * (P.degree : ℝ) := by
    calc (2 : ℝ) * S = S + S := by ring
      _ = ∑ p ∈ Finset.range (P.weight + 1),
          ((p : ℝ) + ((P.weight - p : ℕ) : ℝ)) * (P.hodgeNumber p : ℝ) := hdouble
      _ = ∑ p ∈ Finset.range (P.weight + 1), (P.weight : ℝ) * (P.hodgeNumber p : ℝ) := by
          exact Finset.sum_congr rfl fun p hp => by rw [hw p hp]
      _ = (P.weight : ℝ) * ∑ p ∈ Finset.range (P.weight + 1), (P.hodgeNumber p : ℝ) := by
          rw [Finset.mul_sum]
      _ = (P.weight : ℝ) * (P.degree : ℝ) := by
          congr 1
          rw [← Nat.cast_sum, P.sum_range_hodgeNumber]
  linarith

/-- **Endpoint of the Hodge polygon for a negation-stable pair.**  If `-P = P` (Hodge
symmetry), the height at the degree is `w d / 2`.  The hypothesis is needed: for
`α = (1/12, 1/12, 1/4)`, `β = (1/6, 1/6, 1/3)` the Hodge vector is `(2, 1)`, so the height is
`1`, while `w d / 2 = 3 / 2`. -/
theorem hodgePolygon_heights_degree_of_neg_eq (P : Parameters) (hneg : -P = P) :
    P.hodgePolygon.heights P.degree =
      (((P.weight : ℝ) * (P.degree : ℝ) / 2 : ℝ) : WithTop ℝ) := by
  rw [hodgePolygon_heights_degree, sum_hodgeNumber_mul_of_neg_eq P hneg]

/-- Shifting a pair does not change its Hodge polygon. -/
@[simp]
theorem hodgePolygon_vadd (P : Parameters) (μ : AddCircle (1 : ℚ)) :
    (μ +ᵥ P).hodgePolygon = P.hodgePolygon := by
  refine FiniteSlopeData.eq_of_slopeMultiset_eq ?_ ?_ ?_
  · simp
  · simp
  · rw [hodgePolygon_slopeMultiset, hodgePolygon_slopeMultiset]
    simp

/-! ### The special Hodge vector at `t = 1` -/

/-- The `p`-th entry of the special Hodge vector: the middle Hodge number is decreased by `1`
in even weight, and the two middle Hodge numbers are decreased by `1` in odd weight. -/
private noncomputable def specialHodgeNumber (P : Parameters) (p : ℕ) : ℕ :=
  if Even P.weight then
    if p = P.weight / 2 then P.hodgeNumber p - 1 else P.hodgeNumber p
  else
    if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then P.hodgeNumber p - 1
    else P.hodgeNumber p

private theorem sum_range_ite_or_two {n a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ Finset.range n) (hb : b ∈ Finset.range n) :
    ∑ p ∈ Finset.range n, (if p = a ∨ p = b then (1 : ℕ) else 0) = 2 := by
  have hsplit : ∀ p, (if p = a ∨ p = b then (1 : ℕ) else 0) =
      (if p = a then 1 else 0) + (if p = b then 1 else 0) := by
    intro p
    by_cases h1 : p = a
    · subst h1
      simp [hab]
    · by_cases h2 : p = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [ha, hb]

private theorem sum_range_specialHodgeNumber_of_even (P : Parameters) (he : Even P.weight) :
    ∑ p ∈ Finset.range (P.weight + 1), P.specialHodgeNumber p = P.degree - 1 := by
  rcases Nat.eq_zero_or_pos P.degree with hd0 | hd
  · have hw0 : P.weight = 0 := P.weight_of_degree_eq_zero hd0
    have h0 : ∀ p, P.hodgeNumber p = 0 := fun p => P.hodgeNumber_of_degree_eq_zero hd0 p
    simp [specialHodgeNumber, hw0, h0, hd0]
  · have hterm : ∀ p, P.specialHodgeNumber p =
        P.hodgeNumber p - if p = P.weight / 2 then 1 else 0 := by
      intro p
      by_cases hp : p = P.weight / 2
      · simp [specialHodgeNumber, he, hp]
      · simp [specialHodgeNumber, he, hp]
    calc ∑ p ∈ Finset.range (P.weight + 1), P.specialHodgeNumber p
        = ∑ p ∈ Finset.range (P.weight + 1),
            (P.hodgeNumber p - if p = P.weight / 2 then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => hterm p
      _ = ∑ p ∈ Finset.range (P.weight + 1), P.hodgeNumber p -
            ∑ p ∈ Finset.range (P.weight + 1),
              (if p = P.weight / 2 then 1 else 0) := by
          refine Finset.sum_tsub_distrib (Finset.range (P.weight + 1)) ?_
          intro p hp
          by_cases hpm : p = P.weight / 2
          · subst hpm
            simp only [ite_true]
            have hle : P.weight / 2 ≤ P.weight := Nat.div_le_self _ _
            have := (P.hodgeNumber_pos_iff hd).mpr hle
            omega
          · simp only [hpm, ite_false]
            exact Nat.zero_le _
      _ = P.degree - 1 := by
          rw [P.sum_range_hodgeNumber, Finset.sum_ite_eq']
          have hmem : P.weight / 2 ∈ Finset.range (P.weight + 1) :=
            Finset.mem_range.mpr (by omega)
          simp [hmem]

private theorem sum_range_specialHodgeNumber_of_odd (P : Parameters) (ho : Odd P.weight) :
    ∑ p ∈ Finset.range (P.weight + 1), P.specialHodgeNumber p = P.degree - 2 := by
  have hw1 : 1 ≤ P.weight := by
    rcases Nat.eq_zero_or_pos P.weight with h | h
    · exact absurd (by simp [h]) (Nat.not_even_iff_odd.mpr ho)
    · exact h
  have hd : 0 < P.degree := by
    rcases Nat.eq_zero_or_pos P.degree with h | h
    · exfalso
      have hw0 : P.weight = 0 := P.weight_of_degree_eq_zero h
      exact (Nat.not_even_iff_odd.mpr ho) (by simp [hw0])
    · exact h
  have ho' : ¬ Even P.weight := Nat.not_even_iff_odd.mpr ho
  have hterm : ∀ p, P.specialHodgeNumber p =
      P.hodgeNumber p - if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then 1 else 0 := by
    intro p
    by_cases hp : p = P.weight / 2 ∨ p = P.weight / 2 + 1
    · simp [specialHodgeNumber, ho', hp]
    · simp [specialHodgeNumber, ho', hp]
  calc ∑ p ∈ Finset.range (P.weight + 1), P.specialHodgeNumber p
      = ∑ p ∈ Finset.range (P.weight + 1),
          (P.hodgeNumber p - if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then 1 else 0) :=
        Finset.sum_congr rfl fun p _ => hterm p
    _ = ∑ p ∈ Finset.range (P.weight + 1), P.hodgeNumber p -
          ∑ p ∈ Finset.range (P.weight + 1),
            (if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then 1 else 0) := by
        refine Finset.sum_tsub_distrib (Finset.range (P.weight + 1)) ?_
        intro p hp
        by_cases hpm : p = P.weight / 2 ∨ p = P.weight / 2 + 1
        · simp only [hpm, ite_true]
          rcases hpm with rfl | rfl
          · have hle : P.weight / 2 ≤ P.weight := Nat.div_le_self _ _
            have := (P.hodgeNumber_pos_iff hd).mpr hle
            omega
          · have hle : P.weight / 2 + 1 ≤ P.weight := by omega
            have := (P.hodgeNumber_pos_iff hd).mpr hle
            omega
        · simp only [hpm, ite_false]
          exact Nat.zero_le _
    _ = P.degree - 2 := by
        rw [P.sum_range_hodgeNumber]
        have hm1 : P.weight / 2 ∈ Finset.range (P.weight + 1) :=
          Finset.mem_range.mpr (by omega)
        have hm2 : P.weight / 2 + 1 ∈ Finset.range (P.weight + 1) :=
          Finset.mem_range.mpr (by omega)
        have hne : P.weight / 2 ≠ P.weight / 2 + 1 := by omega
        rw [sum_range_ite_or_two hne hm1 hm2]

/-- **The special Hodge vector at `t = 1`** (Roberts–Rodriguez-Villegas §9, p. 9): decrease the
middle Hodge number by `1` in even weight, or the two middle Hodge numbers by `1` in odd weight.
For the empty pair the vector is `(0)`. -/
noncomputable def specialHodgeVector (P : Parameters) : List ℕ :=
  List.ofFn fun i : Fin (P.weight + 1) =>
    if Even P.weight then
      if i = P.weight / 2 then P.hodgeNumber i - 1 else P.hodgeNumber i
    else
      if i = P.weight / 2 ∨ i = P.weight / 2 + 1 then P.hodgeNumber i - 1
      else P.hodgeNumber i

private theorem specialHodgeVector_eq_ofFn_specialHodgeNumber (P : Parameters) :
    P.specialHodgeVector = List.ofFn fun i : Fin (P.weight + 1) => P.specialHodgeNumber i :=
  rfl

/-- The defining formula of the special Hodge vector. -/
theorem specialHodgeVector_def (P : Parameters) :
    P.specialHodgeVector = List.ofFn fun i : Fin (P.weight + 1) =>
      if Even P.weight then
        if i = P.weight / 2 then P.hodgeNumber i - 1 else P.hodgeNumber i
      else
        if i = P.weight / 2 ∨ i = P.weight / 2 + 1 then P.hodgeNumber i - 1
        else P.hodgeNumber i := by
  simp [specialHodgeVector]

/-- The special Hodge vector has length `w + 1`. -/
@[simp]
theorem length_specialHodgeVector (P : Parameters) :
    P.specialHodgeVector.length = P.weight + 1 := by
  simp [specialHodgeVector]

/-- The `p`-th entry of the special Hodge vector, in the defining case split. -/
@[simp]
private theorem getElem_specialHodgeVector_aux (P : Parameters) {p : ℕ}
    (hp : p < P.specialHodgeVector.length) :
    P.specialHodgeVector[p] =
      if Even P.weight then
        if p = P.weight / 2 then P.hodgeNumber p - 1 else P.hodgeNumber p
      else
        if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then P.hodgeNumber p - 1
        else P.hodgeNumber p := by
  have hp' : p < (List.ofFn fun i : Fin (P.weight + 1) => P.specialHodgeNumber i).length := by
    simpa [specialHodgeVector_eq_ofFn_specialHodgeNumber] using hp
  calc P.specialHodgeVector[p]
      = (List.ofFn fun i : Fin (P.weight + 1) => P.specialHodgeNumber i)[p]'hp' := rfl
    _ = P.specialHodgeNumber p := by
        rw [List.getElem_ofFn]
    _ = _ := by simp [specialHodgeNumber]

theorem getElem_specialHodgeVector (P : Parameters) {p : ℕ}
    (hp : p < P.specialHodgeVector.length) :
    P.specialHodgeVector[p] =
      if Even P.weight then
        if p = P.weight / 2 then P.hodgeNumber p - 1 else P.hodgeNumber p
      else
        if p = P.weight / 2 ∨ p = P.weight / 2 + 1 then P.hodgeNumber p - 1
        else P.hodgeNumber p :=
  getElem_specialHodgeVector_aux P hp

/-- The special Hodge vector of a pair of degree `0` is `(0)`. -/
private theorem specialHodgeVector_of_degree_eq_zero_aux (P : Parameters) (hd : P.degree = 0) :
    P.specialHodgeVector = [0] := by
  have hw0 : P.weight = 0 := P.weight_of_degree_eq_zero hd
  have h0 : ∀ p, P.hodgeNumber p = 0 := fun p => P.hodgeNumber_of_degree_eq_zero hd p
  rw [specialHodgeVector_eq_ofFn_specialHodgeNumber, hw0]
  simp [specialHodgeNumber, hw0, h0]

theorem specialHodgeVector_of_degree_eq_zero (P : Parameters) (hd : P.degree = 0) :
    P.specialHodgeVector = [0] :=
  specialHodgeVector_of_degree_eq_zero_aux P hd

/-- **The special Hodge-vector formula.**  The sum of the special Hodge vector is `d - 1` in even
weight and `d - 2` in odd weight; for the empty pair both values are `0`. -/
private theorem sum_specialHodgeVector_aux (P : Parameters) :
    P.specialHodgeVector.sum = if Even P.weight then P.degree - 1 else P.degree - 2 := by
  rw [specialHodgeVector_eq_ofFn_specialHodgeNumber, List.sum_ofFn,
    Fin.sum_univ_eq_sum_range]
  split_ifs with he
  · exact sum_range_specialHodgeNumber_of_even P he
  · exact sum_range_specialHodgeNumber_of_odd P (Nat.not_even_iff_odd.mp he)

theorem sum_specialHodgeVector (P : Parameters) :
    P.specialHodgeVector.sum = if Even P.weight then P.degree - 1 else P.degree - 2 :=
  sum_specialHodgeVector_aux P

end Parameters

/-! ### Cyclotomic data -/

namespace CyclotomicData

variable (D : CyclotomicData)

/-- The Hodge polygon of a cyclotomic datum: the Hodge polygon of its parameter pair. -/
noncomputable def hodgePolygon : FiniteSlopeData ℝ := D.toParameters.hodgePolygon

/-- The Hodge polygon of a cyclotomic datum is that of its parameter pair. -/
theorem hodgePolygon_def : D.hodgePolygon = D.toParameters.hodgePolygon := by
  simp [hodgePolygon]

@[simp]
theorem hodgePolygon_start : D.hodgePolygon.start = 0 := by
  rw [hodgePolygon, Parameters.hodgePolygon_start]

@[simp]
theorem hodgePolygon_initialHeight : D.hodgePolygon.initialHeight = 0 := by
  rw [hodgePolygon, Parameters.hodgePolygon_initialHeight]

/-- The Hodge polygon of a cyclotomic datum has length its degree. -/
@[simp]
theorem hodgePolygon_length : D.hodgePolygon.length = D.degree := by
  rw [hodgePolygon, Parameters.hodgePolygon_length, degree_toParameters]

/-- **Endpoint of the Hodge polygon of a cyclotomic datum.**  The height at the degree is
`w d / 2`. -/
theorem hodgePolygon_heights_degree :
    D.hodgePolygon.heights D.degree =
      (((D.weight : ℝ) * (D.degree : ℝ) / 2 : ℝ) : WithTop ℝ) := by
  rw [hodgePolygon, D.weight_def, ← degree_toParameters]
  exact Parameters.hodgePolygon_heights_degree_of_neg_eq D.toParameters D.neg_toParameters

/-- **The special Hodge vector at `t = 1`** of a cyclotomic datum: that of its parameter pair. -/
noncomputable def specialHodgeVector : List ℕ := D.toParameters.specialHodgeVector

/-- The special Hodge vector of a cyclotomic datum is that of its parameter pair. -/
theorem specialHodgeVector_def : D.specialHodgeVector = D.toParameters.specialHodgeVector := by
  simp [specialHodgeVector]

/-- The special Hodge vector of a cyclotomic datum has length `w + 1`. -/
@[simp]
theorem length_specialHodgeVector : D.specialHodgeVector.length = D.weight + 1 := by
  rw [specialHodgeVector, Parameters.length_specialHodgeVector, weight_def]

/-- The `p`-th entry of the special Hodge vector of a cyclotomic datum, in the defining case
split. -/
@[simp]
theorem getElem_specialHodgeVector {p : ℕ} (hp : p < D.specialHodgeVector.length) :
    D.specialHodgeVector[p] =
      if Even D.weight then
        if p = D.weight / 2 then D.toParameters.hodgeNumber p - 1
        else D.toParameters.hodgeNumber p
      else
        if p = D.weight / 2 ∨ p = D.weight / 2 + 1 then D.toParameters.hodgeNumber p - 1
        else D.toParameters.hodgeNumber p := by
  have hp' : p < D.toParameters.specialHodgeVector.length := by
    simpa [specialHodgeVector] using hp
  calc D.specialHodgeVector[p]
      = D.toParameters.specialHodgeVector[p]'hp' := rfl
    _ = _ := by
        rw [Parameters.getElem_specialHodgeVector D.toParameters hp', weight_def]

/-- In even weight, the special Hodge vector of a cyclotomic datum lowers the middle entry by `1`
and fixes the other entries. -/
theorem getElem_specialHodgeVector_of_even (he : Even D.weight) {p : ℕ}
    (hp : p < D.specialHodgeVector.length) :
    D.specialHodgeVector[p] =
      if p = D.weight / 2 then D.toParameters.hodgeNumber p - 1
      else D.toParameters.hodgeNumber p := by
  rw [getElem_specialHodgeVector D hp]
  simp [he]

/-- In odd weight, the special Hodge vector of a cyclotomic datum lowers the two middle entries
by `1` and fixes the other entries. -/
theorem getElem_specialHodgeVector_of_odd (ho : Odd D.weight) {p : ℕ}
    (hp : p < D.specialHodgeVector.length) :
    D.specialHodgeVector[p] =
      if p = D.weight / 2 ∨ p = D.weight / 2 + 1 then D.toParameters.hodgeNumber p - 1
      else D.toParameters.hodgeNumber p := by
  rw [getElem_specialHodgeVector D hp]
  simp [Nat.not_even_iff_odd.mpr ho]

/-- The special Hodge vector of a cyclotomic datum of degree `0` is `(0)`. -/
theorem specialHodgeVector_of_degree_eq_zero (hd : D.degree = 0) :
    D.specialHodgeVector = [0] := by
  have hdP : D.toParameters.degree = 0 := by simpa [degree_toParameters] using hd
  rw [specialHodgeVector]
  exact Parameters.specialHodgeVector_of_degree_eq_zero D.toParameters hdP

/-- **The special Hodge-vector formula for a cyclotomic datum.**  The sum is `d - 1` in even
weight and `d - 2` in odd weight; for the empty datum both values are `0`. -/
theorem sum_specialHodgeVector :
    D.specialHodgeVector.sum = if Even D.weight then D.degree - 1 else D.degree - 2 := by
  rw [specialHodgeVector, weight_def, ← degree_toParameters]
  exact Parameters.sum_specialHodgeVector D.toParameters

end CyclotomicData

end TauCeti.Hypergeometric
