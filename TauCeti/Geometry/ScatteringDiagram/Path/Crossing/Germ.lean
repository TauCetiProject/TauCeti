/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.Path.Product
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

/-!
# Regular wall crossings

Near a point outside the singular support of finitely many closed walls, only the walls
through that point can be met. Short transverse segments centered at the point are
admissible and meet all those walls at their midpoint. The path product multiplies the
signed labels in any order, with each incident wall index retained. For the walls of a polyhedral
complex this gives a single crossing letter, so a short segment can test the jump of
chamber transport across one wall.

Adapted from Mei (Apache-2.0, copyright 2026 Mei contributors), in
[Polyhedron/Path/LocalCrossing](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/Polyhedron/Path/LocalCrossing.lean)
and
[PolyhedralComplex/LocalCrossing](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/PolyhedralComplex/LocalCrossing.lean).
-/

public section

open Set Filter Topology

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] {W : ι → Set V}

/-- A regular point has a ball disjoint from the singular support and every wall
that does not contain the point. -/
theorem exists_ball_avoid_singularSupport [FiniteDimensional ℝ V]
    (hclosed : ∀ i, IsClosed (W i)) {p : V} (hp : p ∉ singularSupport W) :
    ∃ r > 0, Metric.ball p r ⊆ (singularSupport W)ᶜ ∧
      ∀ i, p ∉ W i → Metric.ball p r ⊆ (W i)ᶜ := by
  let excluded := singularSupport W ∪ ⋃ i ∈ {i | p ∉ W i}, W i
  have hc : IsClosed excluded :=
    (isClosed_singularSupport W hclosed).union
      ((Set.toFinite {i | p ∉ W i}).isClosed_biUnion fun i _ => hclosed i)
  have he : p ∈ excludedᶜ := by
    refine fun h => h.elim hp ?_
    intro h
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp h
    exact hi hpi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds he)
  exact ⟨r, hr, fun _ hq hs => hball hq (Or.inl hs),
    fun i hi _ hq hw => hball hq (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hw⟩))⟩

/-- Sufficiently short segments centered at a regular point are admissible in any
direction transverse to all the walls through the point. They meet exactly those
wall indices, all at the midpoint. -/
theorem eventually_exists_crossings_midpoint [FiniteDimensional ℝ V]
    (hclosed : ∀ i, IsClosed (W i)) {p v : V} (hp : p ∉ singularSupport W)
    (hv : ∀ i, p ∈ W i → v ∉ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement W) (_ : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧
          ∀ i t, (i, t) ∈ crossings x y ↔ p ∈ W i ∧ t = (1 / 2 : ℝ) := by
  obtain ⟨r, hr, hregular, hmiss⟩ := exists_ball_avoid_singularSupport hclosed hp
  have hnear : ∀ᶠ a : ℝ in 𝓝 0,
      (p - a • v, p + a • v) ∈ Metric.ball p r ×ˢ Metric.ball p r := by
    have hc : Continuous fun a : ℝ => (p - a • v, p + a • v) := by fun_prop
    have hball := Metric.ball_mem_nhds p hr
    exact hc.continuousAt.eventually_mem
      (by simpa only [zero_smul, sub_zero, add_zero, nhds_prod_eq] using prod_mem_prod hball hball)
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with a haBall ha
  have haPos : 0 < a := ha
  have hoff {b : ℝ} (hb : b ≠ 0) {i : ι} (hpi : p ∈ W i) : p + b • v ∉ W i := by
    intro hq
    have hdir := (affineSpan ℝ (W i)).vsub_mem_direction
      (subset_affineSpan ℝ (W i) hq) (subset_affineSpan ℝ (W i) hpi)
    exact hv i hpi ((Submodule.smul_mem_iff _ hb).mp (by simpa using hdir))
  let x : WallComplement W := ⟨p - a • v, fun i => by
    by_cases hpi : p ∈ W i
    · simpa only [neg_smul, sub_eq_add_neg] using hoff (neg_ne_zero.mpr haPos.ne') hpi
    · exact hmiss i hpi haBall.1⟩
  let y : WallComplement W := ⟨p + a • v, fun i => by
    by_cases hpi : p ∈ W i
    · exact hoff haPos.ne' hpi
    · exact hmiss i hpi haBall.2⟩
  have hseg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap x.val y.val t ∈ Metric.ball p r :=
    (convex_ball p r).lineMap_mem haBall.1 haBall.2 ht
  have hincident {i : ι} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hi : AffineMap.lineMap x.val y.val t ∈ W i) : p ∈ W i :=
    not_not.mp fun hm => hmiss i hm (hseg ht) hi
  have hdir : y.val - x.val = (2 * a) • v := by
    dsimp [x, y]
    module
  let e : x ⟶ y := ⟨{
    regular := fun _ ht => hregular (hseg ht)
    transverse := fun i ⟨t, ht, hi⟩ => by
      rw [hdir]
      exact fun h => hv i (hincident ht hi)
        ((Submodule.smul_mem_iff _ (mul_pos two_pos haPos).ne').mp h) }⟩
  have hmid : AffineMap.lineMap x.val y.val (1 / 2 : ℝ) = p := by
    simpa only [lineMap_one_half, x, y] using midpoint_sub_add (R := ℝ) p (a • v)
  have hmid_cross {i : ι} (hi : p ∈ W i) : (i, (1 / 2 : ℝ)) ∈ crossings x y :=
    (mem_crossings x y i _).mpr ⟨by norm_num, hmid ▸ hi⟩
  refine ⟨x, y, e, rfl, rfl, fun i t => ⟨?_, ?_⟩⟩
  · intro ht
    obtain ⟨htI, hi⟩ := (mem_crossings x y i t).mp ht
    have hpi := hincident htI hi
    exact ⟨hpi, e.down.subsingleton_crossing i ⟨htI, hi⟩
      ((mem_crossings x y i _).mp (hmid_cross hpi))⟩
  · rintro ⟨hi, rfl⟩
    exact hmid_cross hi

section Product

variable {G : Type*} [Group G] (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))

include hcomm in
/-- The signed product at a regular point in the direction `v`. Each incident wall
contributes its label or its inverse, with inversion for positive normal velocity.
All these walls have the same affine span, so the order of multiplication is immaterial. -/
noncomputable def germCrossingProduct (p v : V) (hp : p ∉ singularSupport W) : G :=
  (Set.toFinite {i | p ∈ W i}).toFinset.noncommProd
    (fun i => label i ^ (if 0 < ν i v then -1 else 1 : ℤ)) (by
      intro i hi j hj _
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi hj
      exact (hcomm i j (affineSpan_eq_of_notMem_singularSupport hp hi hj)).zpow_zpow _ _)

/-- An enumeration of the incident wall indices without repetitions computes the
germ product by an ordinary list product. -/
theorem germCrossingProduct_eq_prod {p v : V} (hp : p ∉ singularSupport W)
    (l : List ι) (hl : l.Nodup) (hmem : ∀ i, i ∈ l ↔ p ∈ W i) :
    germCrossingProduct ν label hcomm p v hp =
      (l.map fun i => label i ^ (if 0 < ν i v then -1 else 1 : ℤ)).prod := by
  classical
  have he : l.toFinset = (Set.toFinite {i | p ∈ W i}).toFinset := by
    ext i
    simpa using hmem i
  unfold germCrossingProduct
  exact (Finset.noncommProd_congr he.symm (fun _ _ => rfl) _).trans
    (Finset.noncommProd_toFinset l _ _ hl)

private theorem crossingEventProduct_eq_germCrossingProduct_of_crossings
    {p v : V} (hp : p ∉ singularSupport W) {x y : WallComplement W} (e : x ⟶ y)
    {t a : ℝ} (ha : 0 < a) (hdir : y.val - x.val = a • v)
    (hcross : ∀ i, (i, t) ∈ crossings x y ↔ p ∈ W i) :
    crossingEventProduct ν label hcomm e t = germCrossingProduct ν label hcomm p v hp := by
  classical
  have he : crossingWalls x y t = (Set.toFinite {i | p ∈ W i}).toFinset := by
    ext i
    simpa using hcross i
  rw [crossingEventProduct_eq_crossingWalls, germCrossingProduct]
  exact Finset.noncommProd_congr he (fun i _ => by
    simp only [hdir, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left ha]) _

/-- At each time on an admissible segment, the event product is the germ product
at the corresponding point in the segment's direction. -/
theorem crossingEventProduct_eq_germCrossingProduct {x y : WallComplement W} (e : x ⟶ y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossingEventProduct ν label hcomm e t =
      germCrossingProduct ν label hcomm (AffineMap.lineMap x.val y.val t)
        (y.val - x.val) (e.down.regular t ht) := by
  apply crossingEventProduct_eq_germCrossingProduct_of_crossings _ _ _ _ e one_pos
  · simp
  · intro i
    simp only [mem_crossings, ht, true_and]

/-- When a segment meets precisely the walls through a regular point, all at the
same time, its product is the germ product. Any positive multiple of the
reference velocity gives the same signed factors. -/
theorem segmentPathProduct_eq_germCrossingProduct {p v : V} (hp : p ∉ singularSupport W)
    {x y : WallComplement W} (e : x ⟶ y) {a t : ℝ} (ha : 0 < a)
    (hdir : y.val - x.val = a • v)
    (hcross : ∀ i s, (i, s) ∈ crossings x y ↔ p ∈ W i ∧ s = t) :
    segmentPathProduct ν label hcomm e = germCrossingProduct ν label hcomm p v hp := by
  classical
  have hprod := segmentPathProduct_eq_prod_of_crossingTimes ν label hcomm e [t] (by simp)
    (fun s hs => by
      obtain ⟨i, hi⟩ := (mem_orderedCrossingTimes e s).mp hs
      exact List.mem_singleton.mpr ((hcross i s).mp hi).2)
  simp only [List.reverse_singleton, List.map_singleton, List.prod_singleton] at hprod
  exact hprod.trans (crossingEventProduct_eq_germCrossingProduct_of_crossings ν label
    hcomm hp e ha hdir (fun i => by simpa only [and_true] using hcross i t))

/-- In a fixed transverse direction, sufficiently short segments centered at a regular
point realize the same product of the incident labels. -/
theorem eventually_exists_segmentPathProduct_eq_germCrossingProduct [FiniteDimensional ℝ V]
    (hclosed : ∀ i, IsClosed (W i)) {p v : V} (hp : p ∉ singularSupport W)
    (hv : ∀ i, p ∈ W i → v ∉ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement W) (e : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧
          segmentPathProduct ν label hcomm e = germCrossingProduct ν label hcomm p v hp := by
  filter_upwards [eventually_exists_crossings_midpoint hclosed hp hv, self_mem_nhdsWithin]
    with a ha ha₀
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  have ha₀ : 0 < a := ha₀
  have hdir : y.val - x.val = (2 * a) • v := by rw [hx, hy]; module
  exact ⟨x, y, e, hx, hy, segmentPathProduct_eq_germCrossingProduct ν label hcomm hp e
    (mul_pos two_pos ha₀) hdir hcross⟩

end Product

end TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

open WallComplement

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  {P : C.walls} {p : V}

/-- Near a regular point of a complex's wall, every admissible segment crossing
that wall has a singleton crossing list. -/
theorem exists_ball_orderedCrossings_eq_singleton (hpP : p ∈ (P : Set V))
    (hp : p ∉ singularSupport (fun Q : C.walls => (Q : Set V))) :
    ∃ r > 0, ∀ {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (e : x ⟶ y),
      x.val ∈ Metric.ball p r → y.val ∈ Metric.ball p r →
        ∀ {t}, (P, t) ∈ crossings x y → C.orderedCrossings e = [(P, t)] := by
  let := h.finiteDimensional
  obtain ⟨r, hr, _, hmiss⟩ := exists_ball_avoid_singularSupport
    (W := fun Q : C.walls => (Q : Set V))
    (fun Q => (C.isConvexPolyhedron (C.mem_cellsOfCodimension.mp Q.property).1).isClosed) hp
  refine ⟨r, hr, fun e hx hy t ht => (C.orderedCrossings_eq_iff e _).mpr ⟨by simp, ?_⟩⟩
  rintro ⟨Q, s⟩
  rw [List.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨hQ, hs⟩ => hQ.symm ▸ hs.symm ▸ ht, fun hs => ?_⟩
  obtain ⟨hsI, hsQ⟩ := (mem_crossings _ _ Q s).mp hs
  have hpQ : p ∈ (Q : Set V) := not_not.mp fun hm =>
    hmiss Q hm ((convex_ball p r).lineMap_mem hx hy hsI) hsQ
  obtain rfl := C.eq_of_mem_wall_of_notMem_singularSupport hpQ hpP hp
  exact ⟨rfl, e.down.subsingleton_crossing Q ⟨hsI, hsQ⟩ ((mem_crossings _ _ _ _).mp ht)⟩

/-- A sufficiently short transverse segment through a regular wall point has just one
crossing, at its midpoint. -/
theorem eventually_exists_orderedCrossings_midpoint (hpP : p ∈ (P : Set V))
    (hp : p ∉ singularSupport (fun Q : C.walls => (Q : Set V)))
    {v : V} (hv : v ∉ (affineSpan ℝ (P : Set V)).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement (fun Q : C.walls => (Q : Set V))) (e : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧ C.orderedCrossings e = [(P, (1 / 2 : ℝ))] := by
  let := h.finiteDimensional
  have hmem (Q : C.walls) : p ∈ (Q : Set V) ↔ Q = P :=
    ⟨fun hpQ => C.eq_of_mem_wall_of_notMem_singularSupport hpQ hpP hp, fun hQ => hQ ▸ hpP⟩
  filter_upwards [eventually_exists_crossings_midpoint
      (fun Q => (C.isConvexPolyhedron (C.mem_cellsOfCodimension.mp Q.property).1).isClosed)
      hp (fun Q hpQ => (hmem Q).mp hpQ ▸ hv)] with a ha
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  refine ⟨x, y, e, hx, hy, (C.orderedCrossings_eq_iff e _).mpr ⟨by simp, ?_⟩⟩
  rintro ⟨Q, s⟩
  simp only [List.mem_singleton, Prod.mk.injEq, hcross, hmem]

end TauCeti.FinitePolyhedralComplex
