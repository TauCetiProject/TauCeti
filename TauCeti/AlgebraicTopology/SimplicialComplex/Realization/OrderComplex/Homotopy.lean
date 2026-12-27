/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation

/-!
# Homotopies between realizations of monotone maps

A monotone map `f : P →o Q` induces a simplicial map of order complexes, and hence a continuous map
of their realizations. If `f ≤ g` pointwise, the maps induced by `f` and `g` are homotopic. In
general they are not contiguous: for `p < p'` the values `g p` and `f p'` need not be comparable.
The homotopy applies `g` at time `t` to the topmost part of total mass `t` of a convex combination
of a chain in `P`, and `f` to the rest.

Up to homotopy, every simplicial map `f` from a complex `K` to an order complex comes from a
monotone map: on the barycentric subdivision of `K`, its realization is homotopic to that of the
monotone map which sends a face `s` of `K` to a greatest element of `f(s)`.

## Main definitions

* `PreAbstractSimplicialComplex.SimplicialMap.topVertex`: the monotone map sending a face to the
  greatest vertex of its image in an order complex.

## Main results

* `TauCeti.AbstractSimplicialComplex.homotopic_realizationMap_orderComplexMap_of_le`: comparable
  monotone maps have homotopic realizations.
* `PreAbstractSimplicialComplex.SimplicialMap.homotopic_realizationMap_topVertex`: on the
  barycentric subdivision, a simplicial map `f` to an order complex is homotopic to `f.topVertex`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), 101–128, §1.3.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- For a combination `x` of elements of `P` with coefficients supported on `s`, the part of the
coefficient of `p` which lies among the topmost part of `x` of total mass `t`. -/
private noncomputable def topWeight (s : Finset P) (t : ℝ) (x : P →₀ ℝ) (p : P) : ℝ :=
  open scoped Classical in min (x p) (max (t - ∑ q ∈ s with p < q, x q) 0)

private theorem topWeight_nonneg (s : Finset P) (t : ℝ) {x : P →₀ ℝ} (hx : ∀ p, 0 ≤ x p) (p : P) :
    0 ≤ topWeight s t x p :=
  le_min (hx p) (le_max_right _ _)

private theorem topWeight_le (s : Finset P) (t : ℝ) (x : P →₀ ℝ) (p : P) :
    topWeight s t x p ≤ x p :=
  min_le_left _ _

private theorem topWeight_zero (s : Finset P) {x : P →₀ ℝ} (hx : ∀ p, 0 ≤ x p) (p : P) :
    topWeight s 0 x p = 0 := by
  classical
  have h := Finset.sum_nonneg fun q (_ : q ∈ s.filter (p < ·)) ↦ hx q
  rw [topWeight, max_eq_right (by linarith), min_eq_right (hx p)]

private theorem topWeight_one {s : Finset P} {x : P →₀ ℝ} (hx : ∀ p, 0 ≤ x p)
    (hs : ∑ p ∈ s, x p = 1) {p : P} (hp : p ∈ s) : topWeight s 1 x p = x p := by
  classical
  have h : x p + ∑ q ∈ s with p < q, x q ≤ ∑ q ∈ s, x q := by
    rw [← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hp (Finset.filter_subset _ _)) fun q _ _ ↦ hx q
  exact min_eq_left (le_max_of_le_left (by linarith))

private theorem topWeight_eq_of_support_subset {s : Finset P} (t : ℝ) {x : P →₀ ℝ}
    (hs : x.support ⊆ s) (p : P) : topWeight s t x p = topWeight x.support t x p := by
  classical
  rw [topWeight, topWeight, Finset.sum_subset (Finset.filter_subset_filter _ hs)
    fun q hq hq' ↦ Finsupp.notMem_support_iff.1 fun h ↦
      hq' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hq).2⟩)]

/-- The topmost part of `x` of total mass `t` lies above the rest of `x`. -/
private theorem not_lt_of_topWeight {t : ℝ} {x : P →₀ ℝ} (hx : ∀ p, 0 ≤ x p) {p q : P}
    (hp : topWeight x.support t x p ≠ x p) (hq : topWeight x.support t x q ≠ 0) : ¬ q < p := by
  classical
  intro h
  have hp' : t - ∑ r ∈ x.support with p < r, x r < x p := by
    by_contra! h'
    exact hp (min_eq_left (le_max_of_le_left h'))
  have hq' : 0 < t - ∑ r ∈ x.support with q < r, x r := by
    by_contra! h'
    exact hq (by rw [topWeight, max_eq_right h', min_eq_right (hx q)])
  have hpx : p ∈ x.support := Finsupp.mem_support_iff.2 fun h0 ↦
    hp (le_antisymm (topWeight_le ..) (h0 ▸ topWeight_nonneg _ _ hx p))
  have hle : x p + ∑ r ∈ x.support with p < r, x r ≤ ∑ r ∈ x.support with q < r, x r := by
    rw [← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset (Finset.mem_filter.2 ⟨hpx, h⟩)
        (Finset.monotone_filter_right _ fun r _ hr ↦ h.trans hr)) fun r _ _ ↦ hx r
  linarith

variable (f g : P →o Q)

/-- The combination of elements of `Q` obtained from `x` by applying `g` to its topmost part of
total mass `t` and `f` to the rest. -/
private noncomputable def moveTop (t : ℝ) (x : P →₀ ℝ) : Q →₀ ℝ :=
  ∑ p ∈ x.support, (Finsupp.single (g p) (topWeight x.support t x p) +
    Finsupp.single (f p) (x p - topWeight x.support t x p))

variable {f g}

private theorem moveTop_mem (hfg : f ≤ g) (t : ℝ) (x : Realization (orderComplex P)) :
    moveTop f g t x.val ∈ (standardGeometricComplex (orderComplex Q)).space := by
  classical
  obtain ⟨hx₀, hx₁, hx⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 x.property
  have hsum : (moveTop f g t x.val).sum (fun _ r ↦ r) = 1 := by
    rw [← hx₁, moveTop, ← Finsupp.sum_finsetSum_index (by simp) (by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, add_sub_cancel]
  have hsupp {w : Q} (hw : w ∈ (moveTop f g t x.val).support) : ∃ p ∈ x.val.support,
      (w = g p ∧ topWeight x.val.support t x.val p ≠ 0) ∨
        (w = f p ∧ topWeight x.val.support t x.val p ≠ x.val p) := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
    refine ⟨p, hp, (Finset.mem_union.1 (Finsupp.support_add h)).imp (fun h ↦ ?_) fun h ↦ ?_⟩
    all_goals
      obtain ⟨rfl, h⟩ := (Finsupp.mem_support_single _ _ _).1 h
      exact ⟨rfl, by grind⟩
  refine TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨fun w ↦ ?_, hsum,
    mem_orderComplex_iff'.2 ⟨?_, ?_⟩⟩
  · rw [moveTop, sum_apply]
    refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
    · exact Finsupp.single_nonneg.2 (topWeight_nonneg _ _ hx₀ p) w
    · exact Finsupp.single_nonneg.2 (sub_nonneg.2 (topWeight_le _ _ _ p)) w
  · refine Finset.ne_empty_iff_nonempty.1 fun h ↦ ?_
    simp [Finsupp.sum, h] at hsum
  · intro v hv w hw
    obtain ⟨p, hp, h⟩ := hsupp hv
    obtain ⟨q, hq, h'⟩ := hsupp hw
    have hpq := le_or_le_of_mem_orderComplex hx hp hq
    have key {p q : P} (h : p ≤ q ∨ q ≤ p) (hp : topWeight x.val.support t x.val p ≠ x.val p)
        (hq : topWeight x.val.support t x.val q ≠ 0) : f p ≤ g q :=
      have h : p ≤ q := h.elim id fun h ↦ by
        by_contra hn
        exact not_lt_of_topWeight hx₀ hp hq (lt_of_le_not_ge h hn)
      (f.monotone h).trans (hfg q)
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact hpq.imp (g.monotone ·) (g.monotone ·)
    · exact .inr (key hpq.symm h' h)
    · exact .inl (key hpq h h')
    · exact hpq.imp (f.monotone ·) (f.monotone ·)

private theorem moveTop_eq_sum {s : Finset P} (t : ℝ) {x : P →₀ ℝ} (hx : ∀ p, 0 ≤ x p)
    (hs : x.support ⊆ s) : moveTop f g t x = ∑ p ∈ s, (Finsupp.single (g p) (topWeight s t x p) +
      Finsupp.single (f p) (x p - topWeight s t x p)) := by
  simp_rw [topWeight_eq_of_support_subset t hs]
  refine Finset.sum_subset hs fun p _ hp ↦ ?_
  have h₀ := Finsupp.notMem_support_iff.1 hp
  have h : topWeight x.support t x p = 0 :=
    ((topWeight_le ..).trans h₀.le).antisymm (topWeight_nonneg _ _ hx p)
  simp [h, h₀]

private theorem continuous_moveTop (hfg : f ≤ g) :
    Continuous fun y : unitInterval × Realization (orderComplex P) ↦
      (⟨moveTop f g y.1 y.2.val, moveTop_mem hfg _ _⟩ : Realization (orderComplex Q)) := by
  classical
  refine continuous_prod_iff_faceInclusion.2 fun σ ↦ ?_
  have h (y : unitInterval × StandardSimplex σ.val) :=
    moveTop_eq_sum (f := f) (g := g) y.1 y.2.nonneg y.2.support_subset
  refine continuous_of_support_subset (σ.val.image g ∪ σ.val.image f).finite_toSet
    (fun y w hw ↦ ?_) fun w ↦ ?_
  · simp only [faceInclusion_val, h] at hw
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
    refine Finset.mem_coe.2 (Finset.mem_union.2
      ((Finset.mem_union.1 (Finsupp.support_add h)).imp (fun h ↦ ?_) fun h ↦ ?_))
    all_goals
      obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).1 h
      exact Finset.mem_image_of_mem _ hp
  · have hc (p : P) : Continuous fun y : unitInterval × StandardSimplex σ.val ↦ y.2.val p :=
      ((continuous_apply p).comp (f := fun x : StandardSimplex σ.val ↦ (x.val : P → ℝ))
        continuous_induced_dom).comp continuous_snd
    simp only [faceInclusion_val, h, topWeight, sum_apply, add_apply,
      Finsupp.single_apply]
    refine continuous_finsetSum _ fun p _ ↦ ?_
    split_ifs <;> fun_prop

/-- **Comparable monotone maps have homotopic realizations.** If `f ≤ g` are monotone maps between
preorders, then the realizations of the simplicial maps of order complexes which they induce
are homotopic. -/
theorem homotopic_realizationMap_orderComplexMap_of_le [DecidableEq Q] (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap := by
  refine ⟨{
    toFun y := ⟨moveTop f g y.1 y.2.val, moveTop_mem hfg _ _⟩
    continuous_toFun := continuous_moveTop hfg
    map_zero_left x := Subtype.ext ?_
    map_one_left x := Subtype.ext ?_ }⟩
  all_goals
    obtain ⟨hx₀, hx₁, -⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 x.property
    rw [SimplicialMap.realizationMap_val, Finsupp.mapDomain, Finsupp.sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
  · simp [topWeight_zero _ hx₀]
  · simp [topWeight_one hx₀ hx₁ hp]

end TauCeti.AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

variable {κ P : Type*} [Preorder P] [DecidableEq P]

section

variable {K : PreAbstractSimplicialComplex κ}
  (f : SimplicialMap K (orderComplex P).toPreAbstractSimplicialComplex)

private theorem exists_isGreatest_image (s : Face K) :
    ∃ p, IsGreatest (s.val.image f : Set P) p :=
  exists_isGreatest_of_mem_orderComplex (f.map_face s.property)

/-- For a simplicial map `f` to the order complex of `P`, the monotone map sending a face `s` to a
greatest element of the chain `f(s)`. It is unique if `P` is a partial order. -/
noncomputable def topVertex : Face K →o P where
  toFun s := (f.exists_isGreatest_image s).choose
  monotone' s t hst := (f.exists_isGreatest_image t).choose_spec.2 <| Finset.mem_coe.2 <|
    Finset.image_subset_image hst (f.exists_isGreatest_image s).choose_spec.1

/-- `f.topVertex s` is a greatest element of the image of the face `s`. -/
theorem isGreatest_topVertex (s : Face K) :
    IsGreatest (s.val.image f : Set P) (f.topVertex s) :=
  (f.exists_isGreatest_image s).choose_spec

/-- The value of `f` at a vertex of a face `s` is at most `f.topVertex s`. -/
theorem le_topVertex {s : Face K} {v : κ} (hv : v ∈ s.val) : f v ≤ f.topVertex s :=
  (f.isGreatest_topVertex s).2 (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))

end

/-- **Simplicial maps to order complexes are monotone up to homotopy.** Read on the barycentric
subdivision of `K`, the realization of a simplicial map `f` from `K` to the order complex of `P` is
homotopic to the realization of the monotone map `f.topVertex`. -/
theorem homotopic_realizationMap_topVertex {K : AbstractSimplicialComplex κ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) :
    (f.realizationMap.comp
      (barycentricSubdivisionRealizationHomeomorph K).toContinuousMap).Homotopic
        (orderComplexMap f.topVertex).realizationMap := by
  refine ⟨affineHomotopy _ _ fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isGreatest_of_mem_orderComplex (support_mem _ x)
  refine (orderComplex P).isRelLowerSet_faces.mem_of_le
    (f.map_face s.property) (Finset.union_subset ?_ ?_)
    ((support_nonempty _ _).mono Finset.subset_union_left)
  · rw [ContinuousMap.comp_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    refine Finset.image_subset_image ?_
    rw [Homeomorph.coe_toContinuousMap, barycentricSubdivisionRealizationHomeomorph_apply]
    exact support_barycentricSubdivisionRealizationMap_subset K (fun t ht ↦ hs.2 ht) subset_rfl
  · -- The barycentric subdivision is by definition the order complex of the poset of faces.
    refine (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
      (orderComplexMap f.topVertex) x).subset.trans (Finset.image_subset_iff.2 fun t ht ↦ ?_)
    rw [orderComplexMap_apply]
    exact Finset.image_subset_image (hs.2 ht) (f.isGreatest_topVertex t).1

end PreAbstractSimplicialComplex.SimplicialMap
