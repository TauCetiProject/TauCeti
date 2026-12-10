/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.SchauderFixedPoint
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# The lemma of Knaster, Kuratowski and Mazurkiewicz and Ky Fan's minimax inequality

This file proves three intersection theorems in a real normed space `E`.

* **The lemma of Knaster, Kuratowski and Mazurkiewicz** (`TauCeti.knaster_kuratowski_mazurkiewicz`):
  let `a i` be finitely many points of `E` and `F i` closed sets such that, for every set `A` of
  indices, the convex hull of the points `a i` with `i ∈ A` lies in the union of the sets `F i`
  with `i ∈ A`. Then some point of the convex hull of all the `a i` lies in every `F i`.
* **Fan's form of the lemma** (`TauCeti.fan_kkm`): let `F x` be closed sets indexed by the points
  `x` of a set `X ⊆ E`, at least one of them compact, such that the convex hull of every finite
  `t ⊆ X` lies in the union of the sets `F x` with `x ∈ t`. Then the sets `F x` have a common
  point.
* **Ky Fan's minimax inequality** (`TauCeti.kyFan_minimax_inequality`): let `K` be a nonempty
  compact subset of `E` and `f : E → E → ℝ` such that `f x` is lower semicontinuous on `K` and
  `x ↦ f x y` is quasiconcave on `K` for `x, y ∈ K`, and `f x x ≤ 0` on `K`. Then some `y ∈ K`
  has `f x y ≤ 0` for every `x ∈ K`.
* **Ky Fan's section lemma** (`TauCeti.kyFan_section_lemma`): let `K` be a nonempty compact convex
  subset of `E` and `D ⊆ E × E` a set containing the diagonal of `K`, such that for `x, y ∈ K` the
  section `{y ∈ K | (x, y) ∈ D}` is closed and the set of `x ∈ K` with `(x, y) ∉ D` is convex.
  Then some `y ∈ K` has `(x, y) ∈ D` for every `x ∈ K`.

The lemma of Knaster, Kuratowski and Mazurkiewicz is proved as in Border, §6.1: if the sets `F i`
had no common point on the compact convex set `K = convexHull ℝ (range a)`, a partition of unity
subordinate to their complements would give a continuous self-map of `K` sending each `x` into
the convex hull of the points `a i` with `x ∉ F i`. Its fixed point, given by Schauder's theorem
for compact convex sets (`TauCeti.schauderFixedPoint_compactConvex`), contradicts the covering
hypothesis. Fan's form follows from the finite intersection property inside the compact set, and
Ky Fan's inequality is Fan's form applied to the sets `{y ∈ K | f x y ≤ 0}`. The section lemma
is Ky Fan's inequality for the indicator function of the complement of `D`.

The hypotheses are needed. In `ℝ`, the points `0, 1` with `F 0 = [0, 1/2)` and `F 1 = [1/2, 1]`
satisfy the covering hypothesis and `F 0 ∩ F 1 = ∅`, so closedness is needed. The sets
`F n = [n, ∞)` indexed by `X = ℕ ⊆ ℝ` satisfy the covering hypothesis and have no common point,
so a compact set is needed in Fan's form. In Ky Fan's inequality on `K = [0, 1]`, the function
`f x y = |x - y|` is continuous and vanishes on the diagonal, but no `y` has `f x y ≤ 0` for all
`x`; it is not quasiconcave in `x`.

## Main results

* `TauCeti.knaster_kuratowski_mazurkiewicz`: the lemma of Knaster, Kuratowski and Mazurkiewicz.
* `TauCeti.fan_kkm`: Fan's form of the lemma.
* `TauCeti.kyFan_minimax_inequality`: Ky Fan's minimax inequality.
* `TauCeti.kyFan_section_lemma`: Ky Fan's section lemma.

## References

* B. Knaster, C. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. 14 (1929), 132–137.
* K. Fan, *A generalization of Tychonoff's fixed point theorem*, Math. Ann. 142 (1961), 305–310.
* K. Fan, *A minimax inequality and applications*, in *Inequalities III*, Academic Press, 1972,
  103–113.
* Kim C. Border, *Fixed point theory*, lecture notes, Caltech: Theorem 2.1 and Corollaries 2.3
  and 2.5 (p. 5), Corollary 4.4 (p. 8), §6.1 (p. 12).
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The lemma of Knaster, Kuratowski and Mazurkiewicz**: let `a i` be finitely many points of
a real normed space, indexed by a nonempty type, and let `F i` be closed sets such that, for every
set `A` of indices, the convex hull of the points `a i` with `i ∈ A` lies in the union of the sets
`F i` with `i ∈ A`. Then the convex hull of all the points `a i` contains a point lying in every
`F i`. -/
theorem knaster_kuratowski_mazurkiewicz {ι : Type*} [Finite ι] [Nonempty ι] {a : ι → E}
    {F : ι → Set E} (hF : ∀ i, IsClosed (F i))
    (h : ∀ A : Set ι, convexHull ℝ (a '' A) ⊆ ⋃ i ∈ A, F i) :
    ∃ x ∈ convexHull ℝ (range a), ∀ i, x ∈ F i := by
  have hK : IsCompact (convexHull ℝ (range a)) := (finite_range a).isCompact_convexHull (𝕜 := ℝ)
  have : CompactSpace (convexHull ℝ (range a)) := isCompact_iff_compactSpace.1 hK
  by_contra! hcon
  -- Each point `x` of the hull misses some closed `F i`, and so does every point near `x`; the
  -- constant choice `a i` near `x` glues to a continuous map `g` sending each `x` into the hull
  -- of the points `a i` with `x ∉ F i`.
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : convexHull ℝ (range a) ↦ convexHull ℝ (a '' {i | (x : E) ∉ F i}))
    (fun _ ↦ convex_convexHull ℝ _) fun x ↦ by
      obtain ⟨i, hi⟩ := hcon x x.property
      refine ⟨a i, ?_⟩
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
        ((hF i).isOpen_compl.mem_nhds hi)] with y hy
      exact subset_convexHull ℝ _ ⟨i, hy, rfl⟩
  have hgK : ∀ x, g x ∈ convexHull ℝ (range a) :=
    fun x ↦ convexHull_mono (image_subset_range _ _) (hg x)
  obtain ⟨z, hz⟩ := schauderFixedPoint_compactConvex hK (convex_convexHull ℝ _)
    (range_nonempty a).convexHull ⟨fun x ↦ ⟨g x, hgK x⟩, by fun_prop⟩
  -- The fixed point `z` lies in the hull of the `a i` with `z ∉ F i`, hence in one of these `F i`.
  have hzg : g z = z := congrArg Subtype.val hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h _ (hzg ▸ hg z))
  exact hi hzi

/-- **Fan's form of the lemma of Knaster, Kuratowski and Mazurkiewicz**: let `X` be a subset of a
real normed space and `F x` a closed set for each `x ∈ X`, at least one of them compact, such
that for every finite `t ⊆ X` the convex hull of `t` lies in the union of the sets `F x` with
`x ∈ t`. Then the sets `F x` with `x ∈ X` have a common point. -/
theorem fan_kkm {X : Set E} {F : E → Set E} (hF : ∀ x ∈ X, IsClosed (F x))
    (hcpt : ∃ x ∈ X, IsCompact (F x))
    (h : ∀ t ⊆ X, t.Finite → convexHull ℝ t ⊆ ⋃ x ∈ t, F x) : (⋂ x ∈ X, F x).Nonempty := by
  classical
  obtain ⟨x₀, hx₀, hc⟩ := hcpt
  -- Every finite subfamily, together with `F x₀`, has a common point by the lemma of Knaster,
  -- Kuratowski and Mazurkiewicz applied to the points of `insert x₀ u`.
  have hfin (u : Finset X) : (F x₀ ∩ ⋂ x ∈ u, F x).Nonempty := by
    let u' := insert ⟨x₀, hx₀⟩ u
    have : Nonempty u' := ⟨⟨_, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨y, -, hy⟩ := knaster_kuratowski_mazurkiewicz (a := fun i : u' ↦ ((i : X) : E))
      (F := fun i ↦ F i) (fun i ↦ hF _ (i : X).property) fun A ↦ by
        rw [← biUnion_image]
        exact h _ (image_subset_iff.2 fun i _ ↦ (i : X).property) (A.toFinite.image _)
    exact ⟨y, hy ⟨_, Finset.mem_insert_self _ _⟩,
      mem_iInter₂.2 fun i hi ↦ hy ⟨i, Finset.mem_insert_of_mem hi⟩⟩
  obtain ⟨y, -, hy⟩ := hc.inter_iInter_nonempty (fun x : X ↦ F x) (fun x ↦ hF x x.property) hfin
  exact ⟨y, mem_iInter₂.2 fun x hx ↦ mem_iInter.1 hy ⟨x, hx⟩⟩

/-- **Ky Fan's minimax inequality**: let `K` be a nonempty compact subset of a real normed space
and `f : E → E → ℝ` such that, for `x, y ∈ K`, the function `f x` is lower semicontinuous on `K`
and `x ↦ f x y` is quasiconcave on `K`, and such that `f x x ≤ 0` for every `x ∈ K`. Then some
`y ∈ K` has `f x y ≤ 0` for every `x ∈ K`. The quasiconcavity hypothesis forces `K` to be
convex. -/
theorem kyFan_minimax_inequality {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {f : E → E → ℝ} (hf : ∀ x ∈ K, LowerSemicontinuousOn (f x) K)
    (hqc : ∀ y ∈ K, QuasiconcaveOn ℝ K fun x ↦ f x y) (hdiag : ∀ x ∈ K, f x x ≤ 0) :
    ∃ y ∈ K, ∀ x ∈ K, f x y ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hconv : Convex ℝ K := (hqc x₀ hx₀).convex
  have hFc : ∀ x ∈ K, IsCompact (K ∩ f x ⁻¹' Iic 0) :=
    fun x hx ↦ (hf x hx).isCompact_inter_preimage_Iic hK 0
  -- If a point `y` of the hull of a finite `t ⊆ K` lay in no `F x` with `x ∈ t`, then
  -- `f x y ≥ r > 0` on `t` for the least value `r`; the superlevel set `{x ∈ K | r ≤ f x y}` is
  -- convex and contains `t`, hence `y`, so `f y y ≥ r > 0`.
  have hcover (t : Set E) (htK : t ⊆ K) (htf : t.Finite) :
      convexHull ℝ t ⊆ ⋃ x ∈ t, K ∩ f x ⁻¹' Iic 0 := by
    intro y hy
    have hyK : y ∈ K := convexHull_min htK hconv hy
    have htne : t.Nonempty := by
      rw [← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨y, hy⟩
    obtain ⟨x₁, hx₁, hmin⟩ := exists_min_image t (fun x ↦ f x y) htf htne
    by_contra hyt
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic, not_exists, not_and] at hyt
    have hsub : t ⊆ {x ∈ K | f x₁ y ≤ f x y} := fun x hx ↦ ⟨htK hx, hmin x hx⟩
    have hr := convexHull_min hsub (hqc y hyK _) hy
    exact hyt x₁ hx₁ hyK (hr.2.trans (hdiag y hyK))
  obtain ⟨y, hy⟩ := fan_kkm (X := K) (F := fun x ↦ K ∩ f x ⁻¹' Iic 0)
    (fun x hx ↦ (hFc x hx).isClosed) ⟨x₀, hx₀, hFc x₀ hx₀⟩ hcover
  rw [mem_iInter₂] at hy
  exact ⟨y, (hy x₀ hx₀).1, fun x hx ↦ (hy x hx).2⟩

/-- **Ky Fan's section lemma**: let `K` be a nonempty compact convex subset of a real normed space
and `D ⊆ E × E` a set with `(x, x) ∈ D` for every `x ∈ K`, such that for `x, y ∈ K` the section
`{y ∈ K | (x, y) ∈ D}` is closed and the set of `x ∈ K` with `(x, y) ∉ D` is convex. Then some
`y ∈ K` has `(x, y) ∈ D` for every `x ∈ K`. The sections are closed when `D` is. -/
theorem kyFan_section_lemma {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {D : Set (E × E)} (hD : ∀ x ∈ K, IsClosed {y ∈ K | (x, y) ∈ D})
    (hdiag : ∀ x ∈ K, (x, x) ∈ D) (hsec : ∀ y ∈ K, Convex ℝ {x ∈ K | (x, y) ∉ D}) :
    ∃ y ∈ K, ∀ x ∈ K, (x, y) ∈ D := by
  classical
  -- Ky Fan's inequality for the indicator `f x y` of `(x, y) ∉ D`.
  let f : E → E → ℝ := fun x y ↦ if (x, y) ∈ D then 0 else 1
  have hf0 (x y : E) : 0 ≤ f x y := by
    simp only [f]
    split_ifs <;> norm_num
  have hf1 {x y : E} (h : (x, y) ∉ D) : f x y = 1 := ite_eq_right h
  have hf : ∀ x ∈ K, LowerSemicontinuousOn (f x) K := by
    intro x hx y _ c hc
    by_cases hxy : (x, y) ∈ D
    · rw [show f x y = 0 from ite_eq_left hxy] at hc
      exact Filter.Eventually.of_forall fun y' ↦ hc.trans_le (hf0 x y')
    · have hnot : y ∉ {y ∈ K | (x, y) ∈ D} := fun h ↦ hxy h.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hD x hx).isOpen_compl.mem_nhds hnot),
        self_mem_nhdsWithin] with y' hy' hy'K
      rwa [hf1 hxy, ← hf1 fun h ↦ hy' ⟨hy'K, h⟩] at hc
  have hqc : ∀ y ∈ K, QuasiconcaveOn ℝ K fun x ↦ f x y := by
    intro y hy r
    rcases le_or_gt r 0 with hr | hr
    · convert hconv using 1
      exact sep_eq_self_iff_mem_true.2 fun x _ ↦ hr.trans (hf0 x y)
    rcases le_or_gt r 1 with hr₁ | hr₁
    · convert hsec y hy using 1
      ext x
      by_cases hxy : (x, y) ∈ D <;> simp [f, hxy, hr₁, not_le.2 hr]
    · convert convex_empty (𝕜 := ℝ) (E := E) using 1
      refine eq_empty_of_forall_notMem fun x ⟨_, hx⟩ ↦ ?_
      by_cases hxy : (x, y) ∈ D <;> simp [f, hxy] at hx <;> linarith
  obtain ⟨y, hy, hle⟩ := kyFan_minimax_inequality hK hne hf hqc fun x hx ↦ by
    simp [f, hdiag x hx]
  refine ⟨y, hy, fun x hx ↦ ?_⟩
  by_contra hxy
  linarith [hle x hx, hf1 hxy]

end TauCeti
