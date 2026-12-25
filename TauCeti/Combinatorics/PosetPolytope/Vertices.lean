/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PosetPolytope.Transfer
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Convex.MinkowskiCaratheodory
import TauCeti.Order.UpperLower
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Topology.Order.Monotone

/-!
# Vertices of the order and chain polytopes

Let `P` be a poset. The order polytope `TauCeti.orderPolytope P` and the chain polytope
`TauCeti.chainPolytope P` are compact convex sets. This file finds their extreme points:

* the vertices of the order polytope are the indicator functions of the upper sets (filters) of
  `P`;
* the vertices of the chain polytope of a finite poset are the indicator functions of the
  antichains of `P`.

So both polytopes are the convex hulls of their `0`-`1` points. Stanley's transfer map sends the
indicator function of an upper set to the indicator function of its set of minimal elements. As an
upper set of a finite poset is determined by its minimal elements, which form an arbitrary
antichain (`TauCeti.upperSetEquivAntichains`), transfer matches the vertices of the two polytopes.
In particular they have equally many vertices, although their face lattices differ in general.

Both computations of the vertices use one decomposition. A function `f` with values in `[0, 1]` is
the midpoint of `min (2 f) 1` and `max (2 f - 1) 0`, which are again monotone if `f` is, and which
differ from `f` unless all values of `f` are `0` or `1`. Transfer is additive on this decomposition,
because both `t ↦ min (2 t) 1` and `t ↦ max (2 t - 1) 0` are increasing and fix `0`.

## Main results

* `TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope`,
  `TauCeti.convex_chainPolytope`, `TauCeti.isCompact_chainPolytope`.
* `TauCeti.extremePoints_orderPolytope`, `TauCeti.extremePoints_chainPolytope`: the vertices.
* `TauCeti.convexHull_indicator_upperSet`, `TauCeti.convexHull_indicator_antichain`: the polytopes
  are the convex hulls of these indicator functions.
* `TauCeti.transfer_indicator_one`: transfer of the indicator function of an upper set.
* `TauCeti.image_transfer_extremePoints_orderPolytope`: transfer maps the vertices of the order
  polytope onto those of the chain polytope.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23,
  Corollary 1.3 and Theorem 2.2.
-/

public section

namespace TauCeti

open Set

variable {P : Type*}

/-! ### Convexity and compactness -/

/-- The order polytope is convex. -/
theorem convex_orderPolytope [Preorder P] : Convex ℝ (orderPolytope P) := by
  intro f hf g hg a b ha hb hab
  rw [mem_orderPolytope] at hf hg ⊢
  refine ⟨fun x ↦ ?_, (hf.2.const_mul ha).add (hg.2.const_mul hb)⟩
  exact convex_Icc (0 : ℝ) 1 (hf.1 x) (hg.1 x) ha hb hab

/-- The chain polytope is convex. -/
theorem convex_chainPolytope [LE P] : Convex ℝ (chainPolytope P) := by
  intro f hf g hg a b ha hb hab
  rw [mem_chainPolytope] at hf hg ⊢
  refine ⟨fun x ↦ convex_Ici (0 : ℝ) (hf.1 x) (hg.1 x) ha hb hab, fun s hs ↦ ?_⟩
  simpa [Finset.sum_add_distrib, Finset.mul_sum] using
    convex_Iic (1 : ℝ) (hf.2 s hs) (hg.2 s hs) ha hb hab

/-- The order polytope lies in the unit cube. -/
theorem orderPolytope_subset_Icc [Preorder P] : orderPolytope P ⊆ Icc 0 1 :=
  fun _ hf ↦ ⟨fun x ↦ ((mem_orderPolytope.1 hf).1 x).1, fun x ↦ ((mem_orderPolytope.1 hf).1 x).2⟩

/-- The chain polytope lies in the unit cube. -/
theorem chainPolytope_subset_Icc [LE P] : chainPolytope P ⊆ Icc 0 1 :=
  fun _ hg ↦ ⟨(mem_chainPolytope.1 hg).1,
    fun x ↦ by simpa using (mem_chainPolytope.1 hg).2 {x} (by simp)⟩

/-- The order polytope is compact, also when the poset is infinite. -/
theorem isCompact_orderPolytope [Preorder P] : IsCompact (orderPolytope P) := by
  refine isCompact_Icc.of_isClosed_subset ?_ orderPolytope_subset_Icc
  rw [show orderPolytope P = {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f} from
    Set.ext fun _ ↦ mem_orderPolytope]
  simp only [Monotone, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun x ↦ ?_).inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun _ ↦ isClosed_le (continuous_apply x) (continuous_apply y))
  exact (isClosed_le continuous_const (continuous_apply x)).inter
    (isClosed_le (continuous_apply x) continuous_const)

/-- The chain polytope is compact, also when the poset is infinite. -/
theorem isCompact_chainPolytope [LE P] : IsCompact (chainPolytope P) := by
  refine isCompact_Icc.of_isClosed_subset ?_ chainPolytope_subset_Icc
  rw [show chainPolytope P = {g | (∀ x, 0 ≤ g x) ∧
      ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1} from
    Set.ext fun _ ↦ mem_chainPolytope]
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
    (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_finsetSum s fun x _ ↦ continuous_apply x) continuous_const)

/-! ### The `0`-`1` points -/

/-- The indicator function of a set lies in the order polytope exactly when the set is an upper
set. -/
@[simp]
theorem indicator_one_mem_orderPolytope_iff [Preorder P] {s : Set P} :
    s.indicator (1 : P → ℝ) ∈ orderPolytope P ↔ IsUpperSet s := by
  classical
  rw [mem_orderPolytope]
  refine ⟨fun h x y hxy hx ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · by_contra hy
    have := h.2 hxy
    norm_num [hx, hy] at this
  · by_cases hx : x ∈ s <;> simp [hx]
  · by_cases hx : x ∈ s
    · simp [hx, h hxy hx]
    · by_cases hy : y ∈ s <;> simp [hx, hy]

/-- The indicator function of a set lies in the chain polytope exactly when the set is an
antichain. -/
@[simp]
theorem indicator_one_mem_chainPolytope_iff [LE P] {s : Set P} :
    s.indicator (1 : P → ℝ) ∈ chainPolytope P ↔ IsAntichain (· ≤ ·) s := by
  classical
  rw [mem_chainPolytope]
  refine ⟨fun h x hx y hy hxy hle ↦ ?_,
    fun h ↦ ⟨fun x ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have := h.2 {x, y} (by simpa using IsChain.pair hle)
    norm_num [Finset.sum_pair hxy, hx, hy] at this
  · by_cases hx : x ∈ s <;> simp [hx]
  · have hcard : (t.filter (· ∈ s)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hxy
      rcases ht hx.1 hy.1 hxy with hle | hle
      exacts [h hx.2 hy.2 hxy hle, h hy.2 hx.2 (Ne.symm hxy) hle]
    simpa [indicator_apply, Finset.sum_ite] using hcard

/-- A `0`-`1` point of a set contained in the unit cube is an extreme point. -/
private theorem indicator_one_mem_extremePoints {S : Set (P → ℝ)} (hS : S ⊆ Icc 0 1) {s : Set P}
    (hs : s.indicator 1 ∈ S) : s.indicator 1 ∈ extremePoints ℝ S := by
  classical
  refine inter_extremePoints_subset_extremePoints_of_subset hS ⟨hs, ?_⟩
  rw [← pi_univ_Icc, extremePoints_pi]
  intro x _
  by_cases hx : x ∈ s <;> simp [hx]

/-! ### Doubling -/

/-- A function with values in `[0, 1]` is a midpoint of its two truncated doubles. -/
private theorem mem_openSegment_double (f : P → ℝ) :
    f ∈ openSegment ℝ (fun x ↦ min (2 * f x) 1) (fun x ↦ max (2 * f x - 1) 0) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun x ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_total (2 * f x) 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

private theorem min_double_mem_orderPolytope [Preorder P] {f : P → ℝ} (hf : f ∈ orderPolytope P) :
    (fun x ↦ min (2 * f x) 1) ∈ orderPolytope P := by
  rw [mem_orderPolytope] at hf
  exact mem_orderPolytope.2 ⟨
    fun x ↦ ⟨le_min (by linarith [(hf.1 x).1]) zero_le_one, min_le_right _ _⟩,
    fun x y hxy ↦ min_le_min_right _ (by linarith [hf.2 hxy])⟩

private theorem max_double_mem_orderPolytope [Preorder P] {f : P → ℝ} (hf : f ∈ orderPolytope P) :
    (fun x ↦ max (2 * f x - 1) 0) ∈ orderPolytope P := by
  rw [mem_orderPolytope] at hf
  exact mem_orderPolytope.2 ⟨
    fun x ↦ ⟨le_max_right _ _, max_le (by linarith [(hf.1 x).2]) zero_le_one⟩,
    fun x y hxy ↦ max_le_max_right _ (by linarith [hf.2 hxy])⟩

/-- A monotone function fixed by truncated doubling is the indicator function of an upper set. -/
private theorem exists_indicator_eq_of_min_double_eq [Preorder P] {f : P → ℝ} (hf : Monotone f)
    (h : (fun x ↦ min (2 * f x) 1) = f) : ∃ U : UpperSet P, (U : Set P).indicator 1 = f := by
  classical
  have h01 (x : P) : f x = 0 ∨ f x = 1 := by
    have hx := congrFun h x
    rcases min_choice (2 * f x) 1 with h' | h' <;> rw [h'] at hx
    exacts [.inl (by linarith), .inr hx.symm]
  have hle (x : P) : f x ≤ 1 := by rcases h01 x with hx | hx <;> simp [hx]
  have hU : IsUpperSet {x | f x = 1} := fun x y hxy hx ↦
    (hle y).antisymm ((mem_ofPred.1 hx).ge.trans (hf hxy))
  refine ⟨⟨_, hU⟩, funext fun x ↦ ?_⟩
  rw [UpperSet.coe_mk]
  rcases h01 x with hx | hx <;> simp [hx]

/-! ### Vertices of the order polytope -/

/-- **Vertices of the order polytope.** The extreme points of the order polytope are the indicator
functions of the upper sets. -/
theorem extremePoints_orderPolytope [Preorder P] :
    extremePoints ℝ (orderPolytope P) =
      range fun U : UpperSet P ↦ (U : Set P).indicator (1 : P → ℝ) := by
  refine Subset.antisymm (fun f hf ↦ ?_) ?_
  · refine exists_indicator_eq_of_min_double_eq (mem_orderPolytope.1 hf.1).2 ?_
    exact (mem_extremePoints_iff_left.1 hf).2 _ (min_double_mem_orderPolytope hf.1) _
      (max_double_mem_orderPolytope hf.1) (mem_openSegment_double f)
  · rintro _ ⟨U, rfl⟩
    exact indicator_one_mem_extremePoints orderPolytope_subset_Icc
      (indicator_one_mem_orderPolytope_iff.2 U.upper)

/-- The order polytope of a finite poset is the convex hull of the indicator functions of the upper
sets. -/
theorem convexHull_indicator_upperSet [Preorder P] [Finite P] :
    convexHull ℝ (range fun U : UpperSet P ↦ (U : Set P).indicator (1 : P → ℝ)) =
      orderPolytope P := by
  have := Fintype.ofFinite P
  rw [← extremePoints_orderPolytope]
  exact isCompact_orderPolytope.convexHull_extremePoints convex_orderPolytope

/-! ### Vertices of the chain polytope -/

/-- Transfer sends the indicator function of an upper set to the indicator function of its set of
minimal elements. -/
theorem transfer_indicator_one [Preorder P] {s : Set P} (hs : IsUpperSet s) :
    transfer (s.indicator 1) = {x | Minimal (· ∈ s) x}.indicator 1 := by
  classical
  funext x
  rw [transfer_apply]
  by_cases h : ∃ y < x, y ∈ s
  · obtain ⟨y, hyx, hy⟩ := h
    have hsup : IsGreatest (insert (0 : ℝ) (s.indicator 1 '' {y | y < x})) 1 := by
      refine ⟨.inr ⟨y, hyx, by simp [hy]⟩, ?_⟩
      rintro _ (rfl | ⟨z, -, rfl⟩)
      · exact zero_le_one
      · by_cases hz : z ∈ s <;> simp [hz]
    have hx : x ∉ {x | Minimal (· ∈ s) x} := fun hx ↦ hx.not_prop_of_lt hyx hy
    rw [hsup.csSup_eq, indicator_of_mem (hs hyx.le hy), indicator_of_notMem hx, Pi.one_apply,
      sub_self]
  · push Not at h
    have hsup : insert (0 : ℝ) (s.indicator 1 '' {y | y < x}) ⊆ {0} := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      exacts [rfl, indicator_of_notMem (h z hz) _]
    have hmin : Minimal (· ∈ s) x ↔ x ∈ s :=
      minimal_iff_forall_lt.trans (and_iff_left fun y hy ↦ h y hy)
    rw [(insert_nonempty _ _).subset_singleton_iff.1 hsup, csSup_singleton, sub_zero]
    simp only [indicator_apply, mem_ofPred_eq, hmin]

/-- On a finite poset, transfer commutes with a continuous increasing change of values fixing `0`,
applied separately to the two terms of its definition. -/
private theorem transfer_comp_apply [Finite P] [LT P] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hc : Continuous φ) (h0 : φ 0 = 0) (f : P → ℝ) (x : P) :
    transfer (fun y ↦ φ (f y)) x = φ (f x) - φ (sSup (insert 0 (f '' {y | y < x}))) := by
  rw [transfer_apply, hφ.map_csSup_of_continuousAt hc.continuousAt (insert_nonempty _ _)
    (toFinite _).bddAbove, image_insert_eq, h0, image_image]

/-- Transfer respects the decomposition of a function into its two truncated doubles. -/
private theorem transfer_mem_openSegment_double [Finite P] [LT P] (f : P → ℝ) :
    transfer f ∈ openSegment ℝ (transfer fun x ↦ min (2 * f x) 1)
      (transfer fun x ↦ max (2 * f x - 1) 0) := by
  -- Apply the decomposition of values to `f x` and to the supremum subtracted from it.
  obtain ⟨a, b, ha, hb, hab, h⟩ := mem_openSegment_double (id : ℝ → ℝ)
  refine ⟨a, b, ha, hb, hab, funext fun x ↦ ?_⟩
  have hx := congrFun h (f x)
  have hm := congrFun h (sSup (insert 0 (f '' {y | y < x})))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq] at hx hm ⊢
  rw [transfer_comp_apply (φ := fun t ↦ min (2 * t) 1)
      (fun s t hst ↦ min_le_min_right _ (by linarith)) (by fun_prop) (by simp),
    transfer_comp_apply (φ := fun t ↦ max (2 * t - 1) 0)
      (fun s t hst ↦ max_le_max_right _ (by linarith)) (by fun_prop) (by simp), transfer_apply]
  linear_combination hx - hm

section PartialOrder

variable [PartialOrder P] [Finite P]

/-- Transfer maps the vertices of the order polytope onto the vertices of the chain polytope. -/
theorem image_transfer_extremePoints_orderPolytope :
    transfer '' extremePoints ℝ (orderPolytope P) = extremePoints ℝ (chainPolytope P) := by
  refine Subset.antisymm ?_ fun g hg ↦ ?_
  · rw [extremePoints_orderPolytope]
    rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
    dsimp only
    rw [transfer_indicator_one U.upper]
    exact indicator_one_mem_extremePoints chainPolytope_subset_Icc
      (indicator_one_mem_chainPolytope_iff.2 (setOfPred_minimal_antichain _))
  · have hf := inverseTransfer_mem_orderPolytope hg.1
    refine ⟨inverseTransfer g, ?_, transfer_inverseTransfer g⟩
    rw [extremePoints_orderPolytope]
    refine exists_indicator_eq_of_min_double_eq (mem_orderPolytope.1 hf).2
      (transfer_injective ?_)
    rw [transfer_inverseTransfer]
    refine (mem_extremePoints_iff_left.1 hg).2 _
      (transfer_mem_chainPolytope (min_double_mem_orderPolytope hf)) _
      (transfer_mem_chainPolytope (max_double_mem_orderPolytope hf)) ?_
    simpa using transfer_mem_openSegment_double (inverseTransfer g)

/-- **Vertices of the chain polytope.** The extreme points of the chain polytope of a finite poset
are the indicator functions of the antichains. -/
theorem extremePoints_chainPolytope :
    extremePoints ℝ (chainPolytope P) =
      range fun A : {s : Set P // IsAntichain (· ≤ ·) s} ↦ (A : Set P).indicator (1 : P → ℝ) := by
  rw [← image_transfer_extremePoints_orderPolytope, extremePoints_orderPolytope, ← range_comp,
    ← (upperSetEquivAntichains P).surjective.range_comp]
  refine congrArg range (funext fun U ↦ ?_)
  simp only [Function.comp_apply]
  rw [transfer_indicator_one U.upper]
  congr 1
  ext x
  simp

/-- The chain polytope of a finite poset is the convex hull of the indicator functions of the
antichains. -/
theorem convexHull_indicator_antichain :
    convexHull ℝ (range fun A : {s : Set P // IsAntichain (· ≤ ·) s} ↦
      (A : Set P).indicator (1 : P → ℝ)) = chainPolytope P := by
  have := Fintype.ofFinite P
  rw [← extremePoints_chainPolytope]
  exact isCompact_chainPolytope.convexHull_extremePoints convex_chainPolytope

/-- The order and chain polytopes of a finite poset have equally many vertices. -/
theorem ncard_extremePoints_chainPolytope :
    (extremePoints ℝ (chainPolytope P)).ncard = (extremePoints ℝ (orderPolytope P)).ncard := by
  rw [← image_transfer_extremePoints_orderPolytope, ncard_image_of_injective _ transfer_injective]

end PartialOrder

end TauCeti
