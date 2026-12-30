/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Cell.Connected
import TauCeti.ModelTheory.OMinimal.Cell.Fiber
import TauCeti.ModelTheory.OMinimal.Monotonicity
import TauCeti.ModelTheory.OMinimal.Topology
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Topology.Frontier
import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# The cell decomposition theorem

Let `S` be an o-minimal structure on a nonempty dense linear order `R` without endpoints. Finitely
many definable subsets of `Rⁿ` are unions of cells of one cell decomposition of `Rⁿ`, and the
decomposition can be chosen so that a given definable map is continuous on each of its cells
contained in the domain of the map. The finite fibres of a definable subset of `Rⁿ⁺¹` over `Rⁿ` have
bounded cardinality.

As a consequence a definable set with empty interior is nowhere dense, the frontier of a definable
set is nowhere dense, and a function definable on `A` is continuous at the points of `A` off a
nowhere dense set.

## Main results

* `TauCeti.OMinimalStructure.exists_isCellDecomposition`: finitely many definable sets are
  partitioned by one cell decomposition.
* `TauCeti.OMinimalStructure.Definable.exists_isCellDecomposition_fiber`: a definable set in
  `Rᵐ⁺ⁿ` is a finite union of permuted cells whose projections belong to a common cell
  decomposition of `Rᵐ` and whose fibres over those projections are cells of constant dimension.
* `TauCeti.OMinimalStructure.exists_isCellDecomposition_continuousOn`: the decomposition can be
  chosen so that a given definable map is continuous on the cells in its domain.
* `TauCeti.OMinimalStructure.exists_ncard_le`: uniform finiteness.
* `TauCeti.OMinimalStructure.Definable.isNowhereDense_setOf_infinite`: if the slices of a definable
  subset of `Rⁿ⁺¹` at all heights are nowhere dense, its fibres over `Rⁿ` are finite off a nowhere
  dense set.
* `TauCeti.OMinimalStructure.Definable.isNowhereDense_iff`,
  `TauCeti.OMinimalStructure.Definable.isNowhereDense_frontier`,
  `TauCeti.OMinimalStructure.DefinableFunOn.isNowhereDense_setOf_not_continuousAt`: a definable set
  is nowhere dense exactly when its interior is empty, and the frontier of a definable set and the
  points of `A` at which a function definable on `A` is discontinuous are nowhere dense.

## Proof outline

The statements are proved together by induction on `n`, as in van den Dries. The arguments at a
generic point of `Rⁿ` are organised here around nowhere dense sets. Assume decompositions exist in
`Rⁿ` and definable functions on `Rⁿ` are piecewise continuous. Then definable subsets of `Rⁿ` with
empty interior are nowhere dense. The main tool is an exchange of quantifiers, proved here from
these assumptions (it holds unconditionally once the induction is complete, which is
`Definable.isNowhereDense_setOf_infinite`): if `W ⊆ Rⁿ⁺¹` is definable and `{x | (t, x) ∈ W}` is
nowhere dense for each `t`, then `{t | (t, x) ∈ W}` is finite for all `x` off a nowhere dense set.
So for generic `x` and all but finitely many `t`, a definable condition on `(t, x)` does not change
when `x` varies a little. This gives in turn:

* for a definable `Y ⊆ Rⁿ⁺¹` with finite fibres, the number of points in the fibre is locally
  constant off a nowhere dense set, hence constant on the open cells of a decomposition that
  partitions this set, and by induction on the dimension of cells it is bounded;
* `Y` is then the union of the graphs of definable stacks over a decomposition of `Rⁿ`, and applying
  this to the fibrewise frontiers of given sets decomposes `Rⁿ⁺¹`;
* a definable function on `Rⁿ⁺¹` is continuous at some point of every nonempty open set, since at a
  generic point it is separately continuous, and monotone or antitone in coordinate `0`. Hence it is
  continuous on the open cells of a decomposition that partitions its set of continuity points, and
  on the other cells one uses the induction hypothesis in a coordinate chart.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] {S : OMinimalStructure R} {n : ℕ}

/-- The vertical fibre over `x` of a subset of `Rⁿ⁺¹`. -/
private abbrev fiber (Y : Set (Fin (n + 1) → R)) (x : Fin n → R) : Set R :=
  {t | (Fin.cons t x : Fin (n + 1) → R) ∈ Y}

/-- In `Rⁿ⁺²` it is a definable condition that coordinate `0` lies in the fibre of a definable
subset of `Rⁿ⁺¹` over the last `n` coordinates. -/
private theorem Definable.setOf_mem_fiber {Y : Set (Fin (n + 1) → R)} (hY : S.Definable (n + 1) Y) :
    S.Definable (n + 1 + 1) {z | z 0 ∈ fiber Y (Fin.tail (Fin.tail z))} := by
  simpa only [mem_ofPred_eq, Fin.tail_def, Function.comp_def] using
    hY.setOf_cons_comp_mem 0 fun j => j.succ.succ

/-- If the fibres of a definable set are lower sets, there is a definable function `g` on `Rⁿ` such
that each fibre that is neither empty nor everything is, up to its end point, the set of points
below the value of `g`. -/
private theorem Definable.exists_cut [Nonempty R] {J : Set (Fin (n + 1) → R)}
    (hJ : S.Definable (n + 1) J) (hlow : ∀ x, IsLowerSet (fiber J x)) :
    ∃ g : (Fin n → R) → R, S.DefinableFunOn g univ ∧
      ∀ x, (fiber J x).Nonempty → fiber J x ≠ univ → Iio (g x) ⊆ fiber J x ∧
        ∀ t ∈ fiber J x, t ≤ g x := by
  -- The value of `g` is the least upper bound of the fibre.
  let G : Set (Fin (n + 1) → R) := {z | ∀ s, s ∈ fiber J (Fin.tail z) → s ≤ z 0}
  have hG : S.Definable (n + 1) G := by
    simpa only [G, mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] using
      (hJ.setOf_mem_fiber.setOf_imp (S.definable_setOf_le 0 1)).forall_cons
  have hGx (x : Fin n → R) : fiber G x = upperBounds (fiber J x) := by
    ext t
    simp [G, upperBounds]
  obtain ⟨g, hg, hleast⟩ := hG.exists_isLeast_fiber
  refine ⟨g, hg, fun x hx hne => ?_⟩
  obtain ⟨t, ht⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have hlub : IsLUB (fiber J x) (g x) := by
    have h : (∃ t, IsLeast (fiber G x) t) → IsLeast (fiber G x) (g x) := hleast x
    rw [hGx] at h
    exact h ((hJ.setOf_cons_mem x).exists_isLUB hx
      ⟨t, fun s hs => le_of_not_ge fun h => ht (hlow x h hs)⟩)
  refine ⟨fun s hs => ?_, hlub.1⟩
  obtain ⟨u, hu, hsu, -⟩ := hlub.exists_between hs
  exact hlow x hsu.le hu

variable [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R] [NoMaxOrder R]

/-- Let `A` be an infinite definable subset of the line, and call `u` a *start* if `A` contains all
points above and near `u`. Each point `t` of some nonempty open interval lies above a start, and
each point `s ≤ t` that lies above a start belongs to `A`. -/
private theorem Definable.exists_Ioo_first {A : Set R} (hA : S.Definable 1 {x | x 0 ∈ A})
    (hinf : A.Infinite) :
    ∃ d e, d < e ∧ ∀ t ∈ Ioo d e, (∃ s < t, ∀ᶠ u in 𝓝[>] s, u ∈ A) ∧
      ∀ s ≤ t, (∃ r < s, ∀ᶠ u in 𝓝[>] r, u ∈ A) → s ∈ A := by
  classical
  obtain ⟨F, hF⟩ := hA.exists_finset_forall_subset_or_disjoint
  have hne : {t | ∀ᶠ u in 𝓝[>] t, u ∈ A}.Nonempty := by
    obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.1 fun h => hinf (hA.finite_of_interior_eq_empty h)
    exact ⟨p, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hp)⟩
  -- Choose a start `d` with the fewest points of the exceptional set `F` below it.
  obtain ⟨d, hd, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun t => ∀ᶠ u in 𝓝[>] t, u ∈ A) (fun t => (F.filter (· ≤ t)).card) hne
  obtain ⟨e, hde, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hd
  refine ⟨d, e, hde, fun t ht => ⟨⟨d, ht.1, hd⟩, fun s hst ⟨r, hrs, hr⟩ => ?_⟩⟩
  rcases lt_or_ge d s with hds | hsd
  · exact he ⟨hds, hst.trans_lt ht.2⟩
  have hsub : F.filter (· ≤ r) ⊆ F.filter (· ≤ d) :=
    Finset.monotone_filter_right F fun _ _ h => h.trans (hrs.le.trans hsd)
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin hr (Finset.card_le_card hsub))
  have hdisj : Disjoint (Ioc r d) (F : Set R) := disjoint_left.2 fun q hq hqF => hq.1.not_ge
    (Finset.mem_filter.1 (heq.symm ▸ Finset.mem_filter.2 ⟨hqF, hq.2⟩ : q ∈ F.filter (· ≤ r))).2
  refine (hF _ ordConnected_Ioc hdisj).resolve_right (fun h => ?_) ⟨hrs, hsd⟩
  obtain ⟨u, hu, hur⟩ := (hr.and (Ioc_mem_nhdsGT (hrs.trans_le hsd))).exists
  exact disjoint_left.1 h hur hu

variable [Nonempty R] [NoMinOrder R]

/-! ### The induction hypotheses and their first consequences -/

/-- Finitely many definable subsets of `Rⁿ` are partitioned by a cell decomposition. -/
private def HasDecompositions (S : OMinimalStructure R) (n : ℕ) : Prop :=
  ∀ 𝒜 : Set (Set (Fin n → R)), 𝒜.Finite → (∀ A ∈ 𝒜, S.Definable n A) →
    ∃ 𝒟, S.IsCellDecomposition n 𝒟 ∧ ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A

/-- Each definable function on `Rⁿ` is continuous on the members of a finite definable cover. -/
private def HasContinuousCovers (S : OMinimalStructure R) (n : ℕ) : Prop :=
  ∀ f : (Fin n → R) → R, S.DefinableFunOn f univ → ∃ 𝒯 : Set (Set (Fin n → R)), 𝒯.Finite ∧
    (∀ T ∈ 𝒯, S.Definable n T ∧ ContinuousOn f T) ∧ ⋃₀ 𝒯 = univ

/-- If all fibres over `Rⁿ` of a definable subset of `Rⁿ⁺¹` are finite, their cardinality is
bounded. -/
private def HasBoundedFibers (S : OMinimalStructure R) (n : ℕ) : Prop :=
  ∀ Y : Set (Fin (n + 1) → R), S.Definable (n + 1) Y → (∀ x, (fiber Y x).Finite) →
    ∃ N : ℕ, ∀ x, (fiber Y x).encard ≤ N

/-- If decompositions exist, a definable set with empty interior is nowhere dense: it is a union of
cells of lower dimension. -/
private theorem HasDecompositions.isNowhereDense (hI : S.HasDecompositions n)
    {s : Set (Fin n → R)} (hs : S.Definable n s) (h : interior s = ∅) : IsNowhereDense s := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := hI {s} (finite_singleton s) (by simpa using hs)
  have := (h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ s))).to_subtype
  rw [← h𝒟.sUnion_sep_subset fun C hC => hsub C hC s rfl, sUnion_eq_iUnion]
  refine IsNowhereDense.iUnion fun ⟨C, hC, hCs⟩ => ?_
  obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC
  refine hd.isNowhereDense (hd.dim_le.lt_of_ne ?_)
  rintro rfl
  exact (hd.nonempty.mono (interior_maximal hCs hd.isOpen)).ne_empty h

/-- If decompositions exist, the frontier of a definable set is nowhere dense. -/
private theorem HasDecompositions.isNowhereDense_frontier (hI : S.HasDecompositions n)
    {s : Set (Fin n → R)} (hs : S.Definable n s) : IsNowhereDense (frontier s) := by
  -- `s` is the union of its interior and of a definable set with empty interior.
  have h : IsNowhereDense (s \ interior s) := by
    refine hI.isNowhereDense (hs.diff hs.interior) (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  have h' := (isOpen_interior (s := s)).isNowhereDense_frontier.frontier_union
    (h.closure.mono frontier_subset_closure)
  rwa [union_sdiff_cancel interior_subset] at h'

/-- A definable function that is continuous on the members of a finite definable cover is continuous
off the frontiers of these members, hence off a nowhere dense set. -/
private theorem HasDecompositions.isNowhereDense_setOf_not_continuousAt
    (hI : S.HasDecompositions n) (hII : S.HasContinuousCovers n) {f : (Fin n → R) → R}
    (hf : S.DefinableFunOn f univ) : IsNowhereDense {x | ¬ ContinuousAt f x} := by
  obtain ⟨𝒯, hfin, h𝒯, hcov⟩ := hII f hf
  refine (IsNowhereDense.biUnion (u := hfin.toFinset) (f := frontier) fun T hT =>
    hI.isNowhereDense_frontier (h𝒯 T (hfin.mem_toFinset.1 hT)).1).mono fun x hx => ?_
  obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
  refine mem_iUnion₂.2 ⟨T, hfin.mem_toFinset.2 hT, (mem_frontier_iff_notMem_interior hxT).2 ?_⟩
  exact fun h => hx ((h𝒯 T hT).2.continuousAt (mem_interior_iff_mem_nhds.1 h))

/-! ### Exchange of quantifiers -/

/-- If the fibres of a definable `J` are lower sets, then for `a` off a nowhere dense set the
condition `(t, x) ∈ J` does not depend on `x` near `a`, unless `t` is the end point of the fibre
over `a`. -/
private theorem Definable.exists_eventually_mem_iff_of_isLowerSet (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {J : Set (Fin (n + 1) → R)} (hJ : S.Definable (n + 1) J)
    (hlow : ∀ x, IsLowerSet (fiber J x)) :
    ∃ N : Set (Fin n → R), IsNowhereDense N ∧ ∀ a ∉ N, ∀ t ∉ frontier (fiber J a),
      ∀ᶠ x in 𝓝 a, t ∈ fiber J x ↔ t ∈ fiber J a := by
  obtain ⟨g, hg, hgJ⟩ := hJ.exists_cut hlow
  let U₁ : Set (Fin n → R) := {x | ∀ t : R, (Fin.cons t x : Fin (n + 1) → R) ∈ J}
  let U₀ : Set (Fin n → R) := {x | ∃ t : R, (Fin.cons t x : Fin (n + 1) → R) ∈ J}
  have hU₁ : S.Definable n U₁ := Definable.forall_cons (p := (· ∈ J)) hJ
  have hU₀ : S.Definable n U₀ := Definable.exists_cons (p := (· ∈ J)) hJ
  refine ⟨frontier U₁ ∪ frontier U₀ ∪ {x | ¬ ContinuousAt g x},
    ((hI.isNowhereDense_frontier hU₁).union (hI.isNowhereDense_frontier hU₀)).union
      (hI.isNowhereDense_setOf_not_continuousAt hII hg), fun a ha t ht => ?_⟩
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at ha
  obtain ⟨⟨ha₁, ha₀⟩, hag⟩ := ha
  rw [notMem_frontier_iff_eventually] at ha₁ ha₀
  by_cases h₁ : a ∈ U₁
  · filter_upwards [ha₁] with x hx using iff_of_true (hx.2 h₁ t) (h₁ t)
  by_cases h₀ : a ∈ U₀
  swap
  · filter_upwards [ha₀] with x hx using
      iff_of_false (fun h => h₀ (hx.1 ⟨t, h⟩)) fun h => h₀ ⟨t, h⟩
  have hcut {x : Fin n → R} (hx₁ : x ∉ U₁) (hx₀ : x ∈ U₀) :=
    hgJ x hx₀ fun h => hx₁ fun t => h.superset (mem_univ t)
  obtain ⟨hlt, hgt⟩ := hcut h₁ h₀
  rcases lt_trichotomy t (g a) with h | rfl | h
  · filter_upwards [ha₁, ha₀, hag.eventually_const_lt h] with x hx₁ hx₀ hxt
      using iff_of_true ((hcut (mt hx₁.1 h₁) (hx₀.2 h₀)).1 hxt) (hlt h)
  · refine absurd ⟨mem_closure_iff_frequently.2
      ((frequently_lt_nhds (g a)).mono fun s hs => hlt hs), fun h => ?_⟩ ht
    obtain ⟨s, hs, hsJ⟩ := ((frequently_gt_nhds (g a)).and_eventually
      (mem_interior_iff_mem_nhds.1 h)).exists
    exact (hgt s hsJ).not_gt hs
  · filter_upwards [ha₁, ha₀, hag.eventually_lt_const h] with x hx₁ hx₀ hxt using iff_of_false
      (fun h => ((hcut (mt hx₁.1 h₁) (hx₀.2 h₀)).2 t h).not_gt hxt) fun h' => (hgt t h').not_gt h

/-- **Exchange of quantifiers**, from the induction hypotheses: if `{x | (t, x) ∈ W}` is nowhere
dense for each `t`, then `{t | (t, x) ∈ W}` is finite for all `x` off a nowhere dense set. -/
private theorem HasDecompositions.isNowhereDense_setOf_infinite (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {W : Set (Fin (n + 1) → R)} (hW : S.Definable (n + 1) W)
    (h : ∀ t, IsNowhereDense {x | t ∈ fiber W x}) :
    IsNowhereDense {x | (fiber W x).Infinite} := by
  refine hI.isNowhereDense hW.setOf_infinite ?_
  -- `K` consists of the points above a start of a fibre, `J` of the points `t` such that each point
  -- of `K` up to `t` lies in `W`. So `J ∩ K ⊆ W`, and the fibres of `J` and `Kᶜ` are lower sets.
  let D : Set (Fin (n + 1) → R) := {z | ∀ᶠ u in 𝓝[>] (z 0), u ∈ fiber W (Fin.tail z)}
  have hD : S.Definable (n + 1) D := Definable.setOf_eventually_nhdsGT
    (P := fun z u => u ∈ fiber W (Fin.tail z)) hW.setOf_mem_fiber 0
  let K : Set (Fin (n + 1) → R) := {z | ∃ s, s < z 0 ∧ s ∈ fiber D (Fin.tail z)}
  have hK : S.Definable (n + 1) K := by
    simpa only [K, mem_inter_iff, mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] using
      ((S.definable_setOf_lt 0 1).inter hD.setOf_mem_fiber).exists_cons
  let J : Set (Fin (n + 1) → R) :=
    {z | ∀ s, s ≤ z 0 → s ∈ fiber K (Fin.tail z) → s ∈ fiber W (Fin.tail z)}
  have hJ : S.Definable (n + 1) J := by
    simpa only [J, mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] using
      ((S.definable_setOf_le 0 1).setOf_imp
        (hK.setOf_mem_fiber.setOf_imp hW.setOf_mem_fiber)).forall_cons
  have hKx (x : Fin n → R) (t : R) : t ∈ fiber K x ↔ ∃ s < t, s ∈ fiber D x := by simp [K]
  have hJx (x : Fin n → R) (t : R) :
      t ∈ fiber J x ↔ ∀ s ≤ t, s ∈ fiber K x → s ∈ fiber W x := by simp [J]
  obtain ⟨N₁, hN₁, h₁⟩ := hJ.exists_eventually_mem_iff_of_isLowerSet hI hII
    fun x t s hst ht => (hJx x s).2 fun r hr => (hJx x t).1 ht r (hr.trans hst)
  obtain ⟨N₂, hN₂, h₂⟩ := hK.compl.exists_eventually_mem_iff_of_isLowerSet hI hII
    fun x t s hst ht hs => ht <| let ⟨r, hr, hrD⟩ := (hKx x s).1 hs
      (hKx x t).2 ⟨r, hr.trans_le hst, hrD⟩
  by_contra hne
  obtain ⟨a, ha, haN⟩ := (hN₁.union hN₂).exists_mem_notMem isOpen_interior
    (ne_empty_iff_nonempty.1 hne)
  obtain ⟨d, e, hde, hI⟩ := (hW.setOf_cons_mem a).exists_Ioo_first (interior_subset ha)
  obtain ⟨t, ht, htF⟩ := (Ioo_infinite hde).exists_notMem_finite
    ((Definable.finite_frontier (A := fiber J a) (hJ.setOf_cons_mem a)).union
      (Definable.finite_frontier (A := fiber Kᶜ a) (hK.compl.setOf_cons_mem a)))
  rw [mem_union, not_or] at haN htF
  have hKa (s : R) : s ∈ fiber K a ↔ ∃ r < s, ∀ᶠ u in 𝓝[>] r, u ∈ fiber W a := by
    simp [hKx, D]
  have htK : t ∈ fiber K a := (hKa t).2 (hI t ht).1
  have htJ : t ∈ fiber J a := (hJx a t).2 fun s hs hsK => (hI t ht).2 s hs ((hKa s).1 hsK)
  refine notMem_empty a ((h t).subset
    (interior_mono subset_closure (mem_interior_iff_mem_nhds.2 ?_)))
  filter_upwards [h₁ a haN.1 t htF.1, h₂ a haN.2 t htF.2] with x hxJ hxK
  exact (hJx x t).1 (hxJ.2 htJ) t le_rfl (not_not.1 fun h => hxK.1 h htK)

/-- For `a` off a nowhere dense set and all but finitely many `t`, the point `a` is not on the
frontier of the slice `{x | (t, x) ∈ V}` of a definable set `V`. -/
private theorem Definable.exists_forall_finite_frontier (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {V : Set (Fin (n + 1) → R)} (hV : S.Definable (n + 1) V) :
    ∃ N : Set (Fin n → R), S.Definable n N ∧ IsNowhereDense N ∧ ∀ a ∉ N,
      {t | a ∈ frontier {x | t ∈ fiber V x}}.Finite := by
  have hW : S.Definable (n + 1) {z | Fin.tail z ∈ frontier {x | z 0 ∈ fiber V x}} := by
    simpa only [Fin.tail_def, Function.comp_def] using
      Definable.setOf_mem_frontier (P := fun z x => z 0 ∈ fiber V x)
        (hV.setOf_cons_comp_mem (Fin.castAdd n 0) (Fin.natAdd (n + 1))) Fin.succ
  refine ⟨_, hW.setOf_infinite, hI.isNowhereDense_setOf_infinite hII hW fun t => ?_,
    fun a ha => by simpa using ha⟩
  simpa using hI.isNowhereDense_frontier (hV.setOf_cons_const t)

/-- For `a` off a nowhere dense set, all but finitely many `t`, and then all but finitely many `s`,
the point `a` is not on the frontier of the slice `{x | (s, t, x) ∈ V}` of a definable set `V`. -/
private theorem Definable.exists_forall_finite_infinite_frontier (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {V : Set (Fin (n + 1 + 1) → R)}
    (hV : S.Definable (n + 1 + 1) V) :
    ∃ N : Set (Fin n → R), S.Definable n N ∧ IsNowhereDense N ∧ ∀ a ∉ N,
      {t : R | {s | a ∈ frontier {x | s ∈ fiber V (Fin.cons t x)}}.Infinite}.Finite := by
  have hW : S.Definable (n + 1 + 1) {z | Fin.tail (Fin.tail z) ∈
      frontier {x | z 0 ∈ fiber V (Fin.cons (z 1) x)}} := by
    have h := hV.setOf_cons_comp_mem (Fin.castAdd n 0)
      (Fin.cons (Fin.castAdd n 1) (Fin.natAdd (n + 1 + 1)))
    simp only [Fin.comp_cons] at h
    simpa only [Fin.tail_def, Function.comp_def] using Definable.setOf_mem_frontier
      (P := fun z x => z 0 ∈ fiber V (Fin.cons (z 1) x)) h fun j => j.succ.succ
  refine ⟨_, hW.setOf_infinite.setOf_infinite,
    hI.isNowhereDense_setOf_infinite hII hW.setOf_infinite fun t => ?_,
    fun a ha => by simpa using ha⟩
  have hVt : S.Definable (n + 1) {z | z 0 ∈ fiber V (Fin.cons t (Fin.tail z))} := by
    have h : S.Definable (n + 1 + 1)
        {z | z 1 ∈ fiber V (Fin.cons (z 0) (z ∘ fun j => j.succ.succ))} := by
      simpa only [Fin.comp_cons, fiber, mem_ofPred_eq] using
        hV.setOf_cons_comp_mem 1 (Fin.cons 0 fun j => j.succ.succ)
    simpa [Fin.tail_def, Function.comp_def] using h.setOf_cons_const t
  obtain ⟨N, -, hN, h⟩ := hVt.exists_forall_finite_frontier hI hII
  exact hN.mono fun x hx => by_contra fun hxN => hx (by simpa using h x hxN)

/-! ### Uniform finiteness -/

omit [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R] [NoMaxOrder R] [Nonempty R]
  [NoMinOrder R] in
/-- For a definable `Y ⊆ Rⁿ⁺¹`, it is a definable condition on `(s, t, x)` that the fibre over `x`
has exactly one point in `(t, s]`. -/
private theorem Definable.setOf_encard_inter_Ioc_eq_one {Y : Set (Fin (n + 1) → R)}
    (hY : S.Definable (n + 1) Y) :
    S.Definable (n + 1 + 1)
      {z | (fiber Y (Fin.tail (Fin.tail z)) ∩ Ioc (z 1) (z 0)).encard = 1} := by
  have h := Definable.setOf_encard_eq (s := {w : Fin (n + 1 + 1 + 1) → R |
    (Fin.cons (w 0) (w ∘ fun j => j.succ.succ.succ) : Fin (n + 1) → R) ∈ Y ∧
      w (Fin.succ 1) < w 0 ∧ w 0 ≤ w 1})
      ((hY.setOf_cons_comp_mem 0 _).inter
        ((S.definable_setOf_lt (Fin.succ 1) 0).inter (S.definable_setOf_le 0 1))) 1
  simpa only [mem_ofPred_eq, Function.comp_def, Fin.cons_zero, Fin.cons_one, Fin.cons_succ,
    Nat.cast_one, Fin.tail_def, inter_def, mem_Ioc] using h

/-- If all fibres over `Rⁿ` of a definable subset of `Rⁿ⁺¹` are finite, their number of points is
locally constant off a nowhere dense set. -/
private theorem Definable.exists_eventually_encard_eq (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {Y : Set (Fin (n + 1) → R)} (hY : S.Definable (n + 1) Y)
    (hfin : ∀ x, (fiber Y x).Finite) :
    ∃ N : Set (Fin n → R), S.Definable n N ∧ IsNowhereDense N ∧ ∀ a ∉ N, ∀ᶠ x in 𝓝 a,
      (fiber Y x).encard = (fiber Y a).encard := by
  have hlow : S.Definable (n + 1) {z | ∃ s, s ≤ z 0 ∧ s ∈ fiber Y (Fin.tail z)} := by
    simpa only [mem_inter_iff, mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] using
      ((S.definable_setOf_le 0 1).inter hY.setOf_mem_fiber).exists_cons
  have hup : S.Definable (n + 1) {z | ∃ s, z 0 < s ∧ s ∈ fiber Y (Fin.tail z)} := by
    simpa only [mem_inter_iff, mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] using
      ((S.definable_setOf_lt 1 0).inter hY.setOf_mem_fiber).exists_cons
  have hone := hY.setOf_encard_inter_Ioc_eq_one
  obtain ⟨N₀, hN₀, hN₀', h₀⟩ := hlow.exists_forall_finite_frontier hI hII
  obtain ⟨N₁, hN₁, hN₁', h₁⟩ := hup.exists_forall_finite_frontier hI hII
  obtain ⟨N₂, hN₂, hN₂', h₂⟩ := hone.exists_forall_finite_infinite_frontier hI hII
  refine ⟨N₀ ∪ N₁ ∪ N₂, (hN₀.union hN₁).union hN₂, (hN₀'.union hN₁').union hN₂', fun a ha => ?_⟩
  simp only [mem_union, not_or] at ha
  -- For generic `t`, the number of points above `t` is constant near `a`.
  have hcount := eventually_encard_inter_Ioi_eq (l := 𝓝 a) (F := fiber Y) (hfin a)
    ((h₁ a ha.1.2).eventually_cofinite_notMem.mono fun t ht hta => ?_)
    ((h₂ a ha.2).eventually_cofinite_notMem.mono fun t ht =>
      (not_infinite.1 ht).eventually_cofinite_notMem.mono fun s hs h => ?_)
  rotate_left
  · have h := notMem_frontier_iff_eventually.1 ht
    simp only [mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons] at h
    filter_upwards [h] with x hx
    refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
    obtain ⟨r, hr, hr'⟩ := hx.1 ⟨s, hs.2, hs.1⟩
    exact hta.subset ⟨hr', hr⟩
  · have h' := notMem_frontier_iff_eventually.1 hs
    simp only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_one, Fin.tail_cons] at h'
    exact h'.mono fun x hx => hx.2 h
  -- Choose such a `t` below all points of the fibre over `a`.
  obtain ⟨b, hb⟩ := (hfin a).bddBelow
  obtain ⟨t, htb, ht⟩ := (Iio_infinite b).exists_notMem_finite
    ((h₀ a ha.1.1).union (eventually_cofinite.1 hcount))
  rw [mem_union, not_or, mem_ofPred_eq (p := fun t => ¬ _), not_not] at ht
  have hIoi {x : Fin n → R} (hx : ¬ ∃ s ≤ t, s ∈ fiber Y x) : fiber Y x ∩ Ioi t = fiber Y x :=
    inter_eq_left.2 fun s hs => not_le.1 fun hst => hx ⟨s, hst, hs⟩
  have hta : ¬ ∃ s ≤ t, s ∈ fiber Y a := fun ⟨s, hst, hs⟩ => ((hb hs).trans hst).not_gt htb
  have hnear := notMem_frontier_iff_eventually.1 ht.1
  simp only [mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons] at hnear
  filter_upwards [hnear, ht.2] with x hx hx'
  rwa [hIoi hta, hIoi (mt hx.1 hta)] at hx'

omit [DenselyOrdered R] [NoMaxOrder R] [Nonempty R] [NoMinOrder R] in
/-- For definable sets all of whose fibres are finite, bounds for the fibres over `Rᵈ` give bounds
for the fibres over a cell of dimension `d` in `Rⁿ`. -/
private theorem HasBoundedFibers.exists_encard_le_of_isCell {d : ℕ} (h : S.HasBoundedFibers d)
    {C : Set (Fin n → R)} (hC : S.IsCell n d C) {Y : Set (Fin (n + 1) → R)}
    (hY : S.Definable (n + 1) Y) (hfin : ∀ x, (fiber Y x).Finite) :
    ∃ N : ℕ, ∀ x ∈ C, (fiber Y x).encard ≤ N := by
  obtain ⟨ι, -, hE, -, g, hg, -, hgC⟩ := hC.exists_isOpen_image_comp
  obtain ⟨N, hN⟩ := h _ (((definableFunOn_apply hE.definable.setOf_tail_mem
    0).definableMapOn_finCons hg.comp_tail).definable_inter_preimage hY) fun y =>
      (hfin (g y)).subset fun t ht => by simpa using ht.2
  refine ⟨N, fun x hx => le_of_eq_of_le ?_ (hN (x ∘ ι))⟩
  congr 1
  ext t
  simpa [hgC x hx] using fun _ => ⟨x, hx, rfl⟩

omit [Nonempty R] in
/-- Let all fibres of a definable set be finite. If their number of points is locally constant at
each point of a cell, then it is constant on the cell. -/
private theorem IsCell.encard_fiber_eq {d : ℕ} {C : Set (Fin n → R)} (hC : S.IsCell n d C)
    {Y : Set (Fin (n + 1) → R)} (hY : S.Definable (n + 1) Y) (hfin : ∀ x, (fiber Y x).Finite)
    (hloc : ∀ a ∈ C, ∀ᶠ x in 𝓝 a, (fiber Y x).encard = (fiber Y a).encard) {x y : Fin n → R}
    (hx : x ∈ C) (hy : y ∈ C) : (fiber Y x).encard = (fiber Y y).encard := by
  obtain ⟨k, hk⟩ := (hfin y).exists_encard_eq_coe
  let U : Set (Fin n → R) := {x | (fiber Y x).encard = k}
  have hU : S.Definable n U := hY.setOf_encard_eq k
  have hopen : IsLocallyConstant fun x : C => (fiber Y x).encard :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      continuous_subtypeVal.continuousAt.eventually (hloc x x.property)
  rw [hk]
  exact (hC.subset_or_subset hU (V := Uᶜ) (hopen {(k : ℕ∞)}) (hopen {(k : ℕ∞)}ᶜ) (by simp)
    (disjoint_compl_right.mono inter_subset_right inter_subset_right)).resolve_right
      (fun h => h hy hk) hx

/-- Uniform finiteness over `Rⁿ` follows from the induction hypotheses in dimensions up to `n`. -/
private theorem hasBoundedFibers_of_forall_le
    (h : ∀ m ≤ n, S.HasDecompositions m ∧ S.HasContinuousCovers m) : S.HasBoundedFibers n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hY hfin
    obtain ⟨hI, hII⟩ := h n le_rfl
    obtain ⟨N, hN, hN', hloc⟩ := hY.exists_eventually_encard_eq hI hII hfin
    obtain ⟨𝒟, h𝒟, hsub⟩ := hI {N} (finite_singleton N) (by simpa using hN)
    have hbound : ∀ C ∈ 𝒟, ∃ M : ℕ, ∀ x ∈ C, (fiber Y x).encard ≤ M := by
      intro C hC
      obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC
      obtain hdn | rfl := hd.dim_le.lt_or_eq
      · exact (ih d hdn fun m hm => h m (hm.trans hdn.le)).exists_encard_le_of_isCell hd hY hfin
      · obtain ⟨y, hy⟩ := hd.nonempty
        obtain ⟨k, hk⟩ := (hfin y).exists_encard_eq_coe
        have hCN : Disjoint C N := (hsub C hC N rfl).resolve_left fun h =>
          (hN'.exists_mem_notMem hd.isOpen hd.nonempty).elim
            fun a ha => ha.2 (h ha.1)
        exact ⟨k, fun x hx => (hd.encard_fiber_eq hY hfin
          (fun a ha => hloc a (disjoint_left.1 hCN ha)) hx hy).trans hk |>.le⟩
    choose! M hM using hbound
    refine ⟨h𝒟.finite.toFinset.sup M, fun x => ?_⟩
    obtain ⟨C, hC, hxC⟩ := h𝒟.exists_mem x
    exact (hM C hC x hxC).trans (Nat.cast_le.2 (Finset.le_sup (h𝒟.finite.mem_toFinset.2 hC)))

/-! ### Decompositions one dimension up -/

omit [OrderTopology R] [DenselyOrdered R] [NoMaxOrder R] [NoMinOrder R] in
/-- A definable subset of `Rⁿ⁺¹` whose fibres have at most `N` points is the union of the graphs of
definable stacks over the cells of a decomposition of `Rⁿ`. -/
private theorem Definable.exists_isDefinableStack (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) (N : ℕ) {Y : Set (Fin (n + 1) → R)}
    (hY : S.Definable (n + 1) Y) (hN : ∀ x, (fiber Y x).encard ≤ N) :
    ∃ 𝒟, S.IsCellDecomposition n 𝒟 ∧ ∀ C ∈ 𝒟, ∃ (k : ℕ) (θ : Fin k → (Fin n → R) → R),
      S.IsDefinableStack C θ ∧ ∀ x ∈ C, fiber Y x = range (θ · x) := by
  induction N generalizing Y with
  | zero =>
    obtain ⟨𝒟, h𝒟, -⟩ := hI ∅ finite_empty (by simp)
    exact ⟨𝒟, h𝒟, fun C _ => ⟨0, Fin.elim0, .of_fin_zero _, fun x _ => by
      simpa [eq_empty_iff_forall_notMem] using hN x⟩⟩
  | succ N ih =>
    -- Split off the least element `f x` of each nonempty fibre of `Y`.
    obtain ⟨f, hf, hleast⟩ := hY.exists_isLeast_fiber
    have hmin (x : Fin n → R) (hx : (fiber Y x).Nonempty) : IsLeast (fiber Y x) (f x) :=
      hleast x (exists_min_image _ id (finite_of_encard_le_coe (hN x)) hx)
    have hYf (x : Fin n → R) : fiber (Y \ {z | Fin.tail z ∈ univ ∧ z 0 = f (Fin.tail z)}) x =
        fiber Y x \ {f x} := by
      ext t
      simp
    obtain ⟨𝒟', h𝒟', hθ'⟩ := ih (hY.diff (definableFunOn_iff_tail.1 hf)) fun x => by
      rw [hYf]
      obtain hx | hx := (fiber Y x).eq_empty_or_nonempty
      · simp [hx]
      · have h := encard_sdiff_singleton_add_one (hmin x hx).1 ▸ hN x
        push_cast at h
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h
    obtain ⟨𝒯, h𝒯fin, h𝒯, h𝒯cov⟩ := hII f hf
    obtain ⟨𝒟, h𝒟, hsub⟩ := hI (insert {x | (fiber Y x).Nonempty} (𝒟' ∪ 𝒯))
      ((h𝒟'.finite.union h𝒯fin).insert _) (by
        rintro A (rfl | hA | hA)
        exacts [hY.exists_cons, h𝒟'.definable hA, (h𝒯 A hA).1])
    refine ⟨𝒟, h𝒟, fun C hC => ?_⟩
    obtain ⟨x₀, hx₀⟩ := h𝒟.nonempty hC
    have hsub' {A : Set (Fin n → R)} (hA : A ∈ 𝒟' ∪ 𝒯) (hxA : x₀ ∈ A) : C ⊆ A :=
      (hsub C hC A (.inr hA)).resolve_right (not_disjoint_iff.2 ⟨x₀, hx₀, hxA⟩)
    rcases hsub C hC _ (mem_insert _ _) with hCY | hCY
    · obtain ⟨C', hC', hxC'⟩ := h𝒟'.exists_mem x₀
      obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 (h𝒯cov ▸ mem_univ x₀)
      obtain ⟨k, θ, hθ, hθY⟩ := hθ' C' hC'
      have hθx {x : Fin n → R} (hx : x ∈ C) := (hYf x).symm.trans (hθY x (hsub' (.inl hC') hxC' hx))
      refine ⟨k + 1, Fin.cons f θ, (hθ.mono (h𝒟.definable hC) (hsub' (.inl hC') hxC')).finCons
        (hf.mono (h𝒟.definable hC) (subset_univ C)) ((h𝒯 T hT).2.mono (hsub' (.inr hT) hxT))
          fun x hx i => ?_, fun x hx => ?_⟩
      · have hi := (hθx hx).superset (mem_range_self i)
        exact ((hmin x (hCY hx)).2 hi.1).lt_of_ne' hi.2
      · rw [← insert_eq_of_mem (hmin x (hCY hx)).1, ← insert_sdiff_singleton, hθx hx]
        ext t
        simp only [mem_insert_iff, mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
          eq_comm]
    · refine ⟨0, Fin.elim0, .of_fin_zero _, fun x hx => ?_⟩
      rw [range_eq_empty, ← not_nonempty_iff_eq_empty]
      exact disjoint_left.1 hCY hx

omit [Nonempty R] [NoMinOrder R] [NoMaxOrder R] in
/-- If a stack passes through the frontier of the fibre over `x` of a definable set `A`, then the
fibre over `x` of a cell of the stack is contained in the fibre of `A` or disjoint from it. -/
private theorem fiber_subset_or_disjoint {C : Set (Fin n → R)} {k : ℕ}
    {θ : Fin k → (Fin n → R) → R} {E : Set (Fin (n + 1) → R)}
    (hE : E ∈ stackCells C fun i => C.domRestrict (θ i)) {A : Set (Fin (n + 1) → R)}
    (hA : S.Definable (n + 1) A) {x : Fin n → R} (hAθ : frontier (fiber A x) ⊆ range (θ · x)) :
    fiber E x ⊆ fiber A x ∨ Disjoint (fiber E x) (fiber A x) := by
  have hord := ordConnected_setOf_cons_mem_of_mem_stackCells hE x
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hE
  · rw [image_cylinder_sectionSet_domRestrict]
    by_cases h : θ i x ∈ fiber A x
    · exact .inl fun t ht => by simpa [show t = θ i x by simpa using ht.2] using h
    · exact .inr (disjoint_left.2 fun t ht => by
        simpa [show t = θ i x by simpa using ht.2] using h)
  · have hdisj {t : R} (ht : t ∈ fiber (cylinder C '' sectorSet (fun i => C.domRestrict (θ i)) j)
        x) : t ∉ frontier (fiber A x) := fun htA => by
      obtain ⟨i, hi⟩ := hAθ htA
      obtain ⟨hx, hz⟩ := mem_image_cylinder.1 ht
      exact disjoint_left.1 (disjoint_sectionSet_sectorSet _ i j)
        (mem_sectionSet.2 (by simpa using hi)) hz
    exact Definable.subset_or_disjoint_of_disjoint_frontier (hA.setOf_cons_mem x) hord
      (disjoint_right.2 fun _ => hdisj)

omit [Nonempty R] [NoMinOrder R] [NoMaxOrder R] in
/-- If a stack over `C` passes through the frontiers of the fibres of a definable set `A` over the
points of `C`, then a cell of the stack that meets `A` over each point of `C` is contained in
`A`. -/
private theorem subset_of_forall_inter_nonempty {C : Set (Fin n → R)} {k : ℕ}
    {θ : Fin k → (Fin n → R) → R} {E : Set (Fin (n + 1) → R)}
    (hE : E ∈ stackCells C fun i => C.domRestrict (θ i)) {A : Set (Fin (n + 1) → R)}
    (hA : S.Definable (n + 1) A) (hAθ : ∀ x ∈ C, frontier (fiber A x) ⊆ range (θ · x))
    (h : ∀ x ∈ C, (fiber E x ∩ fiber A x).Nonempty) : E ⊆ A := fun z hz => by
  have hzC := tail_mem_of_mem_stackCells hE hz
  have hsub := (fiber_subset_or_disjoint hE hA (hAθ _ hzC)).resolve_right
    (not_disjoint_iff_nonempty_inter.2 (h _ hzC))
  simpa using hsub (a := z 0) (by simpa using hz)

/-- Decompositions of `Rⁿ⁺¹` are built from stacks through the fibrewise frontiers of the given
sets. -/
private theorem hasDecompositions_succ (hI : S.HasDecompositions n) (hII : S.HasContinuousCovers n)
    (hB : S.HasBoundedFibers n) : S.HasDecompositions (n + 1) := by
  intro 𝒜 h𝒜 h𝒜def
  -- Take stacks over a decomposition `𝒟₁` through the frontiers of the fibres of the given sets.
  let Y : Set (Fin (n + 1) → R) := ⋃ A ∈ 𝒜, {z | z 0 ∈ frontier (fiber A (Fin.tail z))}
  have hYx (x : Fin n → R) : fiber Y x = ⋃ A ∈ 𝒜, frontier (fiber A x) := by
    ext t
    simp [Y]
  have hY : S.Definable (n + 1) Y :=
    Definable.biUnion h𝒜 fun A hA => (h𝒜def A hA).setOf_mem_frontier_fiber
  obtain ⟨N, hN⟩ := hB Y hY fun x => by
    rw [hYx]
    exact h𝒜.biUnion fun A hA => Definable.finite_frontier ((h𝒜def A hA).setOf_cons_mem x)
  obtain ⟨𝒟₁, h𝒟₁, h₁⟩ := hY.exists_isDefinableStack hI hII N hN
  choose! k θ hθ hθY using h₁
  have hcell {C : Set (Fin n → R)} (hC : C ∈ 𝒟₁) {E : Set (Fin (n + 1) → R)}
      (hE : E ∈ stackCells C fun i => C.domRestrict (θ C i)) : S.Definable (n + 1) E :=
    let ⟨_, hd⟩ := h𝒟₁.exists_isCell hC
    let ⟨_, he⟩ := (hθ C hC).exists_isCell hd hE
    he.definable
  -- Refine the base so that each stack cell meets each `A ∈ 𝒜` over all or none of a base cell.
  obtain ⟨𝒟₂, h𝒟₂, h₂⟩ := hI (𝒟₁ ∪ ⋃ C ∈ 𝒟₁, image2 (fun E A => Fin.tail '' (E ∩ A))
      (stackCells C fun i => C.domRestrict (θ C i)) 𝒜)
    (h𝒟₁.finite.union (h𝒟₁.finite.biUnion fun C _ => (finite_stackCells _ _).image2 _ h𝒜)) (by
      rintro P (hP | hP)
      · exact h𝒟₁.definable hP
      · obtain ⟨C, hC, E, hE, A, hA, rfl⟩ := mem_iUnion₂.1 hP
        exact ((hcell hC hE).inter (h𝒜def A hA)).image_tail)
  have hbase : ∀ D ∈ 𝒟₂, ∃ C ∈ 𝒟₁, D ⊆ C := fun D hD => by
    obtain ⟨x, hx⟩ := h𝒟₂.nonempty hD
    obtain ⟨C, hC, hxC⟩ := h𝒟₁.exists_mem x
    exact ⟨C, hC, (h₂ D hD C (.inl hC)).resolve_right (not_disjoint_iff.2 ⟨x, hx, hxC⟩)⟩
  choose! c hc hDc using hbase
  refine ⟨_, h𝒟₂.biUnion_stackCells (k := fun D => k (c D)) (θ := fun D => θ (c D))
    fun D hD => (hθ _ (hc D hD)).mono (h𝒟₂.definable hD) (hDc D hD), fun E hE A hA => ?_⟩
  obtain ⟨D, hD, hE⟩ := mem_iUnion₂.1 hE
  obtain ⟨E₁, hE₁, rfl⟩ := (stackCells_inclusion (hDc D hD)
    fun i => (c D).domRestrict (θ (c D) i)).subset hE
  obtain h | h := h₂ D hD (Fin.tail '' (E₁ ∩ A))
    (.inr (mem_iUnion₂.2 ⟨c D, hc D hD, E₁, hE₁, A, hA, rfl⟩))
  swap
  · exact .inr (disjoint_left.2 fun z hz hzA =>
      disjoint_left.1 h hz.2 (mem_image_of_mem _ ⟨hz.1, hzA⟩))
  refine .inl (subset_of_forall_inter_nonempty hE (h𝒜def A hA) (fun x hx => ?_) fun x hx => ?_)
  · rw [← hθY _ (hc D hD) _ (hDc D hD hx), hYx]
    exact subset_biUnion_of_mem (u := fun A => frontier (fiber A x)) hA
  · obtain ⟨w, hw, rfl⟩ := h hx
    exact ⟨w 0, by simpa using ⟨hw.1, hx⟩, by simpa using hw.2⟩

/-! ### Piecewise continuity one dimension up -/

/-- For `a` off a nowhere dense set, all but finitely many `t`, and then all but finitely many `s`,
the monotonicity of `f (·, x)` on `(s, t)` with respect to a definable relation does not change when
`x` varies near `a`. -/
private theorem exists_forall_finite_frontier_monotoneOn (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {f : (Fin (n + 1) → R) → R} {r : R → R → Prop}
    (hr : ∀ {l : ℕ} (α β : Fin (n + 1) → Fin l),
      S.Definable l {z | r (f (z ∘ α)) (f (z ∘ β))}) :
    ∃ N : Set (Fin n → R), IsNowhereDense N ∧ ∀ a ∉ N,
      {t : R | {s : R | a ∈ frontier {x | ∀ u ∈ Ioo s t, ∀ v ∈ Ioo s t, u ≤ v →
        r (f (Fin.cons u x)) (f (Fin.cons v x))}}.Infinite}.Finite := by
  have hV : S.Definable (n + 1 + 1) {z | ∀ u ∈ Ioo (z 0) (z 1), ∀ v ∈ Ioo (z 0) (z 1), u ≤ v →
      r (f (Fin.cons u (Fin.tail (Fin.tail z)))) (f (Fin.cons v (Fin.tail (Fin.tail z))))} := by
    have hIoo (i j k : Fin (n + 1 + 1 + 1 + 1)) :=
      (S.definable_setOf_lt i k).inter (S.definable_setOf_lt k j)
    have h := (((hIoo (Fin.succ 1) (Fin.succ (Fin.succ 1)) 1).setOf_imp
      ((hIoo (Fin.succ 1) (Fin.succ (Fin.succ 1)) 0).setOf_imp ((S.definable_setOf_le 1 0).setOf_imp
      (hr (Fin.cons 1 fun j => j.succ.succ.succ.succ)
        (Fin.cons 0 fun j => j.succ.succ.succ.succ))))).forall_cons).forall_cons
    convert h using 1
    ext z
    simp only [Fin.comp_cons]
    simp only [Function.comp_def, mem_ofPred_eq, mem_Ioo, Fin.cons_zero, Fin.cons_one,
      Fin.cons_succ, Fin.tail_def]
    exact ⟨fun h u v hu hv => h u hu v hv, fun h u hu v hv => h u v hu hv⟩
  obtain ⟨N, -, hN, h⟩ := hV.exists_forall_finite_infinite_frontier hI hII
  exact ⟨N, hN, by simpa using h⟩

/-- For `a` off a nowhere dense set and all but finitely many `t`, a definable function `f` on
`Rⁿ⁺¹` is continuous at `(t, a)` in the last `n` variables. -/
private theorem DefinableFunOn.exists_forall_finite_not_continuousAt_cons
    (hI : S.HasDecompositions n) (hII : S.HasContinuousCovers n) {f : (Fin (n + 1) → R) → R}
    (hf : S.DefinableFunOn f univ) : ∃ N : Set (Fin n → R), IsNowhereDense N ∧ ∀ a ∉ N,
      {t | ¬ ContinuousAt (fun x => f (Fin.cons t x)) a}.Finite := by
  have hW : S.Definable (n + 1)
      {z | ContinuousAt (fun x => f (Fin.cons (z 0) x)) (Fin.tail z)}ᶜ := by
    have h := hf.comp_reindex (Fin.cons (Fin.castAdd n 0) (Fin.natAdd (n + 1)))
    simp only [Fin.comp_cons, mem_univ, ofPred_true] at h
    simpa only [Fin.tail_def, Function.comp_def] using
      (DefinableFunOn.definable_setOf_continuousAt_comp
        (f := fun z x => f (Fin.cons (z 0) x)) h Fin.succ).compl
  refine ⟨_, hI.isNowhereDense_setOf_infinite hII hW fun t => ?_, fun a ha => by
    simpa [fiber] using ha⟩
  have hcons : S.DefinableMapOn (fun x : Fin n → R => (Fin.cons t x : Fin (n + 1) → R)) univ :=
    (definableFunOn_const (S.definable_univ n) t).definableMapOn_finCons
      (definableMapOn_precomp (S.definable_univ n) id)
  simpa [Function.comp_def] using
    hI.isNowhereDense_setOf_not_continuousAt hII (hf.comp hcons (mapsTo_univ _ _))

/-- A definable function on `Rⁿ⁺¹` is continuous at some point of every nonempty open set. -/
private theorem DefinableFunOn.exists_mem_continuousAt (hI : S.HasDecompositions n)
    (hII : S.HasContinuousCovers n) {f : (Fin (n + 1) → R) → R} (hf : S.DefinableFunOn f univ)
    {U : Set (Fin (n + 1) → R)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ z ∈ U, ContinuousAt f z := by
  have hle {l : ℕ} (α β : Fin (n + 1) → Fin l) : S.Definable l {z | f (z ∘ α) ≤ f (z ∘ β)} := by
    simpa [compl_ofPred] using
      ((hf.comp_reindex β).definable_inter_setOf_lt (hf.comp_reindex α)).compl
  obtain ⟨N₁, hN₁, h₁⟩ := exists_forall_finite_frontier_monotoneOn hI hII hle
  obtain ⟨N₂, hN₂, h₂⟩ := exists_forall_finite_frontier_monotoneOn hI hII (r := (· ≥ ·))
    fun α β => hle β α
  obtain ⟨N₃, hN₃, h₃⟩ := hf.exists_forall_finite_not_continuousAt_cons hI hII
  -- Choose a box `I × V` in `U` and a generic point `a` of `V`.
  obtain ⟨z₀, hz₀⟩ := hne
  have hcont : Continuous fun p : R × (Fin n → R) => (Fin.cons p.1 p.2 : Fin (n + 1) → R) := by
    fun_prop
  obtain ⟨I, hI', V, hV, hIV⟩ := mem_nhds_prod_iff.1 (hcont.continuousAt.preimage_mem_nhds
    (x := (z₀ 0, Fin.tail z₀)) (hU.mem_nhds (by simpa using hz₀)))
  obtain ⟨a, haV, ha⟩ := ((hN₁.union hN₂).union hN₃).exists_mem_notMem
    isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 hV⟩
  simp only [mem_union, not_or] at ha
  -- Choose `(s, t)` in `I` on which `f (·, x)` is monotone, or antitone, for all `x` near `a`.
  obtain ⟨p, q, hpq, hpqI, hc, hmono⟩ := DefinableFunOn.exists_Ioo_subset_continuousOn
    (f := fun t => f (Fin.cons t a)) (hf.comp ((definableFunOn_apply (S.definable_univ 1)
      0).definableMapOn_finCons (definableMapOn_const (S.definable_univ 1) a)) (mapsTo_univ _ _))
        isOpen_interior (subset_univ _) ⟨_, mem_interior_iff_mem_nhds.2 hI'⟩
  obtain ⟨t, ht, ht'⟩ := (Ioo_infinite hpq).exists_notMem_finite
    ((h₁ a ha.1.1).union (h₂ a ha.1.2))
  simp only [mem_union, not_or, mem_ofPred_eq, not_infinite] at ht'
  obtain ⟨s, hs, hs'⟩ := (Ioo_infinite ht.1).exists_notMem_finite (ht'.1.union ht'.2)
  simp only [mem_union, not_or, mem_ofPred_eq, notMem_frontier_iff_eventually] at hs'
  have hst : Ioo s t ⊆ Ioo p q := Ioo_subset_Ioo hs.1.le ht.2.le
  obtain ⟨t₀, ht₀⟩ := exists_between hs.2
  refine ⟨Fin.cons t₀ a, @hIV (t₀, a) ⟨interior_subset (hpqI (hst ht₀)), interior_subset haV⟩, ?_⟩
  have hct := hc.continuousAt (Ioo_mem_nhds (hst ht₀).1 (hst ht₀).2)
  have hct' : ∀ᶠ t in 𝓝[≠] t₀, ContinuousAt (fun x => f (Fin.cons t x)) a := by
    filter_upwards [nhdsNE_le_cofinite t₀ (h₃ a ha.2).compl_mem_cofinite] with t ht
      using not_not.1 ht
  suffices ContinuousAt (Function.uncurry fun t x => f (Fin.cons t x)) (t₀, a) by
    have h := ContinuousAt.comp (f := fun z : Fin (n + 1) → R => (z 0, Fin.tail z))
      (x := Fin.cons t₀ a) (by simpa using this) (by fun_prop)
    simpa [Function.comp_def, Function.uncurry] using h
  have hlt := (hct'.filter_mono (nhdsLT_le_nhdsNE t₀)).frequently
  have hgt := (hct'.filter_mono (nhdsGT_le_nhdsNE t₀)).frequently
  refine hmono.elim (fun h => ?_) fun h => ?_
  · refine continuousAt_uncurry_of_monotoneOn (Ioo_mem_nhds ht₀.1 ht₀.2) ?_ hct hlt hgt
    exact hs'.1.mono fun x hx u hu v hv => hx.2 (fun u hu v hv => h (hst hu) (hst hv)) u hu v hv
  · refine continuousAt_uncurry_of_antitoneOn (Ioo_mem_nhds ht₀.1 ht₀.2) ?_ hct hlt hgt
    exact hs'.2.mono fun x hx u hu v hv => hx.2 (fun u hu v hv => h (hst hu) (hst hv)) u hu v hv

omit [DenselyOrdered R] [NoMaxOrder R] [Nonempty R] [NoMinOrder R] in
/-- Continuous covers for functions on `Rᵈ` give continuous covers of the cells of dimension `d` in
`Rⁿ` for functions on `Rⁿ`. -/
private theorem HasContinuousCovers.exists_of_isCell {d : ℕ} (h : S.HasContinuousCovers d)
    {C : Set (Fin n → R)} (hC : S.IsCell n d C) {f : (Fin n → R) → R}
    (hf : S.DefinableFunOn f univ) : ∃ 𝒯 : Set (Set (Fin n → R)), 𝒯.Finite ∧
      (∀ T ∈ 𝒯, S.Definable n T ∧ ContinuousOn f T) ∧ C ⊆ ⋃₀ 𝒯 := by
  obtain ⟨ι, -, -, -, g, hg, -, hgC⟩ := hC.exists_isOpen_image_comp
  obtain ⟨e, he, hef⟩ := (hf.comp hg (mapsTo_univ _ _)).exists_eqOn_univ
  obtain ⟨𝒯, h𝒯fin, h𝒯, h𝒯cov⟩ := h e he
  have hfe : EqOn f (e ∘ (· ∘ ι)) C := fun x hx => by
    simp [hef (mem_image_of_mem _ hx), hgC x hx]
  refine ⟨(fun T => C ∩ (· ∘ ι) ⁻¹' T) '' 𝒯, h𝒯fin.image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨hC.definable.inter ((h𝒯 T hT).1.preimage_comp ι),
      ((h𝒯 T hT).2.comp (Continuous.continuousOn (by fun_prop)) (t := T)
        (s := C ∩ (· ∘ ι) ⁻¹' T) inter_subset_right).congr (hfe.mono inter_subset_left)⟩
  · obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 (h𝒯cov ▸ mem_univ (x ∘ ι))
    exact ⟨_, mem_image_of_mem _ hT, hx, hxT⟩

/-- Continuous covers of `Rⁿ⁺¹` are built from a decomposition compatible with the set of continuity
points. -/
private theorem hasContinuousCovers_succ
    (h : ∀ d ≤ n, S.HasDecompositions d ∧ S.HasContinuousCovers d)
    (hI : S.HasDecompositions (n + 1)) : S.HasContinuousCovers (n + 1) := by
  intro f hf
  obtain ⟨𝒟, h𝒟, hsub⟩ := hI {{x | ContinuousAt f x}} (finite_singleton _)
    (by simpa using hf.definable_setOf_continuousAt)
  have hcover : ∀ C ∈ 𝒟, ∃ 𝒯 : Set (Set (Fin (n + 1) → R)), 𝒯.Finite ∧
      (∀ T ∈ 𝒯, S.Definable (n + 1) T ∧ ContinuousOn f T) ∧ C ⊆ ⋃₀ 𝒯 := by
    intro C hC
    obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC
    obtain hdn | rfl := hd.dim_le.lt_or_eq
    · exact (h d (Nat.lt_succ_iff.1 hdn)).2.exists_of_isCell hd hf
    · -- An open cell contains a continuity point, hence consists of continuity points.
      obtain ⟨z, hz, hzf⟩ := hf.exists_mem_continuousAt (h n le_rfl).1 (h n le_rfl).2 hd.isOpen
        hd.nonempty
      have hCf := (hsub C hC _ rfl).resolve_right (not_disjoint_iff.2 ⟨z, hz, hzf⟩)
      exact ⟨{C}, finite_singleton C, by
        simpa using ⟨hd.definable, fun x hx => (hCf hx).continuousWithinAt⟩, by simp⟩
  choose! 𝒯 h𝒯fin h𝒯 h𝒯cov using hcover
  refine ⟨⋃ C ∈ 𝒟, 𝒯 C, h𝒟.finite.biUnion h𝒯fin, fun T hT => ?_, eq_univ_of_forall fun x => ?_⟩
  · obtain ⟨C, hC, hT⟩ := mem_iUnion₂.1 hT
    exact h𝒯 C hC T hT
  · obtain ⟨C, hC, hxC⟩ := h𝒟.exists_mem x
    obtain ⟨T, hT, hxT⟩ := h𝒯cov C hC hxC
    exact ⟨T, mem_iUnion₂.2 ⟨C, hC, hT⟩, hxT⟩

/-- The simultaneous induction that proves both parts of the cell decomposition theorem. -/
private theorem hasDecompositions_and_hasContinuousCovers (S : OMinimalStructure R) (n : ℕ) :
    S.HasDecompositions n ∧ S.HasContinuousCovers n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨fun 𝒜 _ _ => ⟨{univ}, .zero, ?_⟩,
        fun f _ => ⟨{univ}, finite_singleton _, ?_, by simp⟩⟩
      · rintro _ rfl A -
        obtain rfl | ⟨x, hx⟩ := A.eq_empty_or_nonempty
        · exact .inr (disjoint_empty _)
        · exact .inl fun y _ => Subsingleton.elim x y ▸ hx
      · rintro _ rfl
        exact ⟨S.definable_univ 0, continuous_of_discreteTopology.continuousOn⟩
    | succ n =>
      have h (m) (hm : m ≤ n) := ih m (Nat.lt_succ_of_le hm)
      have hI := hasDecompositions_succ (h n le_rfl).1 (h n le_rfl).2
        (hasBoundedFibers_of_forall_le h)
      exact ⟨hI, hasContinuousCovers_succ h hI⟩

/-! ### The theorems -/

/-- **The cell decomposition theorem, part (I)**: finitely many definable subsets of `Rⁿ` are
partitioned by one cell decomposition (van den Dries, Chapter 3, (2.11)). -/
theorem exists_isCellDecomposition (S : OMinimalStructure R) {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → R)} (hA : ∀ i, S.Definable n (A i)) :
    ∃ 𝒟, S.IsCellDecomposition n 𝒟 ∧ ∀ C ∈ 𝒟, ∀ i, C ⊆ A i ∨ Disjoint C (A i) := by
  obtain ⟨𝒟, h𝒟, h⟩ := (S.hasDecompositions_and_hasContinuousCovers n).1 (range A) (finite_range A)
    (forall_mem_range.2 hA)
  exact ⟨𝒟, h𝒟, fun C hC i => h C hC _ (mem_range_self i)⟩

/-- **The cell decomposition theorem, part (II)**, for maps: a map definable on `B` is continuous on
every cell inside `B` of some decomposition partitioning `B` and finitely many given definable sets
(van den Dries, Chapter 3, (2.11)). -/
theorem exists_isCellDecomposition_continuousOn (S : OMinimalStructure R) {k : ℕ} {ι : Type*}
    [Finite ι] {A : ι → Set (Fin n → R)} (hA : ∀ i, S.Definable n (A i)) {B : Set (Fin n → R)}
    {f : (Fin n → R) → Fin k → R} (hf : S.DefinableMapOn f B) :
    ∃ 𝒟, S.IsCellDecomposition n 𝒟 ∧
      (∀ C ∈ 𝒟, (C ⊆ B ∨ Disjoint C B) ∧ ∀ i, C ⊆ A i ∨ Disjoint C (A i)) ∧
      ∀ C ∈ 𝒟, C ⊆ B → ContinuousOn f C := by
  obtain ⟨hI, hII⟩ := S.hasDecompositions_and_hasContinuousCovers n
  choose g hg hgf using fun i => (hf.definableFunOn_apply i).exists_eqOn_univ
  choose 𝒯 h𝒯fin h𝒯 h𝒯cov using fun i => hII (g i) (hg i)
  obtain ⟨𝒟, h𝒟, h⟩ := hI (insert B (range A ∪ ⋃ i, 𝒯 i))
    (((finite_range A).union (finite_iUnion h𝒯fin)).insert B) (by
      rintro _ (rfl | ⟨i, rfl⟩ | hT)
      · exact hf.definable
      · exact hA i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hT
        exact (h𝒯 i _ hi).1)
  refine ⟨𝒟, h𝒟, fun C hC => ⟨h C hC B (mem_insert _ _), fun i => h C hC _ (.inr (.inl ⟨i, rfl⟩))⟩,
    fun C hC hCB => continuousOn_pi.2 fun i => ?_⟩
  obtain ⟨x, hx⟩ := h𝒟.nonempty hC
  obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 (h𝒯cov i ▸ mem_univ x)
  have hCT : C ⊆ T := (h C hC T (.inr (.inr (mem_iUnion.2 ⟨i, hT⟩)))).resolve_right
    (not_disjoint_iff.2 ⟨x, hx, hxT⟩)
  exact ((h𝒯 i T hT).2.mono hCT).congr fun y hy => (hgf i (hCB hy)).symm

omit [Nonempty R] in
/-- The frontier of a definable subset of `Rⁿ` is nowhere dense. -/
theorem Definable.isNowhereDense_frontier {s : Set (Fin n → R)} (hs : S.Definable n s) :
    IsNowhereDense (frontier s) := by
  cases isEmpty_or_nonempty R
  · simp
  · exact (S.hasDecompositions_and_hasContinuousCovers n).1.isNowhereDense_frontier hs

omit [Nonempty R] in
/-- A definable subset of `Rⁿ` is nowhere dense exactly when its interior is empty. -/
theorem Definable.isNowhereDense_iff {s : Set (Fin n → R)} (hs : S.Definable n s) :
    IsNowhereDense s ↔ interior s = ∅ :=
  hs.isNowhereDense_frontier.isNowhereDense_iff_of_frontier

omit [Nonempty R] in
/-- A function definable on `A ⊆ Rⁿ` is continuous at the points of `A` off a nowhere dense set. -/
theorem DefinableFunOn.isNowhereDense_setOf_not_continuousAt {A : Set (Fin n → R)}
    {f : (Fin n → R) → R} (hf : S.DefinableFunOn f A) :
    IsNowhereDense {x ∈ A | ¬ ContinuousAt f x} := by
  cases isEmpty_or_nonempty R
  · simp [continuous_of_discreteTopology.continuousAt]
  · obtain ⟨hI, hII⟩ := S.hasDecompositions_and_hasContinuousCovers n
    obtain ⟨g, hg, hgf⟩ := hf.exists_eqOn_univ
    refine ((hI.isNowhereDense_frontier hf.definable).union
      (hI.isNowhereDense_setOf_not_continuousAt hII hg)).mono fun x ⟨hxA, hx⟩ => ?_
    refine or_iff_not_imp_left.2 fun hxF h => hx (h.congr ?_)
    filter_upwards [notMem_frontier_iff_eventually.1 hxF] with y hy using hgf (hy.2 hxA)

omit [Nonempty R] in
/-- **Exchange of quantifiers**: if the slices `{x | Fin.cons t x ∈ W}` of a definable subset `W` of
`Rⁿ⁺¹` are nowhere dense for all `t`, then the fibre `{t | Fin.cons t x ∈ W}` is finite for all `x`
off a nowhere dense set. -/
theorem Definable.isNowhereDense_setOf_infinite {W : Set (Fin (n + 1) → R)}
    (hW : S.Definable (n + 1) W)
    (h : ∀ t : R, IsNowhereDense {x : Fin n → R | (Fin.cons t x : Fin (n + 1) → R) ∈ W}) :
    IsNowhereDense {x : Fin n → R | {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ W}.Infinite} := by
  cases isEmpty_or_nonempty R
  · simp [Set.eq_empty_of_isEmpty]
  · obtain ⟨hI, hII⟩ := S.hasDecompositions_and_hasContinuousCovers n
    exact hI.isNowhereDense_setOf_infinite hII hW h

/-- **Fibre cell decomposition.** A definable subset `A` of `Rᵐ⁺ⁿ` is a finite union of definable
sets `C` whose projections to `Rᵐ` belong to one cell decomposition of `Rᵐ`, each obtained by a
coordinate permutation from a cell of dimension `e + c` whose projection is a cell of dimension `e`
and whose nonempty fibres over its projection are cells of dimension `c`. Factored from the
dimension-independent core of `TauCeti/ModelTheory/OMinimal/Dimension/Fiber.lean`. -/
theorem Definable.exists_isCellDecomposition_fiber {m : ℕ} {A : Set (Fin (m + n) → R)}
    (hA : S.Definable (m + n) A) :
    ∃ (𝒟 : Set (Set (Fin m → R))) (𝒞 : Set (Set (Fin (m + n) → R))),
      S.IsCellDecomposition m 𝒟 ∧ 𝒞.Finite ∧ ⋃₀ 𝒞 = A ∧
      ∀ C ∈ 𝒞, S.Definable (m + n) C ∧
        (fun z => z ∘ Fin.castAdd n) '' C ∈ 𝒟 ∧
        ∃ (e c : ℕ) (σ : Fin (m + n) ≃ Fin (m + n)),
          S.IsCell (m + n) (e + c) ((· ∘ σ) '' C) ∧
          S.IsCell m e ((fun z => z ∘ Fin.castAdd n) '' C) ∧
          ∀ x ∈ (fun z => z ∘ Fin.castAdd n) '' C,
            S.IsCell n c {y : Fin n → R | Fin.append x y ∈ C} := by
  -- `σ` moves the last `n` coordinates to the front.
  let σ : Fin (m + n) ≃ Fin (m + n) := (finCongr (m.add_comm n)).trans finAddFlip
  have hσ (x : Fin m → R) (y : Fin n → R) :
      Fin.append x y ∘ σ = Fin.append y x ∘ Fin.cast (m.add_comm n) := by
    rw [Equiv.coe_trans, ← Function.comp_assoc, Fin.append_comp_finAddFlip]
    ext i
    simp
  have hσa (z : Fin (m + n) → R) : (z ∘ σ) ∘ (Fin.addNat · n) = z ∘ Fin.castAdd n := by
    ext i
    simp [σ]
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA.preimage_comp σ.symm
  refine ⟨_, preimage (· ∘ σ) '' {C ∈ 𝒟 | C ⊆ (· ∘ σ.symm) ⁻¹' A}, h𝒟.image_comp_addNat,
    (h𝒟.finite.subset (sep_subset _ _)).image _, ?_, ?_⟩
  · rw [sUnion_image, ← preimage_sUnion, h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()]
    ext z
    simp [Function.comp_assoc]
  · rintro _ ⟨C, ⟨hC, -⟩, rfl⟩
    have hCσ : (fun z : Fin (m + n) → R => z ∘ σ) '' ((· ∘ σ) ⁻¹' C) = C :=
      image_preimage_eq _ σ.injective.surjective_comp_right
    have hproj : (fun z => z ∘ Fin.castAdd n) '' ((· ∘ σ) ⁻¹' C) =
        (fun z => z ∘ (Fin.addNat · n)) '' C := by
      conv_rhs => rw [← hCσ, image_image]
      simp only [hσa]
    obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC
    obtain ⟨e, c, rfl, he, hc⟩ := hd.exists_isCell_fiber
    refine ⟨(h𝒟.definable hC).preimage_comp σ, hproj ▸ mem_image_of_mem _ hC, e, c, σ,
      by rw [hCσ]; exact hd, hproj ▸ he, fun x hx => ?_⟩
    rw [hproj] at hx
    simpa only [← hσ, mem_preimage] using hc x hx

omit [Nonempty R] [TopologicalSpace R] [OrderTopology R] in
/-- **Uniform finiteness**: the finite fibres of a definable subset of `Rⁿ⁺¹` over `Rⁿ` have bounded
cardinality (van den Dries, Chapter 3, §2, where all fibres are finite). Infinite fibres need not be
excluded, since their `Set.ncard` is `0`. -/
theorem exists_ncard_le (S : OMinimalStructure R) {A : Set (Fin (n + 1) → R)}
    (hA : S.Definable (n + 1) A) :
    ∃ N : ℕ, ∀ x : Fin n → R, {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ A}.ncard ≤ N := by
  let _ : TopologicalSpace R := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  cases isEmpty_or_nonempty R
  · exact ⟨0, fun x => by simp [Set.eq_empty_of_isEmpty]⟩
  -- Remove the infinite fibres.
  let Y : Set (Fin (n + 1) → R) := A ∩ {z | Fin.tail z ∈ {x | (fiber A x).Infinite}ᶜ}
  have hYx {x : Fin n → R} (hx : (fiber A x).Finite) : fiber Y x = fiber A x := by
    ext t
    simp [Y, hx]
  obtain ⟨N, hN⟩ := hasBoundedFibers_of_forall_le
    (fun m _ => S.hasDecompositions_and_hasContinuousCovers m) Y
      (hA.inter hA.setOf_infinite.compl.setOf_tail_mem) fun x => by
        obtain hx | hx := (fiber A x).finite_or_infinite
        · rwa [hYx hx]
        · exact finite_empty.subset fun t ht =>
            (by simpa using ht.2 : ¬ (fiber A x).Infinite) hx
  refine ⟨N, fun x => ?_⟩
  obtain hx | hx := (fiber A x).finite_or_infinite
  · have h := hN x
    rwa [hYx hx, ← hx.cast_ncard_eq, Nat.cast_le] at h
  · exact hx.ncard.trans_le N.zero_le

end TauCeti.OMinimalStructure
