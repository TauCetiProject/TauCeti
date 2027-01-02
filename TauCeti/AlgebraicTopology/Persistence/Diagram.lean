/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interval
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Basic
import TauCeti.Data.EReal.Basic
import TauCeti.Data.Set.Card
import TauCeti.Order.Directed
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Persistence diagrams

A persistence diagram is a multiplicity function on the points `(p, q)` of the extended plane
`EReal × EReal` with `p < q`: the point `(p, q)` stands for a bar born at `p` and dying at `q`,
with `p = ⊥` for a class born at `-∞` and `q = ⊤` for an essential class. The diagonal is not
part of a diagram.

The diagram `rankDiagram V` of a persistence module `V` is read off its rank invariant alone
(Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*, Def 3.3 and
Def 3.26; Oudot, *Persistence Theory*, Thm 1.13). The rank invariant is first extended to
`EReal` arguments by taking the module to be zero at `⊥` and `⊤` (`rankE`). The multiplicity of
`(p, q)` is then the infimum, over the rectangles `[a, b] × [c, d]` with `a < p < b < c < q < d`
(where `a = p = ⊥` and `d = q = ⊤` are allowed), of the rectangle measure
`r(b, c) + r(a, d) - (r(a, c) + r(b, d))` with `r = rankE V`.

For a `q`-tame module with an interval decomposition, the rectangle measure counts the intervals
containing `b` and `c` but neither `a` nor `d`, and shrinking the rectangle isolates the intervals
with lower endpoint `p` and upper endpoint `q`: the diagram of the module records the endpoints of
its bars, and forgets whether each endpoint belongs to its bar. This is how the bottleneck
distance between the diagrams of two modules, defined through their rank invariants, compares
their barcodes.

## Main definitions

* `TauCeti.lowerEnd I`, `TauCeti.upperEnd I`: the infimum and supremum of `I ⊆ ℝ` in `EReal`.
* `TauCeti.OffDiag`: the points `(p, q)` of `EReal × EReal` with `p < q`.
* `TauCeti.Diagram`: a persistence diagram, a function `OffDiag → ℕ∞`.
* `TauCeti.Diagram.Pt D`: the points of `D` counted with multiplicity, the pairs of a point `x` and
  an index below `D x`.
* `TauCeti.Diagram.ofMultiset D`: the persistence diagram of the multiset of bars `D`.
* `TauCeti.rankE V s t`: the rank invariant at extended arguments, zero at `⊥` and `⊤`.
* `TauCeti.rectMeasure V a b c d`: the rectangle measure of `[a, b] × [c, d]`.
* `TauCeti.rankDiagram V`: the persistence diagram of a persistence module.

## Main results

* `TauCeti.lowerEnd_Ico`, `TauCeti.upperEnd_Ico`, `TauCeti.lowerEnd_Ici`,
  `TauCeti.upperEnd_Ici`: the endpoints of the half-open bars.
* `TauCeti.rankE_congr`, `TauCeti.rectMeasure_congr`, `TauCeti.rankDiagram_congr`: they are
  determined by the rank invariant.
* `CategoryTheory.Iso.rankE_congr`, `CategoryTheory.Iso.rectMeasure_congr`,
  `CategoryTheory.Iso.rankDiagram_congr`: the extended rank invariant, the rectangle measures and
  the diagram are invariant under isomorphism of persistence modules.
* `TauCeti.Diagram.encard_setOf_point_eq`: a diagram has `D x` points over `x`.
* `TauCeti.Diagram.encard_setOf_exists_mem_filter_point_eq`: the points of
  `Diagram.ofMultiset D` lying over a filtered multiset of proper bars count its elements with
  multiplicity.
* `TauCeti.IsQTame.rankE_lt_top`: the extended rank invariant of a `q`-tame module is finite
  across a positive gap.
* `TauCeti.rankE_add_rankE_le`: over a ring with rank–nullity,
  `rankE V s u + rankE V t v ≤ rankE V t u + rankE V s v` for `s ≤ t ≤ u ≤ v`.
* `TauCeti.rectMeasure_self_left`, `TauCeti.rectMeasure_self_right`: a rectangle with `a = b` or
  `c = d` has measure `0`.
* `TauCeti.IsQTame.rectMeasure_le_rectMeasure`: over a ring with rank–nullity, the rectangle
  measures of a `q`-tame module shrink with the rectangle.
* `TauCeti.IntervalDecomposition.rectMeasure_eq_encard`: for a `q`-tame module with an interval
  decomposition, the measure of `[a, b] × [c, d]` counts the intervals containing `b` and `c` but
  neither `a` nor `d`.
* `TauCeti.rankDiagram_eq_encard_of_decomposition`: **the diagram of a decomposition**: for a
  `q`-tame module, the multiplicity of `(p, q)` is the number of intervals of any interval
  decomposition with lower endpoint `p` and upper endpoint `q` (Chazal–de Silva–Glisse–Oudot,
  *The Structure and Stability of Persistence Modules*, Cor 3.27).
* `TauCeti.IntervalDecomposition.exists_equiv_rankDiagram_pt`: for a `q`-tame module, the points
  of the diagram are the bars of positive length of an interval decomposition, and
  `TauCeti.IntervalDecomposition.finite_setOf_lowerEnd_eq_upperEnd_eq` shows that finitely many
  bars have any given endpoints `p < q`.

The coefficient ring is any ring; the monotonicity of rectangle measures assumes rank–nullity
(`HasRankNullity`), which division rings have, and the results on decompositions assume the strong
rank condition, as the rank count of intervals `TauCeti.rankInv_eq_encard_of_decomposition` does.
The usual setting is a field.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

/-- The lower endpoint of a set of reals: its infimum in `EReal`. It is `⊥` for a set unbounded
below, and the junk value `⊤` for the empty set. -/
def lowerEnd (I : Set ℝ) : EReal := sInf (Real.toEReal '' I)

/-- The upper endpoint of a set of reals: its supremum in `EReal`. It is `⊤` for a set unbounded
above, and the junk value `⊥` for the empty set. -/
def upperEnd (I : Set ℝ) : EReal := sSup (Real.toEReal '' I)

/-- Unfolding `lowerEnd`. -/
theorem lowerEnd_def (I : Set ℝ) : lowerEnd I = sInf (Real.toEReal '' I) := (rfl)

/-- Unfolding `upperEnd`. -/
theorem upperEnd_def (I : Set ℝ) : upperEnd I = sSup (Real.toEReal '' I) := (rfl)

/-- A lower bound of `lowerEnd I` is a lower bound of every point of `I`, and conversely. -/
theorem le_lowerEnd_iff {I : Set ℝ} {e : EReal} : e ≤ lowerEnd I ↔ ∀ x ∈ I, e ≤ x := by
  simp [lowerEnd_def, le_sInf_iff]

/-- An upper bound of `upperEnd I` is an upper bound of every point of `I`, and conversely. -/
theorem upperEnd_le_iff {I : Set ℝ} {e : EReal} : upperEnd I ≤ e ↔ ∀ x ∈ I, (x : EReal) ≤ e := by
  simp [upperEnd_def, sSup_le_iff]

/-- The lower endpoint of `I` lies at or below every point of `I`. -/
theorem lowerEnd_le {I : Set ℝ} {x : ℝ} (hx : x ∈ I) : lowerEnd I ≤ x :=
  sInf_le (Set.mem_image_of_mem _ hx)

/-- The upper endpoint of `I` lies at or above every point of `I`. -/
theorem le_upperEnd {I : Set ℝ} {x : ℝ} (hx : x ∈ I) : (x : EReal) ≤ upperEnd I :=
  le_sSup (Set.mem_image_of_mem _ hx)

/-- The endpoints of a nonempty set are in order. -/
theorem _root_.Set.Nonempty.lowerEnd_le_upperEnd {I : Set ℝ} (hI : I.Nonempty) :
    lowerEnd I ≤ upperEnd I :=
  let ⟨_, hx⟩ := hI
  (lowerEnd_le hx).trans (le_upperEnd hx)

/-- An order-connected set contains every real strictly between its endpoints. -/
theorem _root_.Set.OrdConnected.mem_of_lowerEnd_lt_of_lt_upperEnd {I : Set ℝ} (hI : I.OrdConnected)
    {r : ℝ}
    (h₁ : lowerEnd I < r) (h₂ : (r : EReal) < upperEnd I) : r ∈ I := by
  obtain ⟨_, ⟨a, ha, rfl⟩, har⟩ := sInf_lt_iff.1 (lowerEnd_def I ▸ h₁)
  obtain ⟨_, ⟨b, hb, rfl⟩, hrb⟩ := lt_sSup_iff.1 (upperEnd_def I ▸ h₂)
  exact hI.out ha hb ⟨(EReal.coe_lt_coe_iff.1 har).le, (EReal.coe_lt_coe_iff.1 hrb).le⟩

/-- The lower endpoint of the empty set is the junk value `⊤`. -/
@[simp]
theorem lowerEnd_empty : lowerEnd ∅ = ⊤ := by
  simp [lowerEnd_def]

/-- The upper endpoint of the empty set is the junk value `⊥`. -/
@[simp]
theorem upperEnd_empty : upperEnd ∅ = ⊥ := by
  simp [upperEnd_def]

/-- The lower endpoint of a nonempty half-open interval `[a, b)` is `a`. -/
@[simp]
theorem lowerEnd_Ico {a b : ℝ} (h : a < b) : lowerEnd (Set.Ico a b) = a :=
  (lowerEnd_le (Set.left_mem_Ico.mpr h)).antisymm <|
    le_lowerEnd_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.1

/-- The upper endpoint of a nonempty half-open interval `[a, b)` is `b`. -/
@[simp]
theorem upperEnd_Ico {a b : ℝ} (h : a < b) : upperEnd (Set.Ico a b) = b := by
  refine le_antisymm (upperEnd_le_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.2.le) ?_
  by_contra! hlt
  obtain ⟨c, hc, hcb⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hmem : max a c ∈ Set.Ico a b := ⟨le_max_left a c, max_lt h (EReal.coe_lt_coe_iff.mp hcb)⟩
  exact hc.not_ge ((EReal.coe_le_coe_iff.mpr (le_max_right a c)).trans (le_upperEnd hmem))

/-- The lower endpoint of a closed half-line `[a, ∞)` is `a`. -/
@[simp]
theorem lowerEnd_Ici (a : ℝ) : lowerEnd (Set.Ici a) = a :=
  (lowerEnd_le Set.self_mem_Ici).antisymm <|
    le_lowerEnd_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx

/-- A closed half-line `[a, ∞)` has upper endpoint `⊤`. -/
@[simp]
theorem upperEnd_Ici (a : ℝ) : upperEnd (Set.Ici a) = ⊤ := by
  refine EReal.eq_top_iff_forall_lt _ |>.mpr fun y ↦ ?_
  exact (EReal.coe_lt_coe_iff.mpr ((lt_add_one y).trans_le (le_max_right a _))).trans_le
    (le_upperEnd (Set.mem_Ici.mpr (le_max_left a (y + 1))))

/-- The points `(p, q)` of the extended plane strictly above the diagonal, `p < q`. The point
`(p, q)` stands for a bar born at `p` and dying at `q`. -/
abbrev OffDiag : Type := {x : EReal × EReal // x.1 < x.2}

/-- A persistence diagram: a multiplicity in `ℕ∞` for each point strictly above the diagonal of
the extended plane. -/
abbrev Diagram : Type := OffDiag → ℕ∞

/-- The points of a diagram `D` counted with multiplicity: the pairs `(x, k)` of a point `x` of the
extended plane and an index `k < D x`. A point of multiplicity `n` contributes `n` points, and a
point of multiplicity `⊤` contributes countably many, so matchings of diagrams are partial
bijections of their points. -/
@[ext]
structure Diagram.Pt (D : Diagram) : Type where
  /-- The underlying point of the extended plane. -/
  point : OffDiag
  /-- The index of the copy of `point`, below its multiplicity. -/
  index : ℕ
  index_lt : (index : ℕ∞) < D point

/-- The empty diagram has no points. -/
instance Diagram.Pt.instIsEmptyZero : IsEmpty (Diagram.Pt 0) :=
  ⟨fun x ↦ by simpa using x.index_lt⟩

/-- The number of points of `D` lying over `p` is the multiplicity of `p`. -/
theorem Diagram.encard_setOf_point_eq (D : Diagram) (p : OffDiag) :
    {x : D.Pt | x.point = p}.encard = D p := by
  have hinj : Set.InjOn Diagram.Pt.index {x : D.Pt | x.point = p} := fun x hx y hy hxy ↦
    Diagram.Pt.ext (hx.trans hy.symm) hxy
  have himage : Diagram.Pt.index '' {x : D.Pt | x.point = p} = {k : ℕ | (k : ℕ∞) < D p} := by
    ext k
    refine ⟨?_, fun hk ↦ ⟨⟨p, k, hk⟩, rfl, rfl⟩⟩
    rintro ⟨x, rfl, rfl⟩
    exact x.index_lt
  rw [← hinj.encard_image, himage]
  induction D p using ENat.recTopCoe with
  | top => simp [Set.encard_univ, ENat.card_eq_top_of_infinite]
  | coe n =>
    have hrange : {k : ℕ | (k : ℕ∞) < n} = ↑(Finset.range n) := by
      ext k
      simp
    rw [hrange, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-! ### The diagram of a multiset of bars -/

/-- The persistence diagram of a finite multiset of real bars: the multiplicity of a point
`(b, d)` of the extended plane with `b < d` is the number of bars equal to `(b, d)`. Bars with
`d ≤ b` are dropped, since no point of the diagram lies over them. -/
def Diagram.ofMultiset (D : Multiset (ℝ × ℝ)) : Diagram := fun x =>
  ((D.filter fun q => ((q.1 : EReal), (q.2 : EReal)) = x.val).card : ℕ∞)

/-- Unfolding `TauCeti.Diagram.ofMultiset`. -/
theorem Diagram.ofMultiset_apply (D : Multiset (ℝ × ℝ)) (x : OffDiag) :
    Diagram.ofMultiset D x =
      ((D.filter fun q => ((q.1 : EReal), (q.2 : EReal)) = x.val).card : ℕ∞) :=
  (rfl)

/-- The multiplicity of a point `(b, d)` with real coordinates in `Diagram.ofMultiset D` is the
number of bars of `D` equal to `(b, d)`. -/
@[simp]
theorem Diagram.ofMultiset_apply_coe (D : Multiset (ℝ × ℝ)) {b d : ℝ} (h : (b : EReal) < d) :
    Diagram.ofMultiset D ⟨((b : EReal), (d : EReal)), h⟩ = D.count (b, d) := by
  rw [ofMultiset_apply, Multiset.count_eq_card_filter_eq]
  congr 2
  exact Multiset.filter_congr fun q _ ↦ by simp [Prod.ext_iff, eq_comm]

/-- The diagram of the empty multiset of bars is the empty diagram. -/
@[simp]
theorem Diagram.ofMultiset_zero : Diagram.ofMultiset 0 = 0 := by
  funext x
  simp [ofMultiset_apply]

/-- The diagram of a sum of multisets of bars is the sum of their diagrams. -/
@[simp]
theorem Diagram.ofMultiset_add (D D' : Multiset (ℝ × ℝ)) :
    Diagram.ofMultiset (D + D') = Diagram.ofMultiset D + Diagram.ofMultiset D' := by
  funext x
  simp [ofMultiset_apply, Multiset.filter_add]

/-- Reversed or empty bars, with `q.2 ≤ q.1`, do not change the diagram: no point of the diagram
lies over them. -/
@[simp]
theorem Diagram.ofMultiset_filter_lt (D : Multiset (ℝ × ℝ)) :
    Diagram.ofMultiset (D.filter fun q => q.1 < q.2) = Diagram.ofMultiset D := by
  funext x
  rw [ofMultiset_apply, ofMultiset_apply, Multiset.filter_filter]
  congr 2
  refine Multiset.filter_congr fun q _ => and_iff_left_of_imp fun hq => ?_
  have hx := x.prop
  rw [← hq] at hx
  exact EReal.coe_lt_coe_iff.1 hx

/-- Every point of `Diagram.ofMultiset D` lies over a bar of `D`. -/
theorem Diagram.exists_mem_of_ofMultiset_pt {D : Multiset (ℝ × ℝ)} (x : (ofMultiset D).Pt) :
    ∃ q ∈ D, x.point.val = ((q.1 : EReal), (q.2 : EReal)) := by
  have h := x.index_lt
  rw [ofMultiset_apply] at h
  obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.1 (by exact_mod_cast pos_of_gt h)
  obtain ⟨hqD, hqx⟩ := Multiset.mem_filter.1 hq
  exact ⟨q, hqD, hqx.symm⟩

/-- If every bar in `D.filter P` is proper, the number of points of `Diagram.ofMultiset D`
lying over those bars equals their count with multiplicity. -/
theorem Diagram.encard_setOf_exists_mem_filter_point_eq (D : Multiset (ℝ × ℝ))
    (P : ℝ × ℝ → Prop) [DecidablePred P] (hP : ∀ q ∈ D.filter P, q.1 < q.2) :
    {x : (ofMultiset D).Pt |
        ∃ q ∈ D.filter P, x.point.val = ((q.1 : EReal), (q.2 : EReal))}.encard =
      (D.filter P).card := by
  classical
  set F := (D.filter P).toFinset
  have hfib : ∀ q ∈ F,
      {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))}.encard =
        (D.filter P).count q := by
    intro q hq
    have hq' := Multiset.mem_toFinset.1 hq
    have hlt : (q.1 : EReal) < q.2 := EReal.coe_lt_coe_iff.2 (hP q hq')
    have hset : {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))} =
        {x : (ofMultiset D).Pt | x.point = ⟨((q.1 : EReal), (q.2 : EReal)), hlt⟩} := by
      ext x
      simp [Subtype.ext_iff]
    rw [hset, encard_setOf_point_eq, ofMultiset_apply_coe,
      Multiset.count_filter_of_pos (Multiset.mem_filter.1 hq').2]
  have hS : {x : (ofMultiset D).Pt | ∃ q ∈ D.filter P,
      x.point.val = ((q.1 : EReal), (q.2 : EReal))} =
      ⋃ q ∈ F, {x | x.point.val = ((q.1 : EReal), (q.2 : EReal))} := by
    ext x
    simp [F]
  have hdisj : (F : Set (ℝ × ℝ)).PairwiseDisjoint
      fun q => {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))} :=
    ((pairwise_disjoint_fiber fun x : (ofMultiset D).Pt ↦ x.point.val).comp_of_injective
      (EReal.coe_injective.prodMap EReal.coe_injective)).set_pairwise _
  rw [hS, Finset.set_encard_biUnion F hdisj, Finset.sum_congr rfl hfib]
  exact_mod_cast Multiset.toFinset_sum_count_eq (D.filter P)

section RankE

universe u

variable {R : Type u} [Ring R]

/-- The rank invariant at extended arguments: `rankInv V s t` at real arguments, and `0` as soon
as an argument is `⊥` or `⊤`, where the module is taken to be zero. -/
def rankE (V : PersistenceModule R) (s t : EReal) : ℕ∞ :=
  if s = ⊥ ∨ s = ⊤ ∨ t = ⊥ ∨ t = ⊤ then 0 else rankInv V s.toReal t.toReal

variable {V W : PersistenceModule R}

/-- Unfolding `rankE`. -/
theorem rankE_def (V : PersistenceModule R) (s t : EReal) :
    rankE V s t = if s = ⊥ ∨ s = ⊤ ∨ t = ⊥ ∨ t = ⊤ then 0 else rankInv V s.toReal t.toReal :=
  (rfl)

/-- At real arguments, the extended rank invariant is the rank invariant. -/
@[simp]
theorem rankE_coe_coe (V : PersistenceModule R) (s t : ℝ) : rankE V s t = rankInv V s t := by
  simp [rankE_def]

/-- The extended rank invariant vanishes at a first argument `⊥`. -/
@[simp]
theorem rankE_bot_left (V : PersistenceModule R) (t : EReal) : rankE V ⊥ t = 0 := by
  simp [rankE_def]

/-- The extended rank invariant vanishes at a first argument `⊤`. -/
@[simp]
theorem rankE_top_left (V : PersistenceModule R) (t : EReal) : rankE V ⊤ t = 0 := by
  simp [rankE_def]

/-- The extended rank invariant vanishes at a second argument `⊥`. -/
@[simp]
theorem rankE_bot_right (V : PersistenceModule R) (s : EReal) : rankE V s ⊥ = 0 := by
  simp [rankE_def]

/-- The extended rank invariant vanishes at a second argument `⊤`. -/
@[simp]
theorem rankE_top_right (V : PersistenceModule R) (s : EReal) : rankE V s ⊤ = 0 := by
  simp [rankE_def]

/-- The extended rank invariant of a `q`-tame module is finite across a positive gap. -/
theorem IsQTame.rankE_lt_top (hV : IsQTame V) {s t : EReal} (hst : s < t) : rankE V s t < ⊤ := by
  induction s using EReal.rec with
  | bot => simp
  | top => simp
  | coe s =>
    induction t using EReal.rec with
    | bot => simp
    | top => simp
    | coe t => simpa using isQTame_iff.1 hV s t (EReal.coe_lt_coe_iff.1 hst)

/-- Over a ring with rank–nullity (for instance a division ring), the extended rank invariant
satisfies `rankE V s u + rankE V t v ≤ rankE V t u + rankE V s v` for `s ≤ t ≤ u ≤ v`. -/
theorem rankE_add_rankE_le [HasRankNullity.{0} R] (V : PersistenceModule R) {s t u v : EReal}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    rankE V s u + rankE V t v ≤ rankE V t u + rankE V s v := by
  -- when `t` or `u` is infinite, both summands on the left vanish
  induction t using EReal.rec with
  | bot => simp [le_bot_iff.1 hst]
  | top => simp [top_le_iff.1 htu, top_le_iff.1 ((top_le_iff.1 htu).ge.trans huv)]
  | coe t =>
    induction u using EReal.rec with
    | bot => simp at htu
    | top => simp [top_le_iff.1 huv]
    | coe u =>
      have htu' := EReal.coe_le_coe_iff.1 htu
      -- when `s = ⊥` or `v = ⊤`, one rank on each side remains
      induction s using EReal.rec with
      | top => simp at hst
      | bot =>
        induction v using EReal.rec with
        | bot => simp
        | top => simp
        | coe v => simpa using rankInv_le_rankInv_right V htu' (EReal.coe_le_coe_iff.1 huv)
      | coe s =>
        have hst' := EReal.coe_le_coe_iff.1 hst
        induction v using EReal.rec with
        | bot => simp at huv
        | top => simpa using rankInv_le_rankInv_left V hst' htu'
        | coe v => simpa using rankInv_add_rankInv_le V hst' htu' (EReal.coe_le_coe_iff.1 huv)

/-- The rectangle measure of `[a, b] × [c, d]` for the rank invariant of `V`:
`r(b, c) + r(a, d) - (r(a, c) + r(b, d))` with `r = rankE V`, in the truncated subtraction of
`ℕ∞`. For a `q`-tame module with an interval decomposition and `a ≤ b < c ≤ d`, it counts the bars
containing `b` and `c` but neither `a` nor `d`. -/
def rectMeasure (V : PersistenceModule R) (a b c d : EReal) : ℕ∞ :=
  (rankE V b c + rankE V a d) - (rankE V a c + rankE V b d)

/-- Unfolding `rectMeasure`. -/
theorem rectMeasure_def (V : PersistenceModule R) (a b c d : EReal) :
    rectMeasure V a b c d = (rankE V b c + rankE V a d) - (rankE V a c + rankE V b d) :=
  (rfl)

/-- A rectangle `[a, a] × [c, d]` has measure `0`. -/
@[simp]
theorem rectMeasure_self_left (V : PersistenceModule R) (a c d : EReal) :
    rectMeasure V a a c d = 0 := by
  rw [rectMeasure_def, tsub_self]

/-- A rectangle `[a, b] × [c, c]` has measure `0`. -/
@[simp]
theorem rectMeasure_self_right (V : PersistenceModule R) (a b c : EReal) :
    rectMeasure V a b c c = 0 := by
  rw [rectMeasure_def, add_comm, tsub_self]

/-- **Rectangle measures shrink with the rectangle.** Over a ring with rank–nullity (for instance a
division ring), for a `q`-tame module, the measure of a rectangle `[a', b'] × [c', d']` inside
`[a, b] × [c, d]`, with `b ≤ c`, is at most the measure of the larger rectangle. -/
theorem IsQTame.rectMeasure_le_rectMeasure [HasRankNullity.{0} R] (hV : IsQTame V)
    {a b c d a' b' c' d' : EReal} (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) (hbc : b ≤ c)
    (hc : c ≤ c') (hcd : c' ≤ d') (hd : d' ≤ d) :
    rectMeasure V a' b' c' d' ≤ rectMeasure V a b c d := by
  -- a rectangle with `a' = b'` or `c' = d'` has measure `0`
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  -- to compare two measures `x - z` and `y - w` with `w` finite, compare `x + w` and `y + z`; in
  -- each step below these share the two ranks `m`, and the others are compared by `h`
  have key {x y z w : ℕ∞} (hw : w ≠ ⊤) (m : ℕ∞) {p q : ℕ∞} (h : p ≤ q) (hp : x + w = m + p)
      (hq : y + z = m + q) : x - z ≤ y - w :=
    tsub_le_iff_right.2 <| (ENat.addLECancellable_iff_ne_top.2 hw).add_tsub_cancel_right.ge.trans <|
      (tsub_le_tsub_right (hp.trans_le ((add_le_add_right h m).trans hq.ge)) w).trans
        add_tsub_le_tsub_add
  have hfin {s t u v : EReal} (hsu : s < u) (htv : t < v) : rankE V s u + rankE V t v ≠ ⊤ :=
    (ENat.add_lt_top.2 ⟨hV.rankE_lt_top hsu, hV.rankE_lt_top htv⟩).ne
  have hac := ha.trans_lt (hab.trans_le (hb.trans hbc))
  have hbd := (hbc.trans hc).trans_lt hcd
  -- move one side at a time; each step is one instance of `rankE_add_rankE_le`
  simp only [rectMeasure_def]
  calc
    _ ≤ (rankE V b' c' + rankE V a d') - (rankE V a c' + rankE V b' d') :=
      key (hfin (hac.trans_le hc) (hb.trans_lt hbd)) (rankE V b' c' + rankE V b' d')
        (rankE_add_rankE_le V ha (hab.le.trans (hb.trans (hbc.trans hc))) hcd.le)
        (by ac_rfl) (by ac_rfl)
    _ ≤ (rankE V b c' + rankE V a d') - (rankE V a c' + rankE V b d') :=
      key (hfin (hac.trans_le hc) hbd) (rankE V a d' + rankE V a c')
        (rankE_add_rankE_le V hb (hbc.trans hc) hcd.le) (by ac_rfl) (by ac_rfl)
    _ ≤ (rankE V b c + rankE V a d') - (rankE V a c + rankE V b d') :=
      key (hfin hac hbd) (rankE V a d' + rankE V b d')
        (rankE_add_rankE_le V (ha.trans (hab.le.trans hb)) hbc hc) (by ac_rfl) (by ac_rfl)
    _ ≤ (rankE V b c + rankE V a d) - (rankE V a c + rankE V b d) :=
      key (hfin hac (hbd.trans_le hd)) (rankE V b c + rankE V a c)
        (rankE_add_rankE_le V (ha.trans (hab.le.trans hb)) (hbc.trans (hc.trans hcd.le)) hd)
        (by ac_rfl) (by ac_rfl)

/-- The persistence diagram of a persistence module. The multiplicity of `(p, q)` is the infimum,
over the rectangles `[a, b] × [c, d]` around it, of the rectangle measure `rectMeasure V a b c d`.
The rectangles have `a < p < b < c < q < d`, except that `a = ⊥` is allowed (this is the only
choice when `p = ⊥`) and `d = ⊤` is allowed (the only choice when `q = ⊤`). -/
def rankDiagram (V : PersistenceModule R) : Diagram := fun x ↦
  ⨅ (a : EReal) (b : EReal) (c : EReal) (d : EReal)
    (_ : (a < x.val.1 ∨ a = ⊥) ∧ x.val.1 < b ∧ b < c ∧ c < x.val.2 ∧ (x.val.2 < d ∨ d = ⊤)),
    rectMeasure V a b c d

/-- Unfolding `rankDiagram`. -/
theorem rankDiagram_apply (V : PersistenceModule R) (x : OffDiag) :
    rankDiagram V x =
      ⨅ (a : EReal) (b : EReal) (c : EReal) (d : EReal)
        (_ : (a < x.val.1 ∨ a = ⊥) ∧ x.val.1 < b ∧ b < c ∧ c < x.val.2 ∧ (x.val.2 < d ∨ d = ⊤)),
        rectMeasure V a b c d :=
  (rfl)

end RankE

/-! ### Rectangles around a point above the diagonal -/

/-- A rectangle `[a, b] × [c, d]` around the point `(p, q)`, as in `rankDiagram`. -/
private structure Rect (p q : EReal) where
  a : EReal
  b : EReal
  c : EReal
  d : EReal
  ha : a < p ∨ a = ⊥
  hb : p < b
  hbc : b < c
  hc : c < q
  hd : q < d ∨ d = ⊤

namespace Rect

variable {p q : EReal}

private theorem a_le (R : Rect p q) : R.a ≤ p := by
  rcases R.ha with h | h
  · exact h.le
  · exact h ▸ bot_le

private theorem le_d (R : Rect p q) : q ≤ R.d := by
  rcases R.hd with h | h
  · exact h.le
  · exact h ▸ le_top

private theorem a_le_b (R : Rect p q) : R.a ≤ R.b := R.a_le.trans R.hb.le

private theorem c_le_d (R : Rect p q) : R.c ≤ R.d := R.hc.le.trans R.le_d

/-- A set `S` lies across the rectangle `R` when it contains `b` and `c` but neither `a` nor
`d`. An order-connected set across `R` then has its infimum in `[a, b]` and its supremum in
`[c, d]`. -/
private def Across (S : Set EReal) (R : Rect p q) : Prop :=
  R.b ∈ S ∧ R.c ∈ S ∧ R.a ∉ S ∧ R.d ∉ S

/-- An order-connected set across a rectangle lies across every larger rectangle. -/
private theorem across_of_le {S : Set EReal} (hS : S.OrdConnected) {R R' : Rect p q}
    (ha : R.a ≤ R'.a) (hb : R'.b ≤ R.b) (hc : R.c ≤ R'.c) (hd : R'.d ≤ R.d)
    (h : Across S R') : Across S R := by
  obtain ⟨hb', hc', ha', hd'⟩ := h
  exact ⟨hS.out hb' hc' ⟨hb, R.hbc.le.trans hc⟩, hS.out hb' hc' ⟨hb.trans R.hbc.le, hc⟩,
    fun haS ↦ ha' (hS.out haS hb' ⟨ha, R'.a_le_b⟩),
    fun hdS ↦ hd' (hS.out hc' hdS ⟨R'.c_le_d, hd⟩)⟩

/-- Two rectangles around a point contain a common smaller one. -/
private def inf (R₁ R₂ : Rect p q) : Rect p q where
  a := max R₁.a R₂.a
  b := min R₁.b R₂.b
  c := max R₁.c R₂.c
  d := min R₁.d R₂.d
  ha := by
    rcases R₁.ha with h₁ | h₁ <;> rcases R₂.ha with h₂ | h₂ <;> simp [h₁, h₂]
  hb := lt_min R₁.hb R₂.hb
  hbc := (min_le_left _ _).trans_lt (R₁.hbc.trans_le (le_max_left _ _))
  hc := max_lt R₁.hc R₂.hc
  hd := by
    rcases R₁.hd with h₁ | h₁ <;> rcases R₂.hd with h₂ | h₂ <;> simp [h₁, h₂]

/-- The sets of indices whose order-connected sets lie across a rectangle form a downward-directed
family. -/
private theorem directed_across {ι : Type*} {J : ι → Set EReal} (hJ : ∀ j, (J j).OrdConnected) :
    Directed (· ⊇ ·) fun R : Rect p q ↦ {j | Across (J j) R} :=
  fun R₁ R₂ ↦ ⟨R₁.inf R₂,
    fun j h ↦ across_of_le (hJ j) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
      (min_le_left _ _) h,
    fun j h ↦ across_of_le (hJ j) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _) h⟩

/-- Some rectangle lies around every point above the diagonal. -/
private theorem nonempty (hpq : p < q) : Nonempty (Rect p q) :=
  let ⟨b, hpb, hbq⟩ := exists_between hpq
  let ⟨c, hbc, hcq⟩ := exists_between hbq
  ⟨⟨⊥, b, c, ⊤, .inr rfl, hpb, hbc, hcq, .inr rfl⟩⟩

/-- An order-connected set of extended reals avoiding `⊥` and `⊤` lies across every rectangle
around `(p, q)` exactly when its infimum is `p` and its supremum is `q`. -/
private theorem forall_across_iff {S : Set EReal} (hS : S.OrdConnected) (hbot : ⊥ ∉ S)
    (htop : ⊤ ∉ S) (hpq : p < q) : (∀ R : Rect p q, Across S R) ↔ sInf S = p ∧ sSup S = q := by
  constructor
  · intro h
    obtain ⟨b, hpb, hbq⟩ := exists_between hpq
    obtain ⟨c, hbc, hcq⟩ := exists_between hbq
    refine ⟨le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_),
      le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)⟩
    · -- a point `b'` just above `p` and below `sInf S` would lie in `S`
      obtain ⟨b', hpb', hb'⟩ := exists_between (lt_min hlt hpb)
      have := (h ⟨⊥, b', c, ⊤, .inr rfl, hpb', (hb'.trans_le (min_le_right _ _)).trans hbc,
        hcq, .inr rfl⟩).1
      exact (sInf_le this).not_gt (hb'.trans_le (min_le_left _ _))
    · -- a point `a` between `sInf S` and `p` would lie in `S`, below its point `b`
      obtain ⟨a, hSa, hap⟩ := exists_between hlt
      obtain ⟨y, hy, hya⟩ := sInf_lt_iff.1 hSa
      obtain ⟨hbS, -, haS, -⟩ := h ⟨a, b, c, ⊤, .inl hap, hpb, hbc, hcq, .inr rfl⟩
      exact haS (hS.out hy hbS ⟨hya.le, (hap.trans hpb).le⟩)
    · -- a point `d` between `q` and `sSup S` would lie in `S`, above its point `c`
      obtain ⟨d, hqd, hdS⟩ := exists_between hlt
      obtain ⟨y, hy, hdy⟩ := lt_sSup_iff.1 hdS
      obtain ⟨-, hcS, -, hdS'⟩ := h ⟨⊥, b, c, d, .inr rfl, hpb, hbc, hcq, .inl hqd⟩
      exact hdS' (hS.out hcS hy ⟨(hcq.trans hqd).le, hdy.le⟩)
    · -- a point `c'` just below `q` and above `sSup S` would lie in `S`
      obtain ⟨c', hc', hc'q⟩ := exists_between (max_lt hlt hbq)
      have := (h ⟨⊥, b, c', ⊤, .inr rfl, hpb, (le_max_right _ _).trans_lt hc', hc'q,
        .inr rfl⟩).2.1
      exact (le_sSup this).not_gt ((le_max_left _ _).trans_lt hc')
  · rintro ⟨rfl, rfl⟩ R
    refine ⟨hS.Ioo_sInf_sSup_subset ⟨R.hb, R.hbc.trans R.hc⟩,
      hS.Ioo_sInf_sSup_subset ⟨R.hb.trans R.hbc, R.hc⟩, fun haS ↦ ?_, fun hdS ↦ ?_⟩
    · rcases R.ha with ha | ha
      · exact (sInf_le haS).not_gt ha
      · exact hbot (ha ▸ haS)
    · rcases R.hd with hd | hd
      · exact (le_sSup hdS).not_gt hd
      · exact htop (hd ▸ hdS)

end Rect

section Decomposition

variable {R : Type} [Ring R] [StrongRankCondition R] {V : PersistenceModule R}

/-- For an interval decomposition and `s ≤ t`, the extended rank invariant counts the intervals
containing `s` and `t`, seen in `EReal`. -/
private theorem rankE_eq_encard (D : IntervalDecomposition R V) {s t : EReal} (hst : s ≤ t) :
    rankE V s t = {j | s ∈ Real.toEReal '' D.I j ∧ t ∈ Real.toEReal '' D.I j}.encard := by
  induction s using EReal.rec with
  | bot => simp
  | top => simp
  | coe s =>
    induction t using EReal.rec with
    | bot => simp
    | top => simp
    | coe t =>
      rw [rankE_coe_coe, rankInv_eq_encard_of_decomposition D (EReal.coe_le_coe_iff.1 hst)]
      simp

/-- For a `q`-tame module with an interval decomposition and `a ≤ b ≤ c ≤ d`, the rectangle
measure of `[a, b] × [c, d]` counts the intervals containing `b` and `c` but neither `a` nor `d`. -/
theorem IntervalDecomposition.rectMeasure_eq_encard (D : IntervalDecomposition R V)
    (hV : IsQTame V) {a b c d : EReal} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rectMeasure V a b c d =
      {j | b ∈ Real.toEReal '' D.I j ∧ c ∈ Real.toEReal '' D.I j ∧
        a ∉ Real.toEReal '' D.I j ∧ d ∉ Real.toEReal '' D.I j}.encard := by
  -- if `a = c` or `b = d`, the rectangle is degenerate and both sides vanish
  rcases (hab.trans hbc).lt_or_eq with hac | rfl
  swap
  · obtain rfl := le_antisymm hab hbc
    rw [rectMeasure_self_left, eq_comm, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun j h ↦ h.2.2.1 h.1
  rcases (hbc.trans hcd).lt_or_eq with hbd | rfl
  swap
  · obtain rfl := le_antisymm hbc hcd
    rw [rectMeasure_self_right, eq_comm, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun j h ↦ h.2.2.2 h.1
  have h := Set.encard_mem_mem_notMem_notMem_add (fun j ↦ (D.ordConnected j).image_realToEReal)
    hab hbc hcd
  rw [← rankE_eq_encard D hbc, ← rankE_eq_encard D (hab.trans (hbc.trans hcd)),
    ← rankE_eq_encard D (hab.trans hbc), ← rankE_eq_encard D (hbc.trans hcd)] at h
  have hfin : rankE V a c + rankE V b d ≠ ⊤ :=
    (ENat.add_lt_top.2 ⟨hV.rankE_lt_top hac, hV.rankE_lt_top hbd⟩).ne
  rw [rectMeasure_def, ← h, (ENat.addLECancellable_iff_ne_top.2 hfin).add_tsub_cancel_right]

/-- **The diagram of a decomposition.** For a `q`-tame module and any interval decomposition of it,
the multiplicity of a point `(p, q)` of the diagram is the number of intervals with lower endpoint
`p` and upper endpoint `q` (Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of
Persistence Modules*, Cor 3.27). -/
theorem rankDiagram_eq_encard_of_decomposition (hV : IsQTame V) (D : IntervalDecomposition R V)
    (x : OffDiag) :
    rankDiagram V x = {j | lowerEnd (D.I j) = x.val.1 ∧ upperEnd (D.I j) = x.val.2}.encard := by
  obtain ⟨⟨p, q⟩, hpq⟩ := x
  -- the intervals, seen in `EReal`, are order-connected
  have hJ (j : D.ι) := (D.ordConnected j).image_realToEReal
  set J : D.ι → Set EReal := fun j ↦ Real.toEReal '' D.I j
  -- the measure of each rectangle counts the intervals lying across it
  have hmeas (r : Rect p q) : rectMeasure V r.a r.b r.c r.d = {j | Rect.Across (J j) r}.encard :=
    D.rectMeasure_eq_encard hV r.a_le_b r.hbc.le r.c_le_d
  -- the intervals lying across every rectangle are those with endpoints `p` and `q`
  have hinter : ⋂ r : Rect p q, {j | Rect.Across (J j) r} =
      {j | lowerEnd (D.I j) = p ∧ upperEnd (D.I j) = q} := by
    ext j
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, lowerEnd_def, upperEnd_def]
    exact Rect.forall_across_iff (hJ j) (by simp [J]) (by simp [J]) hpq
  -- some rectangle realises the intersection, since every rectangle is crossed by finitely many
  -- intervals
  obtain ⟨r₀⟩ := Rect.nonempty hpq
  have hfin : {j | Rect.Across (J j) r₀}.Finite := by
    rw [← Set.encard_lt_top_iff, ← hmeas]
    exact tsub_le_self.trans_lt (ENat.add_lt_top.2 ⟨hV.rankE_lt_top r₀.hbc,
      hV.rankE_lt_top (r₀.a_le_b.trans_lt (r₀.hbc.trans_le r₀.c_le_d))⟩)
  obtain ⟨r, hr⟩ := (Rect.directed_across hJ).exists_eq_iInter_of_finite hfin
  rw [rankDiagram_apply]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le r.a <| iInf_le_of_le r.b <| iInf_le_of_le r.c <| iInf_le_of_le r.d <|
      iInf_le_of_le ⟨r.ha, r.hb, r.hbc, r.hc, r.hd⟩ ?_
    rw [hmeas, hr, hinter]
  · simp only [le_iInf_iff]
    rintro a b c d ⟨ha, hb, hbc, hc, hd⟩
    rw [hmeas ⟨a, b, c, d, ha, hb, hbc, hc, hd⟩, ← hinter]
    exact Set.encard_le_encard (Set.iInter_subset _ _)

/-- For a `q`-tame module over a ring with the strong rank condition, finitely many intervals of a
decomposition have given endpoints `p < q`. -/
theorem IntervalDecomposition.finite_setOf_lowerEnd_eq_upperEnd_eq (hV : IsQTame V)
    (D : IntervalDecomposition R V) (x : OffDiag) :
    {j | lowerEnd (D.I j) = x.val.1 ∧ upperEnd (D.I j) = x.val.2}.Finite := by
  -- such bars contain two reals `r₁ < r₂` between the endpoints, and the bars containing both are
  -- at most as many as the rank of `V_{r₁} → V_{r₂}`
  obtain ⟨r₁, hp, hr₁⟩ := EReal.lt_iff_exists_real_btwn.1 x.property
  obtain ⟨r₂, hr, hq⟩ := EReal.lt_iff_exists_real_btwn.1 hr₁
  have hr' := EReal.coe_lt_coe_iff.1 hr
  refine Set.Finite.subset (s := {j | r₁ ∈ D.I j ∧ r₂ ∈ D.I j}) ?_ fun j hj ↦ ?_
  · rw [← Set.encard_lt_top_iff, ← rankInv_eq_encard_of_decomposition D hr'.le]
    exact isQTame_iff.1 hV _ _ hr'
  · obtain ⟨hl, hu⟩ := hj
    exact ⟨(D.ordConnected j).mem_of_lowerEnd_lt_of_lt_upperEnd (hl ▸ hp) (hu ▸ hr₁),
      (D.ordConnected j).mem_of_lowerEnd_lt_of_lt_upperEnd (hl ▸ hp.trans hr) (hu ▸ hq)⟩

/-- **The points of the diagram are the bars.** For a `q`-tame module over a ring with the strong
rank condition and any interval decomposition of it, the points of the diagram counted with
multiplicity are in bijection with the intervals of positive length of the decomposition, each
point being the pair of endpoints of its interval. The remaining intervals are single points,
which the diagram does not see. -/
theorem IntervalDecomposition.exists_equiv_rankDiagram_pt (hV : IsQTame V)
    (D : IntervalDecomposition R V) :
    ∃ e : {j // lowerEnd (D.I j) < upperEnd (D.I j)} ≃ (rankDiagram V).Pt,
      ∀ j, (e j).point.val = (lowerEnd (D.I j), upperEnd (D.I j)) := by
  -- the point of the extended plane of a bar of positive length
  let f : {j // lowerEnd (D.I j) < upperEnd (D.I j)} → OffDiag := fun j ↦
    ⟨(lowerEnd (D.I j), upperEnd (D.I j)), j.property⟩
  -- over each point, the bars and the points of the diagram are equinumerous finite sets
  have hfiber (x : OffDiag) :
      Nonempty ({j // f j = x} ≃ {y : (rankDiagram V).Pt // y.point = x}) := by
    set S := {j | lowerEnd (D.I j) = x.val.1 ∧ upperEnd (D.I j) = x.val.2}
    have e : {j // f j = x} ≃ S :=
      { toFun j := ⟨j.val.val, Prod.ext_iff.1 (congrArg Subtype.val j.property)⟩
        invFun j := ⟨⟨j.val, j.property.1 ▸ j.property.2 ▸ x.property⟩,
          Subtype.ext (Prod.ext j.property.1 j.property.2)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hS := D.finite_setOf_lowerEnd_eq_upperEnd_eq hV x
    have hcard : S.encard = {y : (rankDiagram V).Pt | y.point = x}.encard := by
      rw [Diagram.encard_setOf_point_eq, rankDiagram_eq_encard_of_decomposition hV D]
    have := hS.to_subtype
    have := (hS.finite_of_encard_le hcard.ge).to_subtype
    exact (nonempty_equiv_of_enatCard_eq hcard).map e.trans
  let σ x := (hfiber x).some
  exact ⟨Equiv.ofFiberEquiv σ, fun j ↦ congrArg Subtype.val (Equiv.ofFiberEquiv_map σ j)⟩

end Decomposition

section RankInvariant

variable {R S : Type*} [Ring R] [Ring S] {V : PersistenceModule R} {W : PersistenceModule S}

/-- Persistence modules with the same rank invariant, possibly over different rings, have the same
extended rank invariant. -/
theorem rankE_congr (h : ∀ s t, rankInv V s t = rankInv W s t) (s t : EReal) :
    rankE V s t = rankE W s t := by
  simp only [rankE_def, h]

/-- Persistence modules with the same rank invariant, possibly over different rings, have the same
rectangle measures. -/
theorem rectMeasure_congr (h : ∀ s t, rankInv V s t = rankInv W s t) (a b c d : EReal) :
    rectMeasure V a b c d = rectMeasure W a b c d := by
  simp only [rectMeasure_def, rankE_congr h]

/-- Persistence modules with the same rank invariant, possibly over different rings, have the same
persistence diagram. -/
theorem rankDiagram_congr (h : ∀ s t, rankInv V s t = rankInv W s t) :
    rankDiagram V = rankDiagram W := by
  funext x
  simp only [rankDiagram_apply, rectMeasure_congr h]

end RankInvariant

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

variable {R : Type*} [Ring R] {V W : PersistenceModule R}

/-- Isomorphic persistence modules have the same extended rank invariant. -/
theorem rankE_congr (e : V ≅ W) (s t : EReal) : rankE V s t = rankE W s t :=
  TauCeti.rankE_congr e.rankInv_congr s t

/-- Isomorphic persistence modules have the same rectangle measures. -/
theorem rectMeasure_congr (e : V ≅ W) (a b c d : EReal) :
    rectMeasure V a b c d = rectMeasure W a b c d :=
  TauCeti.rectMeasure_congr e.rankInv_congr a b c d

/-- Isomorphic persistence modules have the same persistence diagram. -/
theorem rankDiagram_congr (e : V ≅ W) : rankDiagram V = rankDiagram W :=
  TauCeti.rankDiagram_congr e.rankInv_congr

end CategoryTheory.Iso
