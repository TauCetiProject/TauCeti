/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.Order.Thin
public import Mathlib.Order.Grade
import TauCeti.Order.Chain
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Chain.WithBotTop
import TauCeti.Order.Grade.MaxChain

/-!
# Order complexes of graded and of thin posets

Let `P` be a nonempty partial order and let `WithBot (WithTop P)` be `P` with a new least and a new
greatest element. Properties of the order complex of `P`, whose faces are the nonempty finite chains
of `P`, translate into properties of `WithBot (WithTop P)`:

* the order complex is pure of dimension `d` if and only if `WithBot (WithTop P)` is graded of rank
  `d + 2` (`isPure_orderComplex_iff_exists_gradeMinOrder`);
* in that case every ridge of the order complex lies in exactly two facets if and only if
  `WithBot (WithTop P)` is thin (`isThin_withBot_withTop_iff_isPseudomanifoldOfDim`).

So the ridge condition of a pseudomanifold, one of the hypotheses under which a shellable complex is
a sphere, can be read off from the intervals of rank two.

For `1 ≤ d`, thinness of `WithBot (WithTop P)` is also expressed inside `P`
(`isThin_withBot_withTop_iff_of_isPure`): `P` is thin, every element of rank one covers exactly two
minimal elements, and every element of corank one is covered by exactly two maximal elements. The
conditions at the two ends cannot be omitted: a two-element chain is thin, but its order complex is
an edge, whose ends lie in one facet each.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984),
  7--16, Section 4.
* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Section 3, for
  thinness without the two added elements.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TauCeti

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-! ### Purity and gradings -/

namespace AbstractSimplicialComplex

/-- The order complex of a nonempty partial order is pure of dimension `d` if and only if every
maximal chain has `d + 1` elements. -/
theorem isPure_orderComplex_iff_forall_isMaxChain [Nonempty P] :
    IsPure (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = d + 1 := by
  refine ⟨fun h C hC => ?_, fun h => isPure_iff.mpr fun σ hσ => ?_⟩
  · have hfin : C.Finite := by
      by_contra hinf
      obtain ⟨s, hsC, hs⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 2)
      have := h.card_le (σ := s) (mem_orderComplex_iff.mpr
        ⟨card_pos.mp (by omega), hC.isChain.mono hsC⟩)
      omega
    lift C to Finset P using hfin
    obtain ⟨τ, hτ, hsub, hcard⟩ := h.exists_coface (σ := C)
      (mem_orderComplex_iff.mpr ⟨coe_nonempty.mp (hC.nonempty_iff.mp ‹_›), hC.isChain⟩)
    have hCτ : C = τ := coe_injective (hC.2 (mem_orderComplex_iff.mp hτ).2 (coe_subset.mpr hsub))
    rw [Set.ncard_coe_finset, hCτ, hcard]
  · obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
    obtain ⟨C, hC, hσC⟩ := hchain.exists_maxChain
    have hcard := h C hC
    lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
    rw [Set.ncard_coe_finset] at hcard
    exact ⟨C, mem_orderComplex_iff.mpr ⟨hne.mono (coe_subset.mp hσC), hC.isChain⟩,
      coe_subset.mp hσC, hcard⟩

/-- **Purity of the order complex is gradedness.** The order complex of a nonempty partial order `P`
is pure of dimension `d` if and only if `P` with a least and a greatest element adjoined is graded
of rank `d + 2`. -/
theorem isPure_orderComplex_iff_exists_gradeMinOrder [Nonempty P] :
    IsPure (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∃ g : GradeMinOrder ℕ (WithBot (WithTop P)),
        @grade ℕ (WithBot (WithTop P)) _ _ g.toGradeOrder ⊤ = d + 2 := by
  rw [isPure_orderComplex_iff_forall_isMaxChain, ← WithTop.forall_isMaxChain_ncard_eq_iff,
    ← WithBot.forall_isMaxChain_ncard_eq_iff]
  have card_eq (g : GradeMinOrder ℕ (WithBot (WithTop P))) {D : Set (WithBot (WithTop P))}
      (hD : IsMaxChain (· ≤ ·) D) :
      D.ncard = @grade ℕ (WithBot (WithTop P)) _ _ g.toGradeOrder ⊤ + 1 :=
    hD.ncard_eq_grade_add_one ⟨hD.top_mem, fun _ _ => le_top⟩
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ D hD => by rw [card_eq g hD, hg]⟩
  obtain ⟨g⟩ := nonempty_gradeMinOrder_of_ncard_eq h
  obtain ⟨D, hD, -⟩ :=
    (IsChain.empty (α := WithBot (WithTop P)) (r := (· ≤ ·))).exists_maxChain
  have := card_eq g hD
  rw [h D hD] at this
  exact ⟨g, by omega⟩

/-- The order complexes of a partial order and of its dual are pure in the same dimensions. -/
@[simp]
theorem isPure_orderComplex_orderDual_iff :
    IsPure (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex d ↔
      IsPure (orderComplex P).toPreAbstractSimplicialComplex d := by
  classical
  rw [← map_toDual_orderComplex, isPure_map_iff _ OrderDual.toDual.injective]

end AbstractSimplicialComplex

/-! ### Ridges of the order complex -/

section Ridge

variable {C : Finset P} {x y z : P}

/-- A chain of a poset with pure order complex lies in a finite maximal chain. -/
private theorem exists_isMaxChain_superset [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {s : Set P}
    (hs : IsChain (· ≤ ·) s) :
    ∃ C : Finset P, IsMaxChain (· ≤ ·) (C : Set P) ∧ s ⊆ C ∧ C.card = d + 1 := by
  obtain ⟨C, hC, hsC⟩ := hs.exists_maxChain
  have hcard := isPure_orderComplex_iff_forall_isMaxChain.mp hP C hC
  lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
  exact ⟨C, hC, hsC, by rwa [Set.ncard_coe_finset] at hcard⟩

/-- An element `w` lies above everything in the maximal chain `C` below `y` and below everything in
`C` above `y` exactly when it is a new element comparable to the rest of `C`. -/
private theorem forall_lt_and_forall_gt_iff [DecidableEq P]
    (hC : IsMaxChain (· ≤ ·) (C : Set P)) (hy : y ∈ C) (w : P) :
    ((∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c) ↔
      w ∉ C.erase y ∧ ∀ c ∈ C.erase y, w ≤ c ∨ c ≤ w := by
  obtain ⟨hchain, hmax⟩ := isMaxChain_le_iff_forall.mp hC
  refine ⟨fun ⟨hlo, hhi⟩ => ⟨fun hw => ?_, fun c hc => ?_⟩, fun ⟨hw, hcomp⟩ => ?_⟩
  · obtain ⟨hne, hwC⟩ := mem_erase.mp hw
    rcases hchain.total hwC hy with h | h
    · exact (hlo w hwC (h.lt_of_ne hne)).false
    · exact (hhi w hwC (h.lt_of_ne' hne)).false
  · obtain ⟨hne, hcC⟩ := mem_erase.mp hc
    rcases hchain.total hcC hy with h | h
    · exact .inr (hlo c hcC (h.lt_of_ne hne)).le
    · exact .inl (hhi c hcC (h.lt_of_ne' hne)).le
  · have mem_of (hwy : w ≤ y ∨ y ≤ w) : w ∈ C := hmax w fun c hc => by
      by_cases hcy : c = y
      · exact hcy ▸ hwy
      · exact hcomp c (mem_erase.mpr ⟨hcy, hc⟩)
    refine ⟨fun c hc hcy => ?_, fun c hc hyc => ?_⟩
    · have hc' := mem_erase.mpr ⟨hcy.ne, hc⟩
      have hne : c ≠ w := ne_of_mem_of_not_mem hc' hw
      refine ((hcomp c hc').resolve_left fun hwc => ?_).lt_of_ne hne
      exact hw (mem_erase.mpr ⟨(hwc.trans_lt hcy).ne, mem_of (.inl (hwc.trans hcy.le))⟩)
    · have hc' := mem_erase.mpr ⟨hyc.ne', hc⟩
      have hne : c ≠ w := ne_of_mem_of_not_mem hc' hw
      refine ((hcomp c hc').resolve_right fun hcw => ?_).lt_of_ne' hne
      exact hw (mem_erase.mpr ⟨(hyc.trans_le hcw).ne', mem_of (.inr (hyc.le.trans hcw))⟩)

/-- The facets that contain the ridge obtained by removing `y` from a maximal chain `C` correspond
to the elements that can take the place of `y`, namely those above everything in `C` below `y` and
below everything in `C` above `y`. -/
private theorem ncard_facets_erase [DecidableEq P] (hC : IsMaxChain (· ≤ ·) (C : Set P))
    (hcard : C.card = d + 1) (hy : y ∈ C) :
    {τ | τ ∈ (orderComplex P).toPreAbstractSimplicialComplex ∧ C.erase y ⊆ τ ∧
        τ.card = d + 1}.ncard =
      {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c}.ncard := by
  have herase : (C.erase y).card = d := by rw [card_erase_of_mem hy, hcard, Nat.add_sub_cancel]
  have himage : {τ | τ ∈ (orderComplex P).toPreAbstractSimplicialComplex ∧ C.erase y ⊆ τ ∧
      τ.card = d + 1} = (fun w => insert w (C.erase y)) ''
        {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_lt_and_forall_gt_iff hC hy]
    refine ⟨fun ⟨hτ, hsub, hτcard⟩ => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [herase, hτcard]⟩
      exact ⟨w, ⟨hw, fun c hc => le_or_le_of_mem_orderComplex hτ (mem_insert_self _ _)
        (mem_insert_of_mem hc)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hcomp⟩, rfl⟩
      refine ⟨mem_orderComplex_iff.mpr ⟨insert_nonempty _ _, ?_⟩, subset_insert _ _, by
        rw [card_insert_of_notMem hw, herase]⟩
      rw [coe_insert]
      exact (hC.isChain.mono (coe_subset.mpr (erase_subset _ _))).insert fun c hc _ => hcomp c hc
  rw [himage, Set.InjOn.ncard_image]
  intro w hw w' _ heq
  exact (insert_inj ((forall_lt_and_forall_gt_iff hC hy w).mp hw).1).mp heq

/-- If `y` covers the element `x` of the chain, being above everything in the chain below `y` means
being above `x`. -/
private theorem forall_lt_iff_of_covBy (hC : IsMaxChain (· ≤ ·) (C : Set P)) (hx : x ∈ C)
    (hxy : x ⋖ y) {w : P} : (∀ c ∈ C, c < y → c < w) ↔ x < w := by
  refine ⟨fun h => h x hx hxy.lt, fun h c hc hcy => lt_of_le_of_lt ?_ h⟩
  by_contra hcx
  exact hxy.2 (((hC.isChain.total hc hx).resolve_left hcx).lt_of_not_ge hcx) hcy

/-- The dual of `forall_lt_iff_of_covBy`. -/
private theorem forall_gt_iff_of_covBy (hC : IsMaxChain (· ≤ ·) (C : Set P)) (hz : z ∈ C)
    (hyz : y ⋖ z) {w : P} : (∀ c ∈ C, y < c → w < c) ↔ w < z := by
  refine ⟨fun h => h z hz hyz.lt, fun h c hc hyc => lt_of_lt_of_le h ?_⟩
  by_contra hzc
  exact hyz.2 hyc (((hC.isChain.total hc hz).resolve_right hzc).lt_of_not_ge hzc)

private theorem forall_lt_iff_of_isMin (hy : IsMin y) {w : P} :
    (∀ c ∈ C, c < y → c < w) ↔ True :=
  iff_true_intro fun _ _ hcy => (hy.not_lt hcy).elim

private theorem forall_gt_iff_of_isMax (hy : IsMax y) {w : P} :
    (∀ c ∈ C, y < c → w < c) ↔ True :=
  iff_true_intro fun _ _ hyc => (hy.not_lt hyc).elim

/-- One half of `isThin_withBot_withTop_iff_isPseudomanifoldOfDim`. -/
private theorem isPseudomanifoldOfDim_of_isThin [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d)
    (h : IsThin (WithBot (WithTop P))) :
    IsPseudomanifoldOfDim (orderComplex P).toPreAbstractSimplicialComplex d := by
  classical
  obtain ⟨hthin, hbot, htop, hboth⟩ := isThin_withBot_withTop_iff.mp h
  refine isPseudomanifoldOfDim_iff.mpr fun ρ hρ hρcard => ?_
  have hchain : IsChain (· ≤ ·) (ρ : Set P) := by
    rcases hρ with rfl | hρ
    · simp
    · exact (mem_orderComplex_iff.mp hρ).2
  -- Write the ridge as a maximal chain with one element `y` removed.
  obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP hchain
  obtain ⟨y, hyρ, hins⟩ :=
    exists_eq_insert_iff.mpr ⟨coe_subset.mp hsub, by rw [hρcard, hcard]⟩
  have hy : y ∈ C := hins ▸ mem_insert_self y ρ
  rw [← erase_insert hyρ, hins, ncard_facets_erase hC hcard hy]
  rcases hC.isMin_or_exists_covBy C.finite_toSet hy with hmin | ⟨x, hx, hxy⟩ <;>
    rcases hC.isMax_or_exists_covBy C.finite_toSet hy with hmax | ⟨z, hz, hyz⟩
  · simpa only [forall_lt_iff_of_isMin hmin, forall_gt_iff_of_isMax hmax, and_true,
      Set.ofPred_true, Set.ncard_univ] using hboth hmin hmax
  · simpa only [forall_lt_iff_of_isMin hmin, forall_gt_iff_of_covBy hC hz hyz, true_and,
      Set.Iio_def] using hbot hmin hyz
  · simpa only [forall_lt_iff_of_covBy hC hx hxy, forall_gt_iff_of_isMax hmax, and_true,
      Set.Ioi_def] using htop hxy hmax
  · simpa only [forall_lt_iff_of_covBy hC hx hxy, forall_gt_iff_of_covBy hC hz hyz, Set.Ioo_def]
      using isThin_iff_ncard_Ioo.mp hthin hxy hyz

/-- The other half of `isThin_withBot_withTop_iff_isPseudomanifoldOfDim`. -/
private theorem isThin_of_isPseudomanifoldOfDim [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d)
    (hK : IsPseudomanifoldOfDim (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsThin (WithBot (WithTop P)) := by
  classical
  rw [isThin_withBot_withTop_iff]
  -- The ridge condition for a maximal chain with one element removed.
  have count {C : Finset P} (hC : IsMaxChain (· ≤ ·) (C : Set P)) (hcard : C.card = d + 1)
      {y : P} (hy : y ∈ C) :
      {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c}.ncard = 2 := by
    rw [← ncard_facets_erase hC hcard hy]
    refine isPseudomanifoldOfDim_iff.mp hK ?_ (by
      rw [card_erase_of_mem hy, hcard, Nat.add_sub_cancel])
    refine (C.erase y).eq_empty_or_nonempty.imp_right fun hne => ?_
    exact mem_orderComplex_iff.mpr ⟨hne, hC.isChain.mono (coe_subset.mpr (erase_subset _ _))⟩
  refine ⟨isThin_iff_ncard_Ioo.mpr fun x y z hxy hyz => ?_, fun x y hx hxy => ?_,
    fun x y hxy hy => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP
      (s := {x, y, z}) ((IsChain.pair hyz.le).insert fun b hb _ => .inl <| by
        rcases hb with rfl | rfl
        exacts [hxy.le, hxy.le.trans hyz.le])
    simpa only [forall_lt_iff_of_covBy hC (hsub (by simp)) hxy,
      forall_gt_iff_of_covBy hC (hsub (by simp)) hyz, Set.Ioo_def]
      using count hC hcard (y := y) (hsub (by simp))
  · obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP (IsChain.pair hxy.le)
    simpa only [forall_lt_iff_of_isMin hx, forall_gt_iff_of_covBy hC (hsub (by simp)) hxy,
      true_and, Set.Iio_def] using count hC hcard (y := x) (hsub (by simp))
  · obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP (IsChain.pair hxy.le)
    simpa only [forall_lt_iff_of_covBy hC (hsub (by simp)) hxy, forall_gt_iff_of_isMax hy,
      and_true, Set.Ioi_def] using count hC hcard (y := y) (hsub (by simp))
  · obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP (IsChain.singleton (a := x))
    simpa only [forall_lt_iff_of_isMin hx, forall_gt_iff_of_isMax hx', and_true,
      Set.ofPred_true, Set.ncard_univ] using count hC hcard (y := x) (hsub (by simp))

/-- **Thinness is the ridge condition of the order complex.** Let `P` be a nonempty partial order
whose order complex is pure of dimension `d`. Then `P` with a least and a greatest element adjoined
is thin if and only if every ridge of the order complex lies in exactly two facets. -/
theorem isThin_withBot_withTop_iff_isPseudomanifoldOfDim [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsThin (WithBot (WithTop P)) ↔
      IsPseudomanifoldOfDim (orderComplex P).toPreAbstractSimplicialComplex d :=
  ⟨isPseudomanifoldOfDim_of_isThin hP, isThin_of_isPseudomanifoldOfDim hP⟩

end Ridge

/-! ### Thinness inside the poset -/

/-- In a poset with pure order complex, all elements below a cover of a minimal element are
minimal. -/
private theorem isMin_of_lt_of_covBy
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {w x y : P} (hx : IsMin x)
    (hxy : x ⋖ y) (hwy : w < y) : IsMin w := by
  classical
  have : Nonempty P := ⟨x⟩
  by_contra hw
  obtain ⟨u, huw⟩ := not_isMin_iff.mp hw
  -- In a maximal chain through `x` and `y`, replacing `x` by `u < w` gives too long a chain.
  obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP (IsChain.pair hxy.le)
  have hxC : x ∈ C := hsub (by simp)
  have hyC : y ∈ C := hsub (by simp)
  have hle : ∀ c ∈ C.erase x, y ≤ c := fun c hc => by
    obtain ⟨hne, hcC⟩ := mem_erase.mp hc
    have hxc : x < c := ((hC.isChain.total hxC hcC).elim id fun h => hx h).lt_of_ne' hne
    exact (hC.isChain.total hcC hyC).elim
      (fun h => (h.lt_or_eq.resolve_left fun hlt => hxy.2 hxc hlt).ge) id
  have hwC : w ∉ C.erase x := fun h => (hwy.trans_le (hle w h)).false
  have huC : u ∉ insert w (C.erase x) := by
    rw [mem_insert]
    rintro (rfl | h)
    exacts [huw.false, ((huw.trans hwy).trans_le (hle u h)).false]
  have hchain : IsChain (· ≤ ·) ((insert u (insert w (C.erase x)) : Finset P) : Set P) := by
    rw [coe_insert, coe_insert]
    refine ((hC.isChain.mono (coe_subset.mpr (erase_subset _ _))).insert fun c hc _ =>
      .inl (hwy.le.trans (hle c hc))).insert fun c hc _ => .inl ?_
    rcases hc with rfl | hc
    exacts [huw.le, (huw.trans hwy).le.trans (hle c hc)]
  have := hP.card_le (mem_orderComplex_iff.mpr ⟨insert_nonempty _ _, hchain⟩)
  rw [card_insert_of_notMem huC, card_insert_of_notMem hwC, card_erase_of_mem hxC, hcard] at this
  omega

/-- **Thinness in terms of `P` itself.** Let the order complex of `P` be pure of dimension `d` with
`1 ≤ d`. Then `P` with a least and a greatest element adjoined is thin if and only if `P` is thin,
every element of rank one covers exactly two minimal elements, and every element of corank one is
covered by exactly two maximal elements. Here `y` has rank one when it is not minimal and every
element below it is minimal, and `Set.Iio y` is then the set of elements covered by `y`. -/
theorem isThin_withBot_withTop_iff_of_isPure
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) (hd : 1 ≤ d) :
    IsThin (WithBot (WithTop P)) ↔ IsThin P ∧
      (∀ y : P, ¬ IsMin y → (∀ x < y, IsMin x) → (Set.Iio y).ncard = 2) ∧
      ∀ x : P, ¬ IsMax x → (∀ z, x < z → IsMax z) → (Set.Ioi x).ncard = 2 := by
  rw [isThin_withBot_withTop_iff]
  refine and_congr_right fun _ =>
    ⟨fun ⟨hbot, htop, _⟩ => ⟨fun y hy hmin => ?_, fun x hx hmax => ?_⟩,
    fun ⟨hbot, htop⟩ => ⟨fun x y hx hxy => ?_, fun x y hxy hy => ?_, fun x hx hx' => ?_⟩⟩
  · obtain ⟨x, hxy⟩ := not_isMin_iff.mp hy
    exact hbot (hmin x hxy) ⟨hxy, fun w hxw hwy => (hmin w hwy).not_lt hxw⟩
  · obtain ⟨z, hxz⟩ := not_isMax_iff.mp hx
    exact htop ⟨hxz, fun w hxw hwz => (hmax w hxw).not_lt hwz⟩ (hmax z hxz)
  · exact hbot y hxy.lt.not_isMin fun w hwy => isMin_of_lt_of_covBy hP hx hxy hwy
  · exact htop x hxy.lt.not_isMax fun w hxw =>
      (isMin_of_lt_of_covBy (isPure_orderComplex_orderDual_iff.mpr hP) hy.toDual hxy.toDual
        (OrderDual.toDual_lt_toDual.mpr hxw)).ofDual
  · -- An element both minimal and maximal is a maximal chain, which is too short for `1 ≤ d`.
    have : Nonempty P := ⟨x⟩
    obtain ⟨C, hC, hsub, hcard⟩ := exists_isMaxChain_superset hP (IsChain.singleton (a := x))
    have hxC : x ∈ C := hsub rfl
    obtain ⟨c, hcC, hne⟩ := exists_mem_ne (by omega : 1 < C.card) x
    exact (hne ((hC.isChain.total hcC hxC).elim (fun h => h.antisymm (hx h))
      fun h => (hx' h).antisymm h)).elim

end TauCeti
