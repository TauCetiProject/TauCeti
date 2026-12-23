/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
public import TauCeti.AlgebraicTopology.Persistence.Interleaving
import TauCeti.Basic.PEquiv

/-!
# The interleaving distance of decomposable modules is at most the bottleneck distance

The isometry theorem of persistence (Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of
Persistence Modules*, Thm 5.14; Oudot, *Persistence Theory*, Thm 3.1) identifies the interleaving
distance of two `q`-tame persistence modules with the bottleneck distance of their diagrams. This
file proves the inequality `d_I ≤ d_B` for `q`-tame modules that have interval decompositions
(Chazal–de Silva–Glisse–Oudot, Thm 5.11).

The argument works bar by bar. Two interval modules whose lower endpoints and whose upper endpoints
are less than `ε` apart are `ε`-interleaved by partial identities, and an interval module whose
endpoints are less than `2ε` apart is `ε`-interleaved with zero. For a `q`-tame module, the points
of the diagram, counted with multiplicity, are in bijection with the bars of positive length of any
interval decomposition, each point being the pair of endpoints of its bar
(`TauCeti.IntervalDecomposition.exists_equiv_rankDiagram_pt`). A matching of the two diagrams of
cost less than `ε` therefore becomes a partial bijection of the bars, matched bars are
`ε`-interleaved, and every other bar, the bars of length zero included, is `ε`-interleaved with
zero; the coproducts are then `ε`-interleaved (`TauCeti.IsInterleaved.sigma_of_pequiv`).

The margin is needed: the interval module of `[0, 1]` is not `1/2`-interleaved with zero, although
the point `(0, 1)` of its diagram is at distance `1/2` from the diagonal; only the infimum over
`ε` gives `d_I ≤ d_B`.

## Main results

* `TauCeti.isInterleaved_intervalModule_of_edist_lt`: interval modules whose lower endpoints and
  whose upper endpoints are less than `ε` apart are `ε`-interleaved.
* `TauCeti.isInterleaved_intervalModule_of_edist_lt_of_isZero`: an interval module whose endpoints
  are less than `2ε` apart is `ε`-interleaved with a zero module.
* `TauCeti.IntervalDecomposition.exists_equiv_rankDiagram_pt`: for a `q`-tame module, the points of
  the diagram are the bars of positive length of an interval decomposition.
* `TauCeti.IntervalDecomposition.isInterleaved_of_cost_lt`: a matching of the diagrams of cost
  less than `ε` gives an `ε`-interleaving of two `q`-tame modules with interval decompositions.
* `TauCeti.IntervalDecomposition.interleavingDist_le_bottleneckDist`: **the interleaving distance
  of two `q`-tame modules with interval decompositions is at most the bottleneck distance of their
  diagrams.**
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped NNReal ENNReal

namespace TauCeti

section IntervalModule

variable {R : Type} [Ring R] {I J : Set ℝ} {hI : I.OrdConnected} {hJ : J.OrdConnected}
  {ε : ℝ≥0}

/-- If the lower endpoints of `I` and `J` are less than `ε` apart, every point of `I` lies less than
`ε` after a point of `J`. -/
private theorem exists_mem_lt_add_of_edist_lowerEnd_lt
    (h : edist (lowerEnd I) (lowerEnd J) < ε) {s : ℝ} (hs : s ∈ I) : ∃ t ∈ J, t < s + ε := by
  by_contra hn
  push Not at hn
  exact (EReal.lt_coe_add_of_edist_lt h (lowerEnd_le hs)).not_ge
    (le_lowerEnd_iff.2 fun t ht ↦ EReal.coe_le_coe_iff.2 (hn t ht))

/-- If the upper endpoints of `I` and `J` are less than `ε` apart, every point of `I` lies less than
`ε` beyond a point of `J`. -/
private theorem exists_mem_lt_add_of_edist_upperEnd_lt
    (h : edist (upperEnd I) (upperEnd J) < ε) {s : ℝ} (hs : s ∈ I) : ∃ t ∈ J, s < t + ε := by
  by_contra hn
  push Not at hn
  exact (EReal.coe_sub_lt_of_edist_lt h (le_upperEnd hs)).not_ge
    (upperEnd_le_iff.2 fun t ht ↦ EReal.coe_le_coe_iff.2 (by linarith [hn t ht]))

/-- **Interval modules with close endpoints are interleaved.** If the lower endpoints and the upper
endpoints of two order-connected sets are less than `ε` apart, in the extended distance of `EReal`,
their interval modules are `ε`-interleaved. Infinite endpoints must agree. -/
theorem isInterleaved_intervalModule_of_edist_lt (hl : edist (lowerEnd I) (lowerEnd J) < ε)
    (hu : edist (upperEnd I) (upperEnd J) < ε) :
    IsInterleaved (intervalModule R I hI) (intervalModule R J hJ) ε :=
  isInterleaved_intervalModule (fun _ ↦ exists_mem_lt_add_of_edist_lowerEnd_lt hl)
    (fun _ ↦ exists_mem_lt_add_of_edist_lowerEnd_lt (edist_comm (lowerEnd I) _ ▸ hl))
    (fun _ ↦ exists_mem_lt_add_of_edist_upperEnd_lt hu)
    (fun _ ↦ exists_mem_lt_add_of_edist_upperEnd_lt (edist_comm (upperEnd I) _ ▸ hu))

/-- **Short bars are interleaved with zero.** If the endpoints of an order-connected set are less
than `2ε` apart, its interval module is `ε`-interleaved with a zero module. -/
theorem isInterleaved_intervalModule_of_edist_lt_of_isZero {W : PersistenceModule R}
    (hW : IsZero W) (h : edist (lowerEnd I) (upperEnd I) < 2 * ε) :
    IsInterleaved (intervalModule R I hI) W ε := by
  rw [isInterleaved_iff_map_eq_zero_of_isZero hW]
  intro t
  by_cases ht : t ∈ I
  · refine intervalModule_map_of_notMem_right _ fun ht' ↦ ?_
    have hlt := EReal.lt_coe_add_of_edist_lt (ε := 2 * ε) (by exact_mod_cast h) (lowerEnd_le ht)
    have := EReal.coe_lt_coe_iff.1 ((le_upperEnd ht').trans_lt hlt)
    push_cast at this
    linarith
  · exact intervalModule_map_of_notMem_left _ ht

end IntervalModule

namespace IntervalDecomposition

variable {R : Type} [Ring R] [StrongRankCondition R] {V W : PersistenceModule R}

/-- For a `q`-tame module, finitely many intervals of a decomposition have given endpoints `p < q`:
they all contain two reals `r₁ < r₂` between `p` and `q`, and they are counted by the rank of
`V_{r₁} → V_{r₂}`. -/
private theorem finite_setOf_lowerEnd_eq_upperEnd_eq (hV : IsQTame V)
    (D : IntervalDecomposition R V) (x : OffDiag) :
    {j | lowerEnd (D.I j) = x.val.1 ∧ upperEnd (D.I j) = x.val.2}.Finite := by
  obtain ⟨r₁, hp, hr₁⟩ := EReal.lt_iff_exists_real_btwn.1 x.property
  obtain ⟨r₂, hr, hq⟩ := EReal.lt_iff_exists_real_btwn.1 hr₁
  have hr' := EReal.coe_lt_coe_iff.1 hr
  refine Set.Finite.subset (s := {j | r₁ ∈ D.I j ∧ r₂ ∈ D.I j}) ?_ fun j hj ↦ ?_
  · rw [← Set.encard_lt_top_iff, ← rankInv_eq_encard_of_decomposition D hr'.le]
    exact isQTame_iff.1 hV _ _ hr'
  · obtain ⟨hl, hu⟩ := hj
    exact ⟨mem_of_lowerEnd_lt_of_lt_upperEnd (D.ordConnected j) (hl ▸ hp) (hu ▸ hr₁),
      mem_of_lowerEnd_lt_of_lt_upperEnd (D.ordConnected j) (hl ▸ hp.trans hr) (hu ▸ hq)⟩

/-- **The points of the diagram are the bars.** For a `q`-tame module and any interval
decomposition of it, the points of the diagram counted with multiplicity are in bijection with the
intervals of positive length of the decomposition, each point being the pair of endpoints of its
interval. The remaining intervals are single points, which the diagram does not see. -/
theorem exists_equiv_rankDiagram_pt (hV : IsQTame V) (D : IntervalDecomposition R V) :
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
    have hS := finite_setOf_lowerEnd_eq_upperEnd_eq hV D x
    have hcard : S.encard = {y : (rankDiagram V).Pt | y.point = x}.encard := by
      rw [Diagram.encard_setOf_point_eq, rankDiagram_eq_encard_of_decomposition hV D]
    have hT : {y : (rankDiagram V).Pt | y.point = x}.Finite := by
      rw [← Set.encard_lt_top_iff, ← hcard, Set.encard_lt_top_iff]
      exact hS
    have := hS.to_subtype
    have := hT.to_subtype
    have hn : Nat.card S = Nat.card {y : (rankDiagram V).Pt | y.point = x} := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_def, Set.ncard_def, hcard]
    exact ⟨e.trans (Classical.choice (Finite.card_eq.1 hn))⟩
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun x ↦
    (hfiber x).some).trans (Equiv.sigmaFiberEquiv Diagram.Pt.point)), fun j ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact congrArg Subtype.val ((hfiber _).some _).property

omit [StrongRankCondition R] in
/-- Under the partial bijection of bars induced by a matching, an unmatched bar is shorter than
`2ε` when the matching costs less than `ε`. -/
private theorem edist_lt_of_trans_eq_none {D : IntervalDecomposition R V}
    {D' : IntervalDecomposition R W}
    {e : {j // lowerEnd (D.I j) < upperEnd (D.I j)} ≃ (rankDiagram V).Pt}
    (he : ∀ j, (e j).point.val = (lowerEnd (D.I j), upperEnd (D.I j)))
    {e' : {j // lowerEnd (D'.I j) < upperEnd (D'.I j)} ≃ (rankDiagram W).Pt}
    [DecidablePred fun j ↦ lowerEnd (D.I j) < upperEnd (D.I j)]
    [DecidablePred fun j ↦ lowerEnd (D'.I j) < upperEnd (D'.I j)]
    {M : Matching (rankDiagram V) (rankDiagram W)} {ε : ℝ≥0} (hM : M.cost < ε) {j : D.ι}
    (hj : e.toPEquivOfSubtype.trans (M.trans e'.toPEquivOfSubtype.symm) j = none) :
    edist (lowerEnd (D.I j)) (upperEnd (D.I j)) < 2 * ε := by
  by_cases hp : lowerEnd (D.I j) < upperEnd (D.I j)
  · have hx : e.toPEquivOfSubtype j = some (e ⟨j, hp⟩) := by simp [hp]
    rw [PEquiv.trans_apply_of_eq_some _ _ hx] at hj
    cases hy : M (e ⟨j, hp⟩) with
    | none =>
      have hd := (Matching.diagDist_le_cost_left hy).trans_lt hM
      rw [diagDist_def, he, ENNReal.div_lt_iff (by simp) (by simp), mul_comm] at hd
      exact hd
    | some y => simp [PEquiv.trans_apply_of_eq_some _ _ hy] at hj
  · rw [le_antisymm (lowerEnd_le_upperEnd (D.nonempty j)) (not_lt.1 hp), edist_self]
    exact ENNReal.mul_pos (by simp) (pos_of_gt hM).ne'

/-- **Matchings give interleavings.** Let `V` and `W` be `q`-tame modules with interval
decompositions. A matching of their diagrams of cost less than `ε` gives an `ε`-interleaving of `V`
and `W`: matched bars are interleaved with each other and all other bars with zero. -/
theorem isInterleaved_of_cost_lt (D : IntervalDecomposition R V) (D' : IntervalDecomposition R W)
    (hV : IsQTame V) (hW : IsQTame W) {M : Matching (rankDiagram V) (rankDiagram W)} {ε : ℝ≥0}
    (hM : M.cost < ε) : IsInterleaved V W ε := by
  classical
  obtain ⟨e, he⟩ := D.exists_equiv_rankDiagram_pt hV
  obtain ⟨e', he'⟩ := D'.exists_equiv_rankDiagram_pt hW
  -- the zero summand used for unmatched bars
  let Z : PersistenceModule R := intervalModule R ∅ Set.ordConnected_empty
  have hZ : IsZero Z := Functor.isZero _ fun t ↦
    have := subsingleton_intervalModule_obj (R := R) (hI := Set.ordConnected_empty)
      (Set.notMem_empty t)
    ModuleCat.isZero_of_subsingleton _
  refine (Iso.isInterleaved_congr D.iso.symm D'.iso.symm).1
    (IsInterleaved.sigma_of_pequiv hZ
      (e.toPEquivOfSubtype.trans (M.trans e'.toPEquivOfSubtype.symm)) (fun j k hjk ↦ ?_)
      (fun j hj ↦ isInterleaved_intervalModule_of_edist_lt_of_isZero hZ
        (edist_lt_of_trans_eq_none he hM hj))
      (fun k hk ↦ (isInterleaved_intervalModule_of_edist_lt_of_isZero hZ
        (edist_lt_of_trans_eq_none (e' := e) he' (M := M.symm) (by rwa [Matching.cost_symm])
          ?_)).symm))
  · -- matched bars have endpoints within the cost of the matching
    obtain ⟨x, hx, y, hy, hk⟩ := by simpa only [PEquiv.trans_eq_some] using hjk
    obtain ⟨hj, rfl⟩ := e.toPEquivOfSubtype_eq_some_iff.1 hx
    obtain rfl : (e'.symm y).val = k := by simpa using hk
    have hd := (Matching.pointDist_le_cost hy).trans_lt hM
    rw [pointDist_def, he, ← e'.apply_symm_apply y, he', max_lt_iff] at hd
    exact isInterleaved_intervalModule_of_edist_lt hd.1 hd.2
  · rwa [PEquiv.symm_trans_rev, PEquiv.symm_trans_rev, PEquiv.symm_symm, PEquiv.trans_assoc]
      at hk

/-- **The interleaving distance is at most the bottleneck distance** for `q`-tame modules with
interval decompositions (Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence
Modules*, Thm 5.11). -/
theorem interleavingDist_le_bottleneckDist (D : IntervalDecomposition R V)
    (D' : IntervalDecomposition R W) (hV : IsQTame V) (hW : IsQTame W) :
    interleavingDist V W ≤ bottleneckDist (rankDiagram V) (rankDiagram W) :=
  interleavingDist_le_iff.2 fun _ hε ↦
    let ⟨_, hM⟩ := bottleneckDist_lt_iff.1 hε
    D.isInterleaved_of_cost_lt D' hV hW hM

end IntervalDecomposition

end TauCeti
