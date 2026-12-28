/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
public import TauCeti.AlgebraicTopology.Persistence.Interleaving
import TauCeti.AlgebraicTopology.Persistence.Decomposition
import TauCeti.AlgebraicTopology.Persistence.ImageModule
import TauCeti.Basic.PEquiv
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# The interleaving distance is at most the bottleneck distance

The isometry theorem of persistence (Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of
Persistence Modules*, Thm 5.14; Oudot, *Persistence Theory*, Thm 3.1) identifies the interleaving
distance of two `q`-tame persistence modules over a field with the bottleneck distance of their
diagrams. This file proves the inequality `d_I ≤ d_B`: first for `q`-tame modules that have
interval decompositions (Chazal–de Silva–Glisse–Oudot, Thm 5.11), over any coefficient ring with
the strong rank condition (`[StrongRankCondition R]`), as the results on decompositions in
`TauCeti.AlgebraicTopology.Persistence.Diagram` assume; then for all `q`-tame modules over a field
(Chazal–de Silva–Glisse–Oudot, Thm 5.14, the inequality `d_I ≤ d_B`).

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

A `q`-tame module over a field need not decompose. For every `δ > 0` it is `δ`-interleaved with
its image module `t ↦ Im(V_{t-δ} → V_t)`, which is pointwise finite-dimensional, hence decomposes
by Crawley-Boevey's theorem, and whose diagram is within `δ` of that of `V` in bottleneck distance
(`TauCeti.AlgebraicTopology.Persistence.ImageModule`). The triangle inequalities for both distances
then give `d_I ≤ d_B + 4δ`, and `δ` is arbitrary.

## Main results

* `TauCeti.isInterleaved_intervalModule_of_edist_lt`: interval modules whose lower endpoints and
  whose upper endpoints are less than `ε` apart are `ε`-interleaved.
* `TauCeti.isInterleaved_intervalModule_of_edist_lt_of_isZero`: an interval module whose endpoints
  are less than `2ε` apart is `ε`-interleaved with a zero module.
* `TauCeti.IntervalDecomposition.isInterleaved_of_cost_lt`: over a ring with the strong rank
  condition, a matching of the diagrams of cost less than `ε` gives an `ε`-interleaving of two
  `q`-tame modules with interval decompositions.
* `TauCeti.IntervalDecomposition.interleavingDist_le_bottleneckDist`: **over a ring with the
  strong rank condition, the interleaving distance of two `q`-tame modules with interval
  decompositions is at most the bottleneck distance of their diagrams.**
* `TauCeti.IsQTame.interleavingDist_le_bottleneckDist`: **over a field, the interleaving distance
  of two `q`-tame modules is at most the bottleneck distance of their diagrams.**
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped NNReal ENNReal

namespace TauCeti

section IntervalModule

variable {R : Type} [Ring R] {I J : Set ℝ} {hI : I.OrdConnected} {hJ : J.OrdConnected}
  {ε : ℝ≥0}

/-- If the lower endpoints of `I` and `J` are less than `ε` apart, every `s ∈ I` has some `t ∈ J`
with `t < s + ε`. -/
private theorem exists_mem_lt_add_of_edist_lowerEnd_lt
    (h : edist (lowerEnd I) (lowerEnd J) < ε) {s : ℝ} (hs : s ∈ I) : ∃ t ∈ J, t < s + ε := by
  by_contra hn
  push Not at hn
  exact (EReal.lt_coe_add_of_edist_lt h (lowerEnd_le hs)).not_ge
    (le_lowerEnd_iff.2 fun t ht ↦ EReal.coe_le_coe_iff.2 (hn t ht))

/-- If the upper endpoints of `I` and `J` are less than `ε` apart, every `s ∈ I` has some `t ∈ J`
with `s < t + ε`. -/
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
  isInterleaved_intervalModule
    (fun _ hs ↦ (exists_mem_lt_add_of_edist_lowerEnd_lt hl hs).imp fun _ h ↦ ⟨h.1, h.2.le⟩)
    (fun _ hs ↦ (exists_mem_lt_add_of_edist_lowerEnd_lt (edist_comm (lowerEnd I) _ ▸ hl) hs).imp
      fun _ h ↦ ⟨h.1, h.2.le⟩)
    (fun _ hs ↦ (exists_mem_lt_add_of_edist_upperEnd_lt hu hs).imp fun _ h ↦ ⟨h.1, h.2.le⟩)
    (fun _ hs ↦ (exists_mem_lt_add_of_edist_upperEnd_lt (edist_comm (upperEnd I) _ ▸ hu) hs).imp
      fun _ h ↦ ⟨h.1, h.2.le⟩)

/-- **Short bars are interleaved with zero.** If the endpoints of an order-connected set are less
than `2ε` apart, its interval module is `ε`-interleaved with a zero module. -/
theorem isInterleaved_intervalModule_of_edist_lt_of_isZero {W : PersistenceModule R}
    (h : edist (lowerEnd I) (upperEnd I) < 2 * ε) (hW : IsZero W) :
    IsInterleaved (intervalModule R I hI) W ε := by
  refine isInterleaved_intervalModule_of_forall_add_notMem_of_isZero (fun t ht ht' ↦ ?_) hW
  have hlt := EReal.lt_coe_add_of_edist_lt (ε := 2 * ε) (by exact_mod_cast h) (lowerEnd_le ht)
  have := EReal.coe_lt_coe_iff.1 ((le_upperEnd ht').trans_lt hlt)
  push_cast at this
  linarith

end IntervalModule

namespace IntervalDecomposition

variable {R : Type} [Ring R] [StrongRankCondition R] {V W : PersistenceModule R}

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
  · rw [le_antisymm (D.nonempty j).lowerEnd_le_upperEnd (not_lt.1 hp), edist_self]
    exact ENNReal.mul_pos (by simp) (pos_of_gt hM).ne'

/-- **Matchings give interleavings.** Let `V` and `W` be `q`-tame modules with interval
decompositions, over a ring with the strong rank condition. A matching of their diagrams of cost
less than `ε` gives an `ε`-interleaving of `V` and `W`. -/
theorem isInterleaved_of_cost_lt (D : IntervalDecomposition R V) (D' : IntervalDecomposition R W)
    (hV : IsQTame V) (hW : IsQTame W) {M : Matching (rankDiagram V) (rankDiagram W)} {ε : ℝ≥0}
    (hM : M.cost < ε) : IsInterleaved V W ε := by
  classical
  obtain ⟨e, he⟩ := D.exists_equiv_rankDiagram_pt hV
  obtain ⟨e', he'⟩ := D'.exists_equiv_rankDiagram_pt hW
  -- the zero summand used for unmatched bars
  have hZ := isZero_zero (PersistenceModule R)
  refine (Iso.isInterleaved_congr D.iso.symm D'.iso.symm).1
    (IsInterleaved.sigma_of_pequiv hZ
      (e.toPEquivOfSubtype.trans (M.trans e'.toPEquivOfSubtype.symm)) (fun j k hjk ↦ ?_)
      (fun j hj ↦ isInterleaved_intervalModule_of_edist_lt_of_isZero
        (edist_lt_of_trans_eq_none he hM hj) hZ)
      (fun k hk ↦ (isInterleaved_intervalModule_of_edist_lt_of_isZero
        (edist_lt_of_trans_eq_none (e' := e) he' (M := M.symm) (by rwa [Matching.cost_symm])
          ?_) hZ).symm))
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
interval decompositions over a ring with the strong rank condition (Chazal–de Silva–Glisse–Oudot,
*The Structure and Stability of Persistence Modules*, Thm 5.11, over a field). -/
theorem interleavingDist_le_bottleneckDist (D : IntervalDecomposition R V)
    (D' : IntervalDecomposition R W) (hV : IsQTame V) (hW : IsQTame W) :
    interleavingDist V W ≤ bottleneckDist (rankDiagram V) (rankDiagram W) :=
  interleavingDist_le_iff.2 fun _ hε ↦
    let ⟨_, hM⟩ := bottleneckDist_lt_iff.1 hε
    D.isInterleaved_of_cost_lt D' hV hW hM

end IntervalDecomposition

/-- **The interleaving distance is at most the bottleneck distance** for `q`-tame modules over a
field (Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*,
Thm 5.14, the inequality `d_I ≤ d_B`). -/
theorem IsQTame.interleavingDist_le_bottleneckDist {K : Type} [Field K] {V W : PersistenceModule K}
    (hV : IsQTame V) (hW : IsQTame W) :
    interleavingDist V W ≤ bottleneckDist (rankDiagram V) (rankDiagram W) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- approximate both modules by their image modules at the scale `δ = ε / 4`, which decompose
  set δ : ℝ≥0 := ε / 4
  have hδ : 0 < δ := by positivity
  have hε : ((ε : ℝ≥0) : ℝ≥0∞) = δ + δ + δ + δ := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
    congr 1
    simp only [δ]
    ring
  have hV' := hV.isPFD_imageModule hδ
  have hW' := hW.isPFD_imageModule hδ
  obtain ⟨D⟩ := exists_intervalDecomposition_of_isPFD _ hV'
  obtain ⟨D'⟩ := exists_intervalDecomposition_of_isPFD _ hW'
  have hB : bottleneckDist (rankDiagram (imageModule V δ)) (rankDiagram (imageModule W δ)) ≤
      δ + bottleneckDist (rankDiagram V) (rankDiagram W) + δ :=
    calc _ ≤ bottleneckDist (rankDiagram (imageModule V δ)) (rankDiagram V) +
          bottleneckDist (rankDiagram V) (rankDiagram (imageModule W δ)) :=
          bottleneckDist_triangle _ _ _
      _ ≤ δ + (bottleneckDist (rankDiagram V) (rankDiagram W) +
          bottleneckDist (rankDiagram W) (rankDiagram (imageModule W δ))) := by
          gcongr
          · rw [bottleneckDist_comm]
            exact bottleneckDist_rankDiagram_imageModule_le hV δ
          · exact bottleneckDist_triangle _ _ _
      _ ≤ δ + bottleneckDist (rankDiagram V) (rankDiagram W) + δ := by
          rw [← add_assoc]
          gcongr
          exact bottleneckDist_rankDiagram_imageModule_le hW δ
  calc interleavingDist V W
      ≤ interleavingDist V (imageModule V δ) +
          (interleavingDist (imageModule V δ) (imageModule W δ) +
            interleavingDist (imageModule W δ) W) :=
        (interleavingDist_triangle _ _ _).trans
          (add_le_add le_rfl (interleavingDist_triangle _ _ _))
    _ ≤ δ + ((δ + bottleneckDist (rankDiagram V) (rankDiagram W) + δ) + δ) := by
        gcongr
        · rw [interleavingDist_comm]
          exact interleavingDist_imageModule_le V δ
        · exact (D.interleavingDist_le_bottleneckDist D' hV'.isQTame hW'.isQTame).trans hB
        · exact interleavingDist_imageModule_le W δ
    _ = bottleneckDist (rankDiagram V) (rankDiagram W) + ε := by
        rw [hε]
        ring

end TauCeti
