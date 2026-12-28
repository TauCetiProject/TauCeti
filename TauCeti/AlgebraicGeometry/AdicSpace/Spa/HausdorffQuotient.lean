/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalPointClosure
import TauCeti.Topology.Separation.Quotient

/-!
# The fibres of the maximal Hausdorff quotient of an adic spectrum

Over a Tate ring every point of `Spa(A, A⁺)` has a unique generization of rank at most one
(`existsUnique_specializes_isRankLeOne`). The quotient that identifies points with the same
generization has the quotient topology. A rational neighbourhood of the closure of a maximal
point can be chosen with closure inside any prescribed open neighbourhood. This makes the
equivalence relation closed and the quotient Hausdorff. Thus the fibres of Mathlib's `T2Quotient.mk`
are precisely the closures of the maximal points (`t2Quotient_mk_eq_iff`).

## References

* P. Scholze, *Étale cohomology of diamonds*, §13, Proposition 13.9.
* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Lemma 1.5.10.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Huber.IsTateRing A] {Aplus : Subring A}

/-- Two points of the adic spectrum of a Tate ring have the same image in the maximal
Hausdorff quotient exactly when they specialize from a common point of rank at most one. -/
theorem t2Quotient_mk_eq_iff {x y : spa Aplus} :
    T2Quotient.mk x = T2Quotient.mk y ↔
      ∃ z : spa Aplus, z ⤳ x ∧ z ⤳ y ∧ @ValuativeRel.IsRankLeOne A _ z.val.toValuativeRel := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hx, hy, _⟩ ↦
    (hx.map (T2Quotient.continuous_mk _)).eq.symm.trans (hy.map (T2Quotient.continuous_mk _)).eq⟩
  choose m hm using fun v : spa Aplus ↦
    (existsUnique_specializes_isRankLeOne v (isAnalyticPoint_of_isTateRing v.val)).exists
  let s := Setoid.ker m
  have hclosed : IsClosed {p : spa Aplus × spa Aplus | s p.1 p.2} := by
    simp only [s, Setoid.ker_def]
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro ⟨a, b⟩ hab
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hab
    have hn : ¬ m a ⤳ m b := fun e ↦ hab
      (eq_of_specializes_of_isRankLeOne_of_isAnalyticPoint e
        (isAnalyticPoint_of_isTateRing _) (hm b).2)
    obtain ⟨N, hN, han, hbn⟩ := exists_mem_spaRationalFamily_notMem_closure (hm a).2 hn
    have ho := (isTopologicalBasis_spaRationalFamily Aplus).isOpen hN
    obtain ⟨M, hM, ham, hmN⟩ := exists_mem_spaRationalFamily_closure_subset (hm a).2 ho han
    have hopen := (isTopologicalBasis_spaRationalFamily Aplus).isOpen hM
    refine ⟨M ×ˢ (closure M)ᶜ, ?_, hopen.prod isClosed_closure.isOpen_compl,
      ham (specializes_iff_mem_closure.mp (hm a).1), fun hb ↦ hbn ?_⟩
    · rintro ⟨c, d⟩ ⟨hc, hd⟩ he
      rw [Set.mem_ofPred_eq] at he
      have hmd : m d ∈ M := he ▸ (hm c).1.mem_open hopen hc
      exact hd (closure_mono (Set.singleton_subset_iff.mpr hmd)
        (specializes_iff_mem_closure.mp (hm d).1))
    · exact subset_closure ((hm b).1.mem_open ho (hmN hb))
  have ht : T2Space (Quotient s) := Setoid.t2Space_quotient_of_isClosed s hclosed
  have he : m x = m y := Setoid.ker_def.mp (T2Quotient.mk_eq.mp h s ht)
  exact ⟨m x, (hm x).1, he.symm ▸ (hm y).1, (hm x).2⟩

end TauCeti.ValuationSpectrum
