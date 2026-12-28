/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalPointClosure

/-!
# The fibres of the maximal Hausdorff quotient of an adic spectrum

Over a Tate ring every point of `Spa(A, A⁺)` has a unique generization of rank at most one
(`existsUnique_specializes_isRankLeOne`). The quotient that identifies points with the same
generization has the quotient topology. A rational neighbourhood of the closure of a maximal
point can be chosen with closure inside any prescribed open neighbourhood. This makes the
quotient map closed and the quotient Hausdorff. Thus the fibres of Mathlib's `T2Quotient.mk`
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
  choose m hm hu using fun v : spa Aplus ↦ existsUnique_specializes_isRankLeOne v
    (isAnalyticPoint_of_isTateRing v.val)
  let s := Setoid.ker m
  let q : spa Aplus → Quotient s := Quotient.mk'
  have heq (a b : spa Aplus) : q a = q b ↔ m a = m b :=
    Quotient.eq'.trans Setoid.ker_def
  have hfibre (a b : spa Aplus) : q b = q a ↔ m a ⤳ b := by
    refine ⟨fun e ↦ ((heq b a).mp e) ▸ (hm b).1, fun e ↦ ?_⟩
    exact (heq b a).mpr (hu b (m a) ⟨e, (hm a).2⟩).symm
  have hk {U : Set (spa Aplus)} (hU : IsOpen U) : IsOpen (Set.kernImage q U) := by
    apply isOpen_coinduced.mpr
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    obtain ⟨N, hN, han, hnU⟩ := (hm a).2.exists_mem_spaRationalFamily_closure_subset hU
      fun b hb ↦ ha (Set.mem_singleton_iff.mpr ((hfibre a b).mpr
        (specializes_iff_mem_closure.mpr hb)))
    have ho := (isTopologicalBasis_spaRationalFamily Aplus).isOpen hN
    refine ⟨N, fun b hb c hc ↦ hnU ?_, ho, han (specializes_iff_mem_closure.mp (hm a).1)⟩
    exact closure_mono (Set.singleton_subset_iff.mpr ((hm b).1.mem_open ho hb))
      (specializes_iff_mem_closure.mp ((hfibre b c).mp (Set.mem_singleton_iff.mp hc)))
  have ht : T2Space (Quotient s) := by
    refine ⟨fun u v huv ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective v
    have hn : ¬ m a ⤳ m b := fun e ↦ huv ((heq a b).mpr
      (eq_of_specializes_of_isRankLeOne_of_isAnalyticPoint e
        (isAnalyticPoint_of_isTateRing _) (hm b).2))
    obtain ⟨N, hN, han, hbn⟩ := exists_mem_spaRationalFamily_notMem_closure (hm a).2 hn
    have ho := (isTopologicalBasis_spaRationalFamily Aplus).isOpen hN
    obtain ⟨M, hM, ham, hmN⟩ := (hm a).2.exists_mem_spaRationalFamily_closure_subset ho han
    refine ⟨Set.kernImage q M, Set.kernImage q (closure M)ᶜ,
      hk ((isTopologicalBasis_spaRationalFamily Aplus).isOpen hM),
      hk isClosed_closure.isOpen_compl, fun c hc ↦ ham (specializes_iff_mem_closure.mp
        ((hfibre a c).mp (Set.mem_singleton_iff.mp hc))), fun c hc hcl ↦ hbn ?_, ?_⟩
    · exact subset_closure (((hfibre b c).mp (Set.mem_singleton_iff.mp hc)).mem_open ho
        (hmN hcl))
    · rw [Set.disjoint_left]
      intro w hw hw'
      obtain ⟨c, rfl⟩ := Quotient.mk_surjective w
      exact hw' (Set.mem_singleton _) (subset_closure (hw (Set.mem_singleton _)))
  exact ⟨m x, (hm x).1, (hfibre x y).mp (Quotient.eq'.mpr (T2Quotient.mk_eq.mp h s ht)).symm,
    (hm x).2⟩

end TauCeti.ValuationSpectrum
