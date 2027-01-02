/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Basic

import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Topological analytic sets and analytic sets for a paving

Mathlib's `MeasureTheory.AnalyticSet` is a topological notion: the empty set and the continuous
images of `ℕ → ℕ`. `TauCeti.IsPavingAnalytic p` is the notion of an analytic set for a paving `p`.
This file compares the two. In a Hausdorff space every analytic set is analytic for the paving of
closed sets, and every set which is analytic for a paving of analytic sets is analytic. Hence, in a
Hausdorff space which is analytic in itself, for instance a Polish space, a set is analytic if and
only if it is analytic for the paving of closed sets.

## Main statements

* `TauCeti.analyticSet_souslinOperation`: in a Hausdorff space, analytic sets are closed under the
  Souslin operation.
* `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`: in a Hausdorff space, an analytic set is
  analytic for the paving of closed sets.
* `TauCeti.IsPavingAnalytic.analyticSet`: in a Hausdorff space, a set which is analytic for a paving
  of analytic sets is analytic.
* `TauCeti.analyticSet_iff_isPavingAnalytic_isClosed`: in a Hausdorff space which is analytic in
  itself, a set is analytic if and only if it is analytic for the paving of closed sets.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 25.7, for the representation of analytic sets by the Souslin operation on
  closed sets.

## Provenance

The statements of `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`,
`TauCeti.IsPavingAnalytic.analyticSet` and `TauCeti.analyticSet_iff_isPavingAnalytic_isClosed` are
adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/AnalyticSetPolish.lean` by Rémy Degenne. The proofs here go through the
Souslin operation instead.
-/

public section

open MeasureTheory Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}

/-- In a Hausdorff space, an analytic set is analytic for the paving of closed sets. -/
theorem MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed (hs : AnalyticSet s) :
    TauCeti.IsPavingAnalytic {t | IsClosed t} s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact TauCeti.isPavingAnalytic_empty ⟨∅, isClosed_empty⟩
  obtain ⟨f, hf, rfl⟩ := hs.exists_nat_nat_continuous_range_eq hne
  -- the range of `f` is the result of the Souslin operation on the closures of the images of the
  -- word cylinders
  have h : range f = TauCeti.souslinOperation fun l ↦ closure (f '' PiNat.wordCylinder l) := by
    ext x
    rw [TauCeti.mem_souslinOperation_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, fun n ↦ subset_closure
        (mem_image_of_mem f (PiNat.mem_wordCylinder_ofFn_iff.mpr rfl))⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, by_contra fun hne ↦ ?_⟩
      obtain ⟨U, V, hU, hV, hxU, haV, hUV⟩ := t2_separation (Ne.symm hne)
      -- some cylinder around `a` is mapped into `V`
      obtain ⟨_, ⟨y, n, rfl⟩, hay, hyV⟩ := (PiNat.isTopologicalBasis_cylinders _).mem_nhds_iff.mp
        ((hV.preimage hf).mem_nhds haV)
      obtain ⟨_, hzU, z, hz, rfl⟩ := mem_closure_iff.mp (ha n) U hU hxU
      refine hUV.ne_of_mem hzU (hyV ?_) rfl
      rw [← PiNat.mem_cylinder_iff_eq.mp hay, PiNat.mem_cylinder_iff]
      exact fun i hi ↦ congrFun (PiNat.mem_wordCylinder_ofFn_iff.mp hz) ⟨i, hi.trans n.lt_succ_self⟩
  rw [h, TauCeti.isPavingAnalytic_iff_mem_souslinClosure ⟨∅, isClosed_empty⟩]
  exact TauCeti.souslinOperation_mem_souslinClosure fun _ _ ↦ mem_insert_of_mem _ isClosed_closure

namespace TauCeti

/-- In a Hausdorff space, the Souslin operation on a scheme of analytic sets gives an analytic
set. -/
theorem analyticSet_souslinOperation {f : List ℕ → Set X} (hf : ∀ l ≠ [], AnalyticSet (f l)) :
    AnalyticSet (souslinOperation f) := by
  rw [souslinOperation_eq_fst_image]
  refine (AnalyticSet.iInter fun n ↦ AnalyticSet.iUnion fun v ↦ ?_).image_fst
  exact (hf _ (by simp)).prod (PiNat.isClosed_wordCylinder _).analyticSet

/-- In a Hausdorff space, a set which is analytic for a paving of analytic sets is analytic. -/
theorem IsPavingAnalytic.analyticSet {p : Set (Set X)} (hs : IsPavingAnalytic p s)
    (hp : ∀ t ∈ p, AnalyticSet t) : AnalyticSet s := by
  obtain ⟨f, hf, rfl⟩ := mem_souslinClosure_iff.mp
    ((isPavingAnalytic_iff_mem_souslinClosure hs.paving_nonempty).mp hs)
  exact analyticSet_souslinOperation fun l _ ↦
    (hf l).elim (fun h ↦ h ▸ analyticSet_empty) (hp _)

/-- In a Hausdorff space which is analytic in itself, a set is analytic if and only if it is
analytic for the paving of closed sets. For a Polish space, the hypothesis is
`isClosed_univ.analyticSet`. -/
theorem analyticSet_iff_isPavingAnalytic_isClosed (hX : AnalyticSet (univ : Set X)) :
    AnalyticSet s ↔ IsPavingAnalytic {t | IsClosed t} s := by
  borelize X
  refine ⟨fun hs ↦ hs.isPavingAnalytic_isClosed, fun hs ↦ hs.analyticSet fun t ht ↦ ?_⟩
  simpa only [univ_inter] using hX.inter_measurableSet (IsClosed.measurableSet ht)

end TauCeti
