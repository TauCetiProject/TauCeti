/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.Basic

import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RankLeOne
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The closure of a point of rank at most one is cut out by rational subsets

Let `A` be a Tate ring and `x` a point of `Spa(A, A⁺)` of rank at most one, that is, a maximal
point. The closure of `x` is the intersection of the members of the rational family that contain
it, and also the intersection of their closures. Hence these members form a base of the open
neighbourhoods of the closure of `x`: every open subset that contains the closure of `x` contains
the closure of such a member.

## Main results

* `TauCeti.ValuationSpectrum.biInter_closure_spaRationalFamily_eq_closure_singleton`: the closure
  of `x` is the intersection of the closures of the rational subsets that contain it.
* `TauCeti.ValuationSpectrum.sInter_spaRationalFamily_eq_closure_singleton`: the closure of `x` is
  the intersection of the rational subsets that contain it.
* `ValuativeRel.IsRankLeOne.exists_mem_spaRationalFamily_closure_subset`:
  for any open `U` containing `closure {x}`, there is a rational neighbourhood `N` of
  `closure {x}` with `closure N ⊆ U`.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, Lemma 1.5.10.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A]

variable [TopologicalSpace A] [IsTopologicalRing A] [Huber.IsTateRing A] {Aplus : Subring A}

/-- Over a Tate ring a strict inequality at a point of `Spa(A, A⁺)` holds at each of its
specializations, since these have the same support. -/
private theorem valuation_lt_of_specializes_of_isTateRing {a b : A} {x y : spa Aplus} (h : x ⤳ y)
    (hab : x.val.valuation a < x.val.valuation b) : y.val.valuation a < y.val.valuation b :=
  have h' := (subtype_specializes_iff _ _).mp h
  valuation_lt_of_specializes_of_supp_eq h'
    (IsContinuous.supp_eq_of_specializes ((mem_spa_iff Aplus x.val).mp x.property).1
      (isAnalyticPoint_of_isTateRing y.val) h') hab

/-- **Separating a point from the closure of a maximal point.** Let `x` be a point of
`Spa(A, A⁺)` of rank at most one over a Tate ring `A`, and `y` a point outside the closure of `x`.
Then some rational subset contains the closure of `x`, and `y` is not in its closure. -/
theorem exists_mem_spaRationalFamily_notMem_closure {x y : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) (hy : ¬ x ⤳ y) :
    ∃ N ∈ spaRationalFamily Aplus, closure {x} ⊆ N ∧ y ∉ closure N := by
  classical
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := A)
  have hπv (v : spa Aplus) : v.val.valuation π ≠ 0 ∧ v.val.valuation π < 1 :=
    ⟨(hπ.isUnit.map v.val.valuation).ne_zero,
      ((isContinuous_def v.val).mp ((mem_spa_iff Aplus v.val).mp v.property).1)
        |>.lt_one_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent⟩
  obtain ⟨z, hzy, -, hz⟩ := exists_specializes_isRankLeOne y
  have hxz : x.val ≠ z.val := fun h ↦ hy (Subtype.ext h ▸ hzy)
  obtain ⟨P, Q, hPQ, hQP⟩ := exists_lt_and_lt_of_ne hxz hx hz (hπv x).1 (hπv x).2
    (hπv z).1 (hπv z).2
  obtain ⟨k, hk⟩ := ((mem_spa_iff Aplus x.val).mp x.property).1
    |>.exists_pow_vlt_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent (f := Q)
      (by rw [mem_supp_iff_valuation_eq_zero]; exact (zero_le.trans_lt hPQ).ne')
  refine ⟨Subtype.val ⁻¹' rationalSubset Aplus {P, π ^ k} Q,
    val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem Aplus (u := π ^ k) (by simp)
      (hπ.isUnit.pow k), fun w hw ↦ ?_, fun hcl ↦ ?_⟩
  · have hxw : x ⤳ w := specializes_iff_mem_closure.mpr hw
    have hP := valuation_lt_of_specializes_of_isTateRing hxw hPQ
    have hk' := valuation_lt_of_specializes_of_isTateRing hxw ((valuation_lt_iff _ _ _).mpr hk)
    refine (mem_rationalSubset_iff _ _ _ _).mpr ⟨w.property, fun t ht ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← valuation_le_iff]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hP.le
      · exact Finset.mem_singleton.mp ht ▸ hk'.le
    · rw [← valuation_le_iff, map_zero] at h0
      exact (zero_le.trans_lt hP).not_ge h0
  · have hyQ := valuation_lt_of_specializes_of_isTateRing hzy hQP
    obtain ⟨w, hwW, hwN⟩ := mem_closure_iff.mp hcl _
      ((isOpen_basicOpen Q (π * P)).preimage continuous_subtypeVal)
      ((mem_basicOpen_iff_valuation _ _ _).mpr ⟨hyQ.le, (zero_le.trans_lt hyQ).ne'⟩)
    have hW := (mem_basicOpen_iff_valuation _ _ _).mp hwW
    have hN := (mem_rationalSubset_iff _ _ _ _).mp hwN
    have hPQw := (valuation_le_iff _ _ _).mpr (hN.2.1 P (Finset.mem_insert_self _ _))
    have h := hPQw.trans hW.1
    have h0 := hW.2
    rw [map_mul] at h h0
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (right_ne_zero_of_mul h0))
      (hπv w).2).not_ge h

/-- **Huber, Lemma 1.5.10.** Over a Tate ring, the closure of a point `x` of rank at most one is
the intersection of the closures of the rational subsets that contain it. -/
theorem biInter_closure_spaRationalFamily_eq_closure_singleton {x : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) :
    ⋂ N ∈ {N ∈ spaRationalFamily Aplus | closure {x} ⊆ N}, closure N = closure {x} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.subset_iInter₂ fun N hN ↦ hN.2.trans subset_closure)
  by_contra hyx
  obtain ⟨N, hN, hsub, hyN⟩ := exists_mem_spaRationalFamily_notMem_closure hx
    fun h ↦ hyx (specializes_iff_mem_closure.mp h)
  exact hyN (Set.mem_iInter₂.mp hy N ⟨hN, hsub⟩)

/-- **Huber, Lemma 1.5.10.** Over a Tate ring, the closure of a point `x` of rank at most one is
the intersection of the rational subsets that contain it. -/
theorem sInter_spaRationalFamily_eq_closure_singleton {x : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) :
    ⋂₀ {N ∈ spaRationalFamily Aplus | closure {x} ⊆ N} = closure {x} := by
  refine Set.Subset.antisymm ?_ (Set.subset_sInter fun N hN ↦ hN.2)
  rw [Set.sInter_eq_biInter]
  exact (Set.iInter₂_mono fun _ _ ↦ subset_closure).trans
    (biInter_closure_spaRationalFamily_eq_closure_singleton hx).subset

/-- For a point `x` of rank at most one and an open `U` containing `closure {x}`, there is
a rational neighbourhood `N` of `closure {x}` with `closure N ⊆ U`. -/
theorem _root_.ValuativeRel.IsRankLeOne.exists_mem_spaRationalFamily_closure_subset {x : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) {U : Set (spa Aplus)}
    (hU : IsOpen U) (hxU : closure {x} ⊆ U) :
    ∃ N ∈ spaRationalFamily Aplus, closure {x} ⊆ N ∧ closure N ⊆ U := by
  -- A finite subcover of the complement gives rational neighbourhoods whose intersection
  -- has the required closure.
  have key (y : (Uᶜ : Set (spa Aplus))) :
      ∃ N ∈ spaRationalFamily Aplus, closure {x} ⊆ N ∧ (y : spa Aplus) ∉ closure N :=
    exists_mem_spaRationalFamily_notMem_closure hx
      fun h ↦ y.property (hxU (specializes_iff_mem_closure.mp h))
  choose N hN hsub hyN using key
  obtain ⟨t, ht⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover (fun y ↦ (closure (N y))ᶜ)
    (fun _ ↦ isClosed_closure.isOpen_compl)
    fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyN ⟨y, hy⟩⟩
  refine ⟨⋂ y ∈ t, N y, biInter_mem_spaRationalFamily t fun y _ ↦ hN y,
    Set.subset_iInter₂ fun y _ ↦ hsub y, fun w hw ↦ by_contra fun hwU ↦ ?_⟩
  obtain ⟨y, hyt, hwy⟩ := Set.mem_iUnion₂.mp (ht hwU)
  exact hwy (closure_mono (Set.iInter₂_subset y hyt) hw)

/-- Over a Tate ring, every open subset that contains the closure of a point `x` of rank at most
one contains a rational subset that contains the closure of `x`. -/
theorem exists_mem_spaRationalFamily_subset_of_closure_singleton_subset {x : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) {U : Set (spa Aplus)}
    (hU : IsOpen U) (hxU : closure {x} ⊆ U) :
    ∃ N ∈ spaRationalFamily Aplus, closure {x} ⊆ N ∧ N ⊆ U := by
  obtain ⟨N, hN, hxN, hNU⟩ := hx.exists_mem_spaRationalFamily_closure_subset hU hxU
  exact ⟨N, hN, hxN, subset_closure.trans hNU⟩

end TauCeti.ValuationSpectrum
