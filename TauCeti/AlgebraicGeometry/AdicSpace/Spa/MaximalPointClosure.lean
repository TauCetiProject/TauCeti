/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.Basic

import Mathlib.GroupTheory.ArchimedeanDensely
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The closure of a point of rank at most one is cut out by rational subsets

Let `A` be a Tate ring and `x` a point of `Spa(A, A⁺)` of rank at most one, that is, a maximal
point. The closure of `x` is the intersection of the members of the rational family that contain
it, and also the intersection of their closures. Hence these members form a base of the open
neighbourhoods of the closure of `x`: every open subset that contains the closure of `x` contains
such a member.

## Main results

* `TauCeti.ValuationSpectrum.biInter_closure_spaRationalFamily_eq_closure_singleton`: the closure
  of `x` is the intersection of the closures of the rational subsets that contain it.
* `TauCeti.ValuationSpectrum.sInter_spaRationalFamily_eq_closure_singleton`: the closure of `x` is
  the intersection of the rational subsets that contain it.
* `TauCeti.ValuationSpectrum.exists_mem_spaRationalFamily_subset_of_closure_singleton_subset`:
  every open subset that contains the closure of `x` contains a rational subset that contains it.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, Lemma 1.5.10.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- If `y(g) < y(f)` with `y` of rank at most one, `x(f) ≤ x(g) ≠ 0`, `x(π) < 1` and
`y(π) ≠ 0`, then some `P` and `Q` satisfy `x(P) < x(Q)` and `y(Q) < y(π P)`. -/
private theorem exists_lt_and_lt_of_le_of_ne_zero {π f g : A} {x y : Spv A}
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel) (hxπ : x.valuation π < 1)
    (hyπ : y.valuation π ≠ 0) (hfg : x.valuation f ≤ x.valuation g) (hg : x.valuation g ≠ 0)
    (hgf : y.valuation g < y.valuation f) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  let := y.toValuativeRel
  have hf : y.valuation f ≠ 0 := (zero_le.trans_lt hgf).ne'
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ((div_lt_one₀ (pos_iff_ne_zero.mpr hf)).mpr hgf)
    (Units.mk0 _ (pow_ne_zero 2 hyπ))
  rw [Units.val_mk0, div_pow, div_lt_iff₀ (pow_pos (pos_iff_ne_zero.mpr hf) n)] at hn
  refine ⟨π * f ^ n, g ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow]
    calc x.valuation π * x.valuation f ^ n
        ≤ x.valuation π * x.valuation g ^ n := mul_le_mul_right (pow_le_pow_left₀ zero_le hfg n) _
      _ < 1 * x.valuation g ^ n :=
        mul_lt_mul_of_pos_right hxπ (pos_iff_ne_zero.mpr (pow_ne_zero n hg))
      _ = x.valuation g ^ n := one_mul _
  · simpa only [← mul_assoc, ← pow_two, map_mul, map_pow] using hn

/-- The same conclusion when `x(g)` may vanish: a power of `π` then takes the place of `g`. -/
private theorem exists_lt_and_lt_of_le_of_lt {π f g : A} {x y : Spv A}
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel) (hxπ₀ : x.valuation π ≠ 0)
    (hxπ : x.valuation π < 1) (hyπ₀ : y.valuation π ≠ 0) (hyπ : y.valuation π < 1)
    (hfg : x.valuation f ≤ x.valuation g) (hgf : y.valuation g < y.valuation f) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  rcases eq_or_ne (x.valuation g) 0 with hg | hg
  · let := y.toValuativeRel
    have hf : y.valuation f ≠ 0 := (zero_le.trans_lt hgf).ne'
    obtain ⟨k, hk⟩ := exists_pow_lt₀ hyπ (Units.mk0 _ hf)
    rw [Units.val_mk0] at hk
    refine exists_lt_and_lt_of_le_of_ne_zero (g := π ^ (k + 1)) hy hxπ hyπ₀
      (hfg.trans (hg ▸ zero_le)) (by rw [map_pow]; exact pow_ne_zero _ hxπ₀) ?_
    rw [map_pow, pow_succ]
    exact (mul_le_of_le_one_right' hyπ.le).trans_lt hk
  · exact exists_lt_and_lt_of_le_of_ne_zero hy hxπ hyπ₀ hfg hg hgf

/-- Two distinct points of rank at most one with `0 < v(π) < 1` are distinguished by two strict
inequalities `x(P) < x(Q)` and `y(Q) < y(π P)`. -/
private theorem exists_lt_and_lt_of_ne {π : A} {x y : Spv A} (hxy : x ≠ y)
    (hx : @ValuativeRel.IsRankLeOne A _ x.toValuativeRel)
    (hy : @ValuativeRel.IsRankLeOne A _ y.toValuativeRel)
    (hxπ₀ : x.valuation π ≠ 0) (hxπ : x.valuation π < 1)
    (hyπ₀ : y.valuation π ≠ 0) (hyπ : y.valuation π < 1) :
    ∃ P Q : A, x.valuation P < x.valuation Q ∧ y.valuation Q < y.valuation (π * P) := by
  obtain ⟨f, g, hfg⟩ :
      ∃ f g : A, ¬ (x.valuation f ≤ x.valuation g ↔ y.valuation f ≤ y.valuation g) := by
    by_contra! h
    exact hxy (ext' fun f g ↦ by simpa only [valuation_le_iff] using h f g)
  by_cases hxfg : x.valuation f ≤ x.valuation g
  · exact exists_lt_and_lt_of_le_of_lt hy hxπ₀ hxπ hyπ₀ hyπ hxfg
      (not_le.mp fun h ↦ hfg (iff_of_true hxfg h))
  · obtain ⟨P, Q, hy', hx'⟩ := exists_lt_and_lt_of_le_of_lt hx hyπ₀ hyπ hxπ₀ hxπ
      (of_not_not fun h ↦ hfg (iff_of_false hxfg h)) (not_le.mp hxfg)
    refine ⟨Q, π * P, hx', ?_⟩
    rw [map_mul, map_mul _ π Q]
    exact mul_lt_mul_of_pos_left hy' (pos_iff_ne_zero.mpr hyπ₀)

variable [TopologicalSpace A] [IsTopologicalRing A] [Huber.IsTateRing A] {Aplus : Subring A}

/-- Over a Tate ring a strict inequality `x(a) < x(b)` specializes to `y(a) ≤ y(b) ≠ 0`. -/
private theorem mem_basicOpen_of_specializes_of_lt {a b : A} {x y : spa Aplus} (h : x ⤳ y)
    (hab : x.val.valuation a < x.val.valuation b) : y.val ∈ basicOpen a b := by
  have hsupp : x.val.supp = y.val.supp :=
    IsContinuous.supp_eq_of_specializes ((mem_spa_iff Aplus x.val).mp x.property).1
      (isAnalyticPoint_of_isTateRing y.val) ((subtype_specializes_iff _ _).mp h)
  have hb : y.val.valuation b ≠ 0 := by
    intro hb
    rw [← y.val.valuation.mem_supp_iff, ← y.val.supp_eq_valuation_supp, ← hsupp,
      x.val.supp_eq_valuation_supp, x.val.valuation.mem_supp_iff] at hb
    exact not_lt_zero (hb ▸ hab)
  rw [mem_basicOpen_iff_valuation]
  refine ⟨le_of_not_gt fun hlt ↦ ?_, hb⟩
  have hmem : y.val ∈ basicOpen b a :=
    (mem_basicOpen_iff_valuation _ _ _).mpr ⟨hlt.le, (zero_le.trans_lt hlt).ne'⟩
  have hx : x.val ∈ basicOpen b a :=
    h.mem_open ((isOpen_basicOpen b a).preimage continuous_subtypeVal) hmem
  exact hab.not_ge ((mem_basicOpen_iff_valuation _ _ _).mp hx).1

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
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x.val.valuation π ^ k < x.val.valuation Q := by
    let := x.val.toValuativeRel
    obtain ⟨k, hk⟩ := exists_pow_lt₀ (hπv x).2 (Units.mk0 _ (zero_le.trans_lt hPQ).ne')
    exact ⟨k, hk⟩
  have hopen : IsOpen (Ideal.span (({P, π ^ k} : Finset A) : Set A) : Set A) := by
    have htop : Ideal.span (({P, π ^ k} : Finset A) : Set A) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (hπ.isUnit.pow k)
    rw [htop]
    exact isOpen_univ
  refine ⟨Subtype.val ⁻¹' rationalSubset Aplus {P, π ^ k} Q,
    mem_spaRationalFamily_iff.mpr ⟨_, _, hopen, rfl⟩, fun w hw ↦ ?_, fun hcl ↦ ?_⟩
  · have hxw : x ⤳ w := specializes_iff_mem_closure.mpr hw
    have hP := (mem_basicOpen_iff_valuation _ _ _).mp (mem_basicOpen_of_specializes_of_lt hxw hPQ)
    have hk' := (mem_basicOpen_iff_valuation _ _ _).mp
      (mem_basicOpen_of_specializes_of_lt (a := π ^ k) (b := Q) hxw (by rwa [map_pow]))
    refine (mem_rationalSubset_iff _ _ _ _).mpr ⟨w.property, fun t ht ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← valuation_le_iff]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hP.1
      · exact Finset.mem_singleton.mp ht ▸ hk'.1
    · rw [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h0
      exact hP.2 h0
  · have hyW : y.val ∈ basicOpen Q (π * P) := mem_basicOpen_of_specializes_of_lt hzy hQP
    obtain ⟨w, hwW, hwN⟩ := mem_closure_iff.mp hcl _
      ((isOpen_basicOpen Q (π * P)).preimage continuous_subtypeVal) hyW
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

/-- Over a Tate ring, every open subset that contains the closure of a point `x` of rank at most
one contains a rational subset that contains the closure of `x`. -/
theorem exists_mem_spaRationalFamily_subset_of_closure_singleton_subset {x : spa Aplus}
    (hx : @ValuativeRel.IsRankLeOne A _ x.val.toValuativeRel) {U : Set (spa Aplus)}
    (hU : IsOpen U) (hxU : closure {x} ⊆ U) :
    ∃ N ∈ spaRationalFamily Aplus, closure {x} ⊆ N ∧ N ⊆ U := by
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
  exact hwy (subset_closure (Set.mem_iInter₂.mp hw y hyt))

end TauCeti.ValuationSpectrum
