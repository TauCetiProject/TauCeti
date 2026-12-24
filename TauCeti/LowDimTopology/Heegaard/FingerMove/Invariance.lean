/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.HomotopyEquiv
public import TauCeti.LowDimTopology.Heegaard.Bigon
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Cancellation
public import TauCeti.LowDimTopology.Heegaard.Reverse.Differential
public import TauCeti.LowDimTopology.Heegaard.StableInvariant.Equiv

/-!
# Invariance of the hat homology under a finger move

A finger move pushes an `α`-curve of a Heegaard diagram across one arc of a `β`-curve, creating two
intersection points. Cancelling the pairs of generators which differ only in the new point they use
reduces the hat complex of the new diagram to a complex on the old generators. This file identifies
the reduced differential with the hat differential of the original diagram, and deduces that the two
hat complexes are chain homotopy equivalent.

Let `R` be the region which the finger leaves into, on the left of the arc of the `α`-curve where
the finger starts. The identification is proved for a weakly admissible diagram in two cases.

* **`R` contains a basepoint.** A counted domain from a generator using the second new point to an
  old generator would have to cover `R`, so there is none, and the correction term of the
  cancellation vanishes. Neither diagram has to be nice.
* **`R` is a bigon, and both diagrams are nice.** Every counted domain is then a single bigon or
  rectangle. The domain `R` of the original diagram is cut by the finger, so it is no longer counted
  directly, and the correction term of the cancellation restores exactly this domain.

These are the regions in which the finger of a nice isotopy may end. The finger considered here
crosses a single arc of a `β`-curve; both possible sides of that arc are treated, the second one by
reversing the `β`-curves.

The hypothesis that the new hat differential squares to zero is needed for the new complex to have
a homology. The corresponding statement for the original diagram is a consequence.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomotopyEquivFingerMove`: the chain homotopy
  equivalence from the hat complex of a diagram to that of the diagram after a finger move.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomotopyEquivLeftFingerMove`: the same for a
  finger move across a `β`-arc having the finger on its left.

The isomorphism of hat homologies which such an equivalence induces is
`TauCeti.LinearHomotopyEquiv.homologyEquiv`.

## Main results

* `TauCeti.HeegaardRegionSystem.hatDomains_fingerMove_eq_empty_of_mem_range_basepoint`: when `R`
  contains a basepoint, no domain from a generator using the second new point to an old generator
  is counted.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.domLCongr_comp_hatDifferential_fingerMove`: the
  reduced differential of the cancellation is the hat differential of the original diagram.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDifferential_comp_self_of_fingerMove`: the hat
  differential of the original diagram squares to zero if that of the new diagram does.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatStableObject_fingerMove` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatStableClass_fingerMove`: the stable object and
  the stable hat invariant are unchanged by the finger move; the versions for a finger on the left
  of the `β`-arc are `hatStableObject_leftFingerMove` and `hatStableClass_leftFingerMove`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), Definition 3.3 and Section 7.
* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Section 7.3.
* S. Sarkar, J. Wang, *An algorithm for computing some Heegaard Floer homologies*,
  [arXiv:math/0607777](https://arxiv.org/abs/math/0607777).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [DecidableEq Point] {P : FingerPath Point} {hP : H.IsFingerPath P}

section Corners

variable {g g' : (H.fingerMove hP).Generator} {D : Region ⊕ Fin 2 → ℤ}

/-- The corner conditions of a domain of the new diagram at the two new points, read along the
`α`-curve of the finger. -/
private theorem corner_eq (hD : (H.fingerMove hP).IsDomainBetween g g' D) :
    D (Sum.inr 0) - D (Sum.inl (H.alphaRight P.alphaStart)) -
        (D (Sum.inl (H.betaLeft P.betaStart)) - D (Sum.inr 1)) =
      (H.fingerMove hP).generatorChain g' (Sum.inr 0) -
        (H.fingerMove hP).generatorChain g (Sum.inr 0) ∧
    D (Sum.inl (H.betaLeft P.betaStart)) - D (Sum.inr 1) -
        (D (Sum.inl (H.alphaLeft P.alphaStart)) - D (Sum.inl (H.alphaRight P.alphaStart))) =
      (H.fingerMove hP).generatorChain g' (Sum.inr 1) -
        (H.fingerMove hP).generatorChain g (Sum.inr 1) := by
  have h (k : Fin 2) := congrFun (isDomainBetween_iff.mp hD).1 (Sum.inr k)
  have h0 := h 0
  have h1 := h 1
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, fingerMove_alphaNext,
    fingerMove_alphaLeft, fingerMove_alphaRight, fingerMoveAlphaNext_symm_inr_zero,
    fingerMoveAlphaNext_symm_inr_one, fingerMoveAlphaLeft_inl, fingerMoveAlphaRight_inl,
    hP.alphaStart_mem_alphaLeftCut, hP.alphaStart_notMem_alphaRightCut, ite_true, ite_false,
    fingerMoveAlphaLeft_inr_zero, fingerMoveAlphaRight_inr_zero, fingerMoveAlphaLeft_inr_one,
    fingerMoveAlphaRight_inr_one, Pi.sub_apply] at h0 h1
  exact ⟨h0, h1⟩

/-- An old generator uses neither new point. -/
private theorem generatorChain_old (x : H.Generator) (k : Fin 2) :
    (H.fingerMove hP).generatorChain (H.fingerMoveGenerator hP x) (Sum.inr k) = 0 := by
  simp

/-- A generator using the new point `Sum.inr k` does not use the other one. -/
private theorem generatorChain_tip {k : Fin 2} (hg : g ∈ H.fingerMoveTipGenerators hP k)
    (j : Fin 2) :
    (H.fingerMove hP).generatorChain g (Sum.inr j) = if k = j then 1 else 0 := by
  rw [← fingerMoveTipGenerator_eq_self hg, generatorChain_fingerMoveTipGenerator_inr]

end Corners

variable [DecidableEq Region] [Fintype Point] [Fintype Region] {χ : Region → ℤ} {e : ℤ}

section Basepoint

/-- When the finger leaves into a region containing a basepoint, no domain is counted from a
generator using the second new point to an old generator: such a domain covers the rest of the
region of the finger, which contains the basepoint. -/
theorem hatDomains_fingerMove_eq_empty_of_mem_range_basepoint
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (χ' : Region ⊕ Fin 2 → ℤ)
    {g : (H.fingerMove hP).Generator} (hg : g ∈ H.fingerMoveTipGenerators hP 1)
    (y : H.Generator) :
    (H.fingerMove hP).hatDomains χ' g (H.fingerMoveGenerator hP y) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨z, hz'⟩ := hR
  have hR0 : D (Sum.inl (H.alphaLeft P.alphaStart)) = 0 := by simpa [hz'] using hz z
  obtain ⟨h0, h1⟩ := corner_eq hD
  have hcut := hD0 (Sum.inr 0)
  simp only [generatorChain_old, generatorChain_tip hg, Pi.zero_apply] at h0 h1 hcut
  simp at h0 h1
  omega

end Basepoint

section Bigon

variable (h : H.IsNice χ) (h' : (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e))
  (hW : H.WeaklyAdmissible) (hc : H.cornerCount (H.alphaLeft P.alphaStart) = 2)
  (hz : ∀ z, H.basepoint z ≠ H.alphaLeft P.alphaStart)

omit [Fintype Region] in
include hP hc in
/-- The two arcs of a finger through a bigon start at the same point. -/
private theorem betaStart_eq : P.betaStart = P.alphaStart :=
  eq_of_alphaLeft_eq_of_betaRight_eq hc rfl hP.alphaLeft_alphaStart_eq_betaRight_betaStart.symm

omit [Fintype Region] in
include hP hc in
/-- The bigon is to the right of the `β`-arc starting at the start of its `α`-side. -/
private theorem betaRight_alphaStart : H.betaRight P.alphaStart = H.alphaLeft P.alphaStart := by
  rw [← betaStart_eq (hP := hP) hc, ← hP.alphaLeft_alphaStart_eq_betaRight_betaStart,
    betaStart_eq (hP := hP) hc]

omit [Fintype Region] in
include h' hc hz in
/-- A finger through a bigon cuts it into two bigons, when the new diagram is nice. -/
private theorem cornerCount_pieces :
    (H.fingerMove hP).cornerCount (Sum.inr 0) = 2 ∧
      (H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) = 2 := by
  have hsum := H.cornerCount_fingerMove_inl_add_inr_zero hP
  rw [hc, ite_eq_right
      (betaLeft_ne_of_cornerCount_eq_two hc rfl (betaRight_alphaStart (hP := hP) hc) _),
    ite_eq_right (alphaRight_ne_of_cornerCount_eq_two hc rfl _)] at hsum
  have h0 := (isNice_iff.mp h' (Sum.inr 0) (by simp)).2
  have h1 := (isNice_iff.mp h' (Sum.inl (H.alphaLeft P.alphaStart)) (by simpa using hz)).2
  omega

include h' hW hc hz in
/-- A counted domain of the new diagram has total multiplicity at most one on the two pieces of the
bigon cut by the finger and on the tip. -/
private theorem sum_pieces_le_one {g g' : (H.fingerMove hP).Generator} {D : Region ⊕ Fin 2 → ℤ}
    (hD : D ∈ (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e) g g') :
    D (Sum.inr 0) + D (Sum.inl (H.alphaLeft P.alphaStart)) + D (Sum.inr 1) ≤ 1 := by
  have hne : g ≠ g' := by
    rintro rfl
    simp [(WeaklyAdmissible.fingerMove H hP hW).hatDomains_self, -mem_hatDomains_iff] at hD
  obtain ⟨hD, hDz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨h0, h1⟩ := cornerCount_pieces h' hc hz
  refine le_trans ?_ (h'.sum_cornerCount_eq_two_le_one_of_ne hD hD0 hDz hne hμ.le)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := {Sum.inr 0, Sum.inl (H.alphaLeft P.alphaStart), Sum.inr 1}) ?_ fun r _ _ => hD0 r)
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  · simp [Finset.insert_subset_iff, h0, h1]

/-! ### The coefficients at the new generators -/

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The points of a generator using a new point. -/
private theorem point_fingerMoveTipGenerator {y : (H.fingerMove hP).Generator}
    {hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart} (k : Fin 2) :
    (H.fingerMove hP).point (H.fingerMoveTipGenerator hP y hy k) =
      Function.update ((H.fingerMove hP).point y) (H.alpha P.alphaStart) (Sum.inr k) := by
  ext i
  simp [fingerMoveTipGenerator_val, Function.update_apply]

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The points of an old generator. -/
private theorem point_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove hP).point (H.fingerMoveGenerator hP x) = Sum.inl ∘ H.point x := by
  ext i
  simp

include h' hW hc hz in
/-- A domain counted from an old generator to one using the first new point covers the cut-off
piece of the bigon and neither of its neighbours. -/
private theorem covers_cut {x : H.Generator} {g : (H.fingerMove hP).Generator}
    (hg : g ∈ H.fingerMoveTipGenerators hP 0) {D : Region ⊕ Fin 2 → ℤ}
    (hD : D ∈ (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e)
      (H.fingerMoveGenerator hP x) g) :
    D (Sum.inr 0) ≠ 0 ∧ D ((H.fingerMove hP).alphaRight (Sum.inl P.alphaStart)) = 0 ∧
      D ((H.fingerMove hP).betaLeft (Sum.inl P.alphaStart)) = 0 := by
  have hsum := sum_pieces_le_one h' hW hc hz hD
  obtain ⟨hD, -, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨h0, h1⟩ := corner_eq hD
  have hβ : (H.fingerMove hP).betaLeft (Sum.inl P.alphaStart) =
      Sum.inl (H.betaLeft P.betaStart) := by
    rw [← betaStart_eq (hP := hP) hc]
    simp [hP.betaStart_notMem_betaLeftCut]
  have hα : (H.fingerMove hP).alphaRight (Sum.inl P.alphaStart) =
      Sum.inl (H.alphaRight P.alphaStart) := by
    simp [hP.alphaStart_notMem_alphaRightCut]
  have hS := hD0 (Sum.inl (H.alphaRight P.alphaStart))
  have hR' := hD0 (Sum.inl (H.betaLeft P.betaStart))
  have hR := hD0 (Sum.inl (H.alphaLeft P.alphaStart))
  have ht := hD0 (Sum.inr 1)
  rw [generatorChain_old, generatorChain_tip hg] at h0 h1
  simp only [Pi.zero_apply, ite_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false] at *
  rw [hα, hβ]
  omega

include h' hW hc hz in
/-- A domain counted from a generator using the second new point to an old one covers the rest of
the bigon and neither of its neighbours. -/
private theorem covers_rest {y : H.Generator} {g : (H.fingerMove hP).Generator}
    (hg : g ∈ H.fingerMoveTipGenerators hP 1) {D : Region ⊕ Fin 2 → ℤ}
    (hD : D ∈ (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e) g
      (H.fingerMoveGenerator hP y)) :
    D (Sum.inl (H.alphaLeft P.alphaStart)) ≠ 0 ∧
      D ((H.fingerMove hP).alphaRight (Sum.inr 1)) = 0 ∧
        D ((H.fingerMove hP).betaLeft (Sum.inr 1)) = 0 := by
  have hsum := sum_pieces_le_one h' hW hc hz hD
  obtain ⟨hD, -, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨h0, h1⟩ := corner_eq hD
  have hS := hD0 (Sum.inl (H.alphaRight P.alphaStart))
  have hR' := hD0 (Sum.inl (H.betaLeft P.betaStart))
  have hcut := hD0 (Sum.inr 0)
  have ht := hD0 (Sum.inr 1)
  rw [generatorChain_old, generatorChain_tip hg] at h0 h1
  simp only [Pi.zero_apply, ite_true, one_ne_zero, ite_false] at *
  rw [fingerMove_alphaRight, fingerMove_betaLeft, fingerMoveAlphaRight_inr_one,
    fingerMoveBetaLeft_inr_one]
  omega

include h' hW hc hz in
/-- **From the old generators to the first new point.** The hat differential joins an old generator
`x` to a generator `g` using the first new point only across the cut-off piece of the bigon, with
coefficient one. -/
private theorem hatCoefficient_old_tip (x : H.Generator) {g : (H.fingerMove hP).Generator}
    (hg : g ∈ H.fingerMoveTipGenerators hP 0) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x) g =
      open scoped Classical in if H.point x (H.alpha P.alphaStart) = P.alphaStart ∧
        (H.fingerMove hP).point g = Function.update (Sum.inl ∘ H.point x) (H.alpha P.alphaStart)
          (Sum.inr 0) then 1 else 0 := by
  have hW' := WeaklyAdmissible.fingerMove H hP hW
  have hc' := (cornerCount_pieces h' hc hz).1
  have hα : (H.fingerMove hP).alphaLeft (Sum.inl P.alphaStart) = Sum.inr 0 := by
    simp [hP.alphaStart_mem_alphaLeftCut]
  have hβ : (H.fingerMove hP).betaRight (Sum.inl P.alphaStart) = Sum.inr 0 := by
    rw [← betaStart_eq (hP := hP) hc]
    simp [hP.betaStart_mem_betaRightCut]
  split_ifs with hx
  · exact h'.hatCoefficient_eq_one hW' hc' (by simp) hα hβ
      (by rw [point_fingerMoveGenerator]; simpa using hx.1)
      (by rw [point_fingerMoveGenerator]; simpa using hx.2)
      fun D hD => covers_cut h' hW hc hz hg hD
  · by_contra hne
    obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hne
    obtain ⟨h1, h2, h3⟩ := covers_cut h' hW hc hz hg hD
    obtain ⟨-, hx1, hx2⟩ := h'.eq_single_of_mem_hatDomains hW' hc' hα hβ hD h1 h2 h3
    rw [point_fingerMoveGenerator] at hx1 hx2
    exact hx ⟨by simpa using hx1, by simpa using hx2⟩

include h' hW hc hz in
/-- **From the second new point to the old generators.** The hat differential joins a generator `g`
using the second new point to an old generator `y` only across the rest of the bigon, with
coefficient one. -/
private theorem hatCoefficient_tip_old {g : (H.fingerMove hP).Generator}
    (hg : g ∈ H.fingerMoveTipGenerators hP 1) (y : H.Generator) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) g (H.fingerMoveGenerator hP y) =
      open scoped Classical in if Sum.inl ∘ H.point y =
        Function.update ((H.fingerMove hP).point g) (H.alpha P.alphaStart)
          (Sum.inl (H.alphaNext P.alphaStart)) then 1 else 0 := by
  have hW' := WeaklyAdmissible.fingerMove H hP hW
  have hc' := (cornerCount_pieces h' hc hz).2
  have hα : (H.fingerMove hP).alphaLeft (Sum.inr 1) = Sum.inl (H.alphaLeft P.alphaStart) := by
    simp
  have hβ : (H.fingerMove hP).betaRight (Sum.inr 1) = Sum.inl (H.alphaLeft P.alphaStart) := by
    simp [hP.alphaLeft_alphaStart_eq_betaRight_betaStart]
  split_ifs with hy
  · exact h'.hatCoefficient_eq_one hW' hc' (by simpa using hz) hα hβ (by simpa using hg)
      (by rw [point_fingerMoveGenerator]; simpa using hy)
      fun D hD => covers_rest h' hW hc hz hg hD
  · by_contra hne
    obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hne
    obtain ⟨h1, h2, h3⟩ := covers_rest h' hW hc hz hg hD
    obtain ⟨-, -, hy2⟩ := h'.eq_single_of_mem_hatDomains hW' hc' hα hβ hD h1 h2 h3
    rw [point_fingerMoveGenerator] at hy2
    exact hy (by simpa using hy2)

include h' hW hc hz in
/-- **Between the two new points.** The hat differential joins a generator using the second new
point to no generator using the first one other than its partner. -/
private theorem eq_of_hatCoefficient_tip_tip_ne_zero {g g' : H.fingerMoveTipGenerators hP 1}
    (hne : (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) g
      (H.fingerMoveTipEquiv hP 1 0 g') ≠ 0) : g = g' := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hne
  have hsum := sum_pieces_le_one h' hW hc hz hD
  obtain ⟨hD, hDz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨h0, h1⟩ := corner_eq hD
  have hS := hD0 (Sum.inl (H.alphaRight P.alphaStart))
  have hR' := hD0 (Sum.inl (H.betaLeft P.betaStart))
  have hR := hD0 (Sum.inl (H.alphaLeft P.alphaStart))
  have hcut := hD0 (Sum.inr 0)
  rw [generatorChain_tip g.property, generatorChain_tip (H.fingerMoveTipEquiv hP 1 0 g').property]
    at h0 h1
  simp only [Pi.zero_apply, ite_true, one_ne_zero, zero_ne_one, ite_false] at h0 h1 hS hR' hR hcut
  have ht : 1 ≤ D (Sum.inr 1) := by omega
  -- Remove the tip: what is left is a nonnegative domain of Maslov index zero.
  have hT := single_inr_one_mem_hatDomains_fingerMove (hP := hP) (y := g')
    (hy := fst_alpha_of_mem_fingerMoveTipGenerators g'.property) χ e
  rw [fingerMoveTipGenerator_eq_self g'.property, ← coe_fingerMoveTipEquiv_apply] at hT
  obtain ⟨hT, hTz, -, hTμ⟩ := mem_hatDomains_iff.mp hT
  have hEμ := hD.maslovIndex_add (H.fingerMoveEuler P χ e) hT.neg
  rw [maslovIndex_neg, hTμ, hμ, add_neg_cancel] at hEμ
  refine Subtype.ext (h'.eq_of_maslovIndex_nonpos (hD.add hT.neg) (fun r => ?_)
    (fun z => by rw [Pi.add_apply, Pi.neg_apply, hDz z, hTz z, neg_zero, add_zero]) hEμ.le)
  by_cases hr : r = Sum.inr 1
  · subst hr
    simpa using ht
  · simpa [hr] using hD0 r

include h hW hc hz in
/-- **The counted domain lost by the finger move.** The coefficients of the hat differential of the
original diagram are those of the new one, corrected by the bigon the finger cuts. -/
private theorem hatCoefficient_eq_add (x y : H.Generator) :
    H.hatCoefficient χ x y =
      (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
          (H.fingerMoveGenerator hP y) +
        open scoped Classical in if H.point x (H.alpha P.alphaStart) = P.alphaStart ∧
          H.point y = Function.update (H.point x) (H.alpha P.alphaStart)
            (H.alphaNext P.alphaStart) then 1 else 0 := by
  have hβ := betaRight_alphaStart (hP := hP) hc
  have hab := betaStart_eq (hP := hP) hc
  have hχ := (isNice_iff.mp h _ hz).1
  rw [hatCoefficient_fingerMove, hatCoefficient_def, ← Set.inter_ofPred_eq_sep,
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _
      {D | H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)}
      (hW.finite_hatDomains χ x y), Nat.cast_add]
  congr 1
  -- A lost domain covers the bigon and neither of its neighbours, so it is the bigon.
  have hlost {D : Region → ℤ} (hD : D ∈ H.hatDomains χ x y)
      (hlt : D (H.betaLeft P.alphaStart) < H.alphaBoundary D P.alphaStart) :
      D = Pi.single (H.alphaLeft P.alphaStart) 1 ∧
        H.point x (H.alpha P.alphaStart) = P.alphaStart ∧
          H.point y = Function.update (H.point x) (H.alpha P.alphaStart)
            (H.alphaNext P.alphaStart) := by
    have hne : x ≠ y := by
      rintro rfl
      simp [hW.hatDomains_self, -mem_hatDomains_iff] at hD
    have hle : D (H.alphaLeft P.alphaStart) ≤ 1 := by
      obtain ⟨hD, hDz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
      exact (Finset.single_le_sum (fun r _ => hD0 r)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)).trans
          (h.sum_cornerCount_eq_two_le_one_of_ne hD hD0 hDz hne hμ.le)
    have hD0 := (mem_hatDomains_iff.mp hD).2.2.1
    have hS : 0 ≤ D (H.alphaRight P.alphaStart) := hD0 _
    have hR' : 0 ≤ D (H.betaLeft P.alphaStart) := hD0 _
    rw [alphaBoundary_apply] at hlt
    exact h.eq_single_of_mem_hatDomains hW hc rfl hβ hD (by omega) (by omega) (by omega)
  rw [hab]
  split_ifs with hxy
  · rw [show H.hatDomains χ x y \
        {D | H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.alphaStart)} =
        {Pi.single (H.alphaLeft P.alphaStart) 1} from Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hW.single_mem_hatDomains hχ hc hz rfl hβ hxy.1 hxy.2, by
        simp [alphaRight_ne_of_cornerCount_eq_two hc rfl,
          betaLeft_ne_of_cornerCount_eq_two hc rfl hβ]⟩,
        fun D hD => (hlost hD.1 (not_le.mp hD.2)).1⟩, Set.ncard_singleton, Nat.cast_one]
  · rw [show H.hatDomains χ x y \
        {D | H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.alphaStart)} = ∅ from
      Set.eq_empty_of_forall_notMem fun D hD => hxy (hlost hD.1 (not_le.mp hD.2)).2,
      Set.ncard_empty, Nat.cast_zero]

end Bigon

/-! ### The reduced differential is the old hat differential -/

section Reduced

/-- The boundary of a chain on the generators using the second new point has no coefficient on an
old generator, when the finger leaves into a region containing a basepoint. -/
private theorem hatDifferential_mapDomain_eq_zero
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (χ' : Region ⊕ Fin 2 → ℤ)
    (c : H.fingerMoveTipGenerators hP 1 →₀ ZMod 2) (y : H.Generator) :
    (H.fingerMove hP).hatDifferential χ' (c.mapDomain (↑)) (H.fingerMoveGenerator hP y) = 0 := by
  rw [hatDifferential_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  refine Finset.sum_eq_zero fun g _ => ?_
  dsimp only
  rw [hatCoefficient_eq_zero_of_hatDomains_eq_empty
    (hatDomains_fingerMove_eq_empty_of_mem_range_basepoint hR χ' g.property y), mul_zero]

/-- The inverse of the pivot block sends the coefficients at the first new point of the boundary of
an old generator `x` using the start of a bigon to the partner of `x` using the second one. -/
private theorem symm_pivot_single (h' : (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e))
    (hW : H.WeaklyAdmissible) (hc : H.cornerCount (H.alphaLeft P.alphaStart) = 2)
    (hz : ∀ z, H.basepoint z ≠ H.alphaLeft P.alphaStart) {x : H.Generator}
    (hx : H.point x (H.alpha P.alphaStart) = P.alphaStart)
    {k : H.fingerMoveTipGenerators hP 1}
    (hk : (H.fingerMove hP).point k =
      Function.update (Sum.inl ∘ H.point x) (H.alpha P.alphaStart) (Sum.inr 1)) :
    (LinearEquiv.ofBijective _ (hW.bijective_blockEliminationPivot_fingerMove hP χ e)).symm
        (((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)
          (Finsupp.single (H.fingerMoveGenerator hP x) 1)).subtypeDomain
            (· ∈ H.fingerMoveTipGenerators hP 0)) = Finsupp.single k 1 := by
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  ext l
  rw [LinearMap.blockEliminationPivot_single_apply, Finsupp.subtypeDomain_apply,
    hatDifferential_single_apply, hatDifferential_single_apply, one_mul, one_mul, one_mul,
    hatCoefficient_old_tip h' hW hc hz x l.property]
  obtain ⟨g, rfl⟩ := (H.fingerMoveTipEquiv hP 1 0).surjective l
  have hpoint : (H.fingerMove hP).point (H.fingerMoveTipEquiv hP 1 0 g) =
      Function.update ((H.fingerMove hP).point g) (H.alpha P.alphaStart) (Sum.inr 0) := by
    rw [coe_fingerMoveTipEquiv_apply, point_fingerMoveTipGenerator]
  split_ifs with hl
  · -- The partner of `k` is the only generator reached from `x`.
    have hgk : g = k := (H.fingerMoveTipEquiv hP 1 0).injective <| Subtype.ext <|
      (H.fingerMove hP).point_injective <| by
        rw [hl.2, coe_fingerMoveTipEquiv_apply, point_fingerMoveTipGenerator, hk,
          Function.update_idem]
    have h1 := hW.hatCoefficient_fingerMoveTipGenerator_one_zero (hP := hP) (y := k)
      (hy := fst_alpha_of_mem_fingerMoveTipGenerators k.property) χ e
    rw [fingerMoveTipGenerator_eq_self k.property] at h1
    rw [hgk, coe_fingerMoveTipEquiv_apply, h1]
  · by_contra hne
    obtain rfl := eq_of_hatCoefficient_tip_tip_ne_zero h' hW hc hz (Ne.symm hne)
    exact hl ⟨hx, by rw [hpoint, hk, Function.update_idem]⟩

variable (hP) in
/-- **The reduced differential of a finger move is the old hat differential.** Let the finger leave
into a region which contains a basepoint, or which is a bigon when both diagrams are nice. Then
the Schur complements of the pivot block at the new generators are the coefficients of the hat
differential of the original, weakly admissible diagram. -/
theorem WeaklyAdmissible.blockElimination_fingerMove_single_apply (hW : H.WeaklyAdmissible)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint ∨
      H.IsNice χ ∧ (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e) ∧
        H.cornerCount (H.alphaLeft P.alphaStart) = 2) (x y : H.Generator) :
    LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e)
        (Finsupp.single (H.fingerMoveGeneratorComplEquiv hP x) 1)
        (H.fingerMoveGeneratorComplEquiv hP y) = H.hatCoefficient χ x y := by
  rw [LinearMap.blockElimination_single_apply, coe_fingerMoveGeneratorComplEquiv_apply,
    coe_fingerMoveGeneratorComplEquiv_apply, hatDifferential_single_apply, one_mul]
  by_cases hb : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint
  · rw [hatDifferential_mapDomain_eq_zero hb, sub_zero,
      hatCoefficient_fingerMove_of_mem_range_basepoint hP e hb]
  obtain ⟨h, h', hc⟩ := hR.resolve_left hb
  have hz (z : Basepoint) : H.basepoint z ≠ H.alphaLeft P.alphaStart := fun hz => hb ⟨z, hz⟩
  rw [hatCoefficient_eq_add (hP := hP) h hW hc hz, sub_eq_add_neg, ZModModule.neg_eq_self]
  congr 1
  by_cases hx : H.point x (H.alpha P.alphaStart) = P.alphaStart
  · -- The only correction runs through the pair of new generators replacing the point of `x`.
    have hy : (H.fingerMoveGenerator hP x).1 (H.alpha P.alphaStart) = H.beta P.betaStart := by
      rw [fingerMoveGenerator_fst, ← H.beta_coe, ← H.point_apply, hx, betaStart_eq (hP := hP) hc]
    have hk : (H.fingerMove hP).point (H.fingerMoveTipGenerator hP _ hy 1) =
        Function.update (Sum.inl ∘ H.point x) (H.alpha P.alphaStart) (Sum.inr 1) := by
      rw [point_fingerMoveTipGenerator, point_fingerMoveGenerator]
    rw [symm_pivot_single h' hW hc hz hx
        (k := ⟨_, fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ hy 1⟩) hk,
      Finsupp.mapDomain_single, hatDifferential_single_apply, one_mul,
      hatCoefficient_tip_old h' hW hc hz
        (fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ hy 1), hk, Function.update_idem,
      ← Function.comp_update]
    simp only [Sum.inl_injective.comp_left.eq_iff, hx, true_and]
  · -- No generator using the first new point is reached from `x`.
    have h0 : ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)
        (Finsupp.single (H.fingerMoveGenerator hP x) 1)).subtypeDomain
          (· ∈ H.fingerMoveTipGenerators hP 0) = 0 := by
      ext l
      rw [Finsupp.subtypeDomain_apply, hatDifferential_single_apply, one_mul,
        hatCoefficient_old_tip h' hW hc hz x l.property, ite_eq_right fun hl => hx hl.1,
        zero_apply]
    rw [h0, map_zero, Finsupp.mapDomain_zero, map_zero, zero_apply,
      ite_eq_right fun hxy => hx hxy.1]

variable (hP) in
/-- The identification of the old generators with the generators using neither new point carries the
hat differential of the original diagram to the reduced differential of the finger move. -/
theorem WeaklyAdmissible.domLCongr_comp_hatDifferential_fingerMove (hW : H.WeaklyAdmissible)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint ∨
      H.IsNice χ ∧ (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e) ∧
        H.cornerCount (H.alphaLeft P.alphaStart) = 2) :
    (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
        (H.fingerMoveGeneratorComplEquiv hP)).toLinearMap ∘ₗ H.hatDifferential χ =
      LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e) ∘ₗ
        (Finsupp.domLCongr (H.fingerMoveGeneratorComplEquiv hP)).toLinearMap := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun g => ?_)
  obtain ⟨y, rfl⟩ := (H.fingerMoveGeneratorComplEquiv hP).surjective g
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, hW.blockElimination_fingerMove_single_apply hP hR]
  simp [Finsupp.domLCongr_apply]

end Reduced

/-! ### Invariance -/

section Invariance

variable (hP) (hW : H.WeaklyAdmissible)
  (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint ∨
    H.IsNice χ ∧ (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e) ∧
      H.cornerCount (H.alphaLeft P.alphaStart) = 2)
  (hd : (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
    (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) = 0)

include hW hR hd in
/-- If the hat differential of the diagram after the finger move squares to zero, so does that of
the original diagram. -/
theorem WeaklyAdmissible.hatDifferential_comp_self_of_fingerMove :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 :=
  (LinearEquiv.comp_self_eq_zero_iff_of_comp_eq _
    (hW.domLCongr_comp_hatDifferential_fingerMove hP hR)).mp
      ((hW.fingerMoveTipContraction hP χ e hd).dN_comp_dN_eq_zero hd)

/-- **A finger move is a chain homotopy equivalence of hat complexes.** For a finger leaving into a
region which contains a basepoint, or which is a bigon when both diagrams are nice, the hat complex
of the original, weakly admissible diagram is identified with the reduced complex of the
cancellation of the new generators, whose inclusion is a chain homotopy equivalence. -/
noncomputable def WeaklyAdmissible.hatHomotopyEquivFingerMove :
    LinearHomotopyEquiv (H.hatDifferential χ)
      ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)) :=
  (LinearHomotopyEquiv.ofLinearEquiv (Finsupp.domLCongr (H.fingerMoveGeneratorComplEquiv hP))
    (hW.domLCongr_comp_hatDifferential_fingerMove hP hR)).trans
      (hW.fingerMoveTipContraction hP χ e hd).toLinearContraction.toLinearHomotopyEquiv

/-- The chain map of a finger move includes the old generators and corrects by generators using the
second new point, as in the cancellation of the new generators. -/
@[simp]
theorem WeaklyAdmissible.hatHomotopyEquivFingerMove_hom :
    (hW.hatHomotopyEquivFingerMove hP hR hd).hom =
      (hW.fingerMoveTipContraction hP χ e hd).incl ∘ₗ
        (Finsupp.domLCongr (H.fingerMoveGeneratorComplEquiv hP)).toLinearMap := by
  rw [hatHomotopyEquivFingerMove, LinearHomotopyEquiv.trans_hom,
    LinearHomotopyEquiv.ofLinearEquiv_hom, LinearContraction.toLinearHomotopyEquiv_hom]

/-- The inverse chain map of a finger move is the projection of the cancellation of the new
generators, read on the old generators. -/
@[simp]
theorem WeaklyAdmissible.hatHomotopyEquivFingerMove_inv :
    (hW.hatHomotopyEquivFingerMove hP hR hd).inv =
      (Finsupp.domLCongr (H.fingerMoveGeneratorComplEquiv hP)).symm.toLinearMap ∘ₗ
        (hW.fingerMoveTipContraction hP χ e hd).proj := by
  rw [hatHomotopyEquivFingerMove, LinearHomotopyEquiv.trans_inv,
    LinearHomotopyEquiv.ofLinearEquiv_inv, LinearContraction.toLinearHomotopyEquiv_inv]

/-- **The stable object is unchanged by a finger move** leaving into a region which contains a
basepoint, or which is a bigon when both diagrams are nice. -/
theorem WeaklyAdmissible.hatStableObject_fingerMove [Fintype Basepoint] :
    (H.fingerMove hP).hatStableObject (H.fingerMoveEuler P χ e) hd =
      H.hatStableObject χ (hW.hatDifferential_comp_self_of_fingerMove hP hR hd) := by
  rw [hatStableObject_def, hatStableObject_def, eq_comm, StableObject.mk_eq_mk_iff]
  exact ⟨.ofLinearHomotopyEquiv (hW.hatHomotopyEquivFingerMove hP hR hd) _⟩

/-- **The stable hat invariant is unchanged by a finger move** leaving into a region which contains
a basepoint, or which is a bigon when both diagrams are nice. -/
theorem WeaklyAdmissible.hatStableClass_fingerMove [Fintype Basepoint] :
    (H.fingerMove hP).hatStableClass (H.fingerMoveEuler P χ e) hd =
      H.hatStableClass χ (hW.hatDifferential_comp_self_of_fingerMove hP hR hd) := by
  rw [← stableClass_hatStableObject, ← stableClass_hatStableObject,
    hW.hatStableObject_fingerMove hP hR hd]

end Invariance

/-! ### The finger move across a `β`-arc having the finger on its left -/

section Left

variable (hP : H.reverseBeta.IsFingerPath P) (hW : H.WeaklyAdmissible)
  (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint ∨
    H.IsNice χ ∧ (H.leftFingerMove hP).IsNice (H.fingerMoveEuler P χ e) ∧
      H.cornerCount (H.alphaLeft P.alphaStart) = 2)
  (hd : (H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
    (H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) = 0)

omit [Fintype Region] in
include hR in
/-- The condition on the region of the finger, read in the diagram with the `β`-curves
reversed. -/
private theorem reverseBeta_region_condition :
    H.reverseBeta.alphaLeft P.alphaStart ∈ Set.range H.reverseBeta.basepoint ∨
      H.reverseBeta.IsNice χ ∧
        (H.reverseBeta.fingerMove hP).IsNice (H.reverseBeta.fingerMoveEuler P χ e) ∧
          H.reverseBeta.cornerCount (H.reverseBeta.alphaLeft P.alphaStart) = 2 := by
  rw [leftFingerMove_def] at hR
  simpa using hR

/-- Reversing the `β`-curves back intertwines the hat differentials of the two finger moves. -/
private theorem domLCongr_comp_hatDifferential_leftFingerMove :
    (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
        (H.leftFingerMoveGeneratorEquiv hP)).toLinearMap ∘ₗ
        (H.reverseBeta.fingerMove hP).hatDifferential (H.reverseBeta.fingerMoveEuler P χ e) =
      (H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
        (Finsupp.domLCongr (H.leftFingerMoveGeneratorEquiv hP)).toLinearMap := by
  rw [fingerMoveEuler_reverseBeta]
  exact domLCongr_comp_hatDifferential _
    (hatCoefficient_leftFingerMove_leftFingerMoveGeneratorEquiv hP _)

include hd in
private theorem hatDifferential_fingerMove_reverseBeta_comp_self :
    (H.reverseBeta.fingerMove hP).hatDifferential (H.reverseBeta.fingerMoveEuler P χ e) ∘ₗ
      (H.reverseBeta.fingerMove hP).hatDifferential (H.reverseBeta.fingerMoveEuler P χ e) = 0 :=
  (LinearEquiv.comp_self_eq_zero_iff_of_comp_eq _
    (domLCongr_comp_hatDifferential_leftFingerMove (χ := χ) (e := e) hP)).mp hd

include hW hR hd in
/-- If the hat differential of the diagram after a finger move across a `β`-arc having the finger on
its left squares to zero, so does that of the original diagram. -/
theorem WeaklyAdmissible.hatDifferential_comp_self_of_leftFingerMove :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 :=
  (LinearEquiv.comp_self_eq_zero_iff_of_comp_eq _ (domLCongr_comp_hatDifferential
    H.reverseBetaGeneratorEquiv (H.hatCoefficient_reverseBeta χ))).mp
    (((weaklyAdmissible_reverseBeta H).mpr hW).hatDifferential_comp_self_of_fingerMove hP
      (reverseBeta_region_condition hP hR)
      (hatDifferential_fingerMove_reverseBeta_comp_self hP hd))

/-- **A finger move across a `β`-arc having the finger on its left is a chain homotopy equivalence
of hat complexes**, for a finger leaving into a region which contains a basepoint, or which is a
bigon when both diagrams are nice. It is the chain homotopy equivalence
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomotopyEquivFingerMove` of the diagram with the
`β`-curves reversed. -/
noncomputable def WeaklyAdmissible.hatHomotopyEquivLeftFingerMove :
    LinearHomotopyEquiv (H.hatDifferential χ)
      ((H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e)) :=
  ((LinearHomotopyEquiv.ofLinearEquiv (Finsupp.domLCongr H.reverseBetaGeneratorEquiv)
    (domLCongr_comp_hatDifferential _ (H.hatCoefficient_reverseBeta χ))).trans
    (((weaklyAdmissible_reverseBeta H).mpr hW).hatHomotopyEquivFingerMove hP
      (reverseBeta_region_condition hP hR)
      (hatDifferential_fingerMove_reverseBeta_comp_self hP hd))).trans
    (LinearHomotopyEquiv.ofLinearEquiv (Finsupp.domLCongr (H.leftFingerMoveGeneratorEquiv hP))
      (domLCongr_comp_hatDifferential_leftFingerMove hP))

/-- **The stable object is unchanged by a finger move across a `β`-arc having the finger on its
left**, leaving into a region which contains a basepoint, or which is a bigon when both diagrams
are nice. -/
theorem WeaklyAdmissible.hatStableObject_leftFingerMove [Fintype Basepoint] :
    (H.leftFingerMove hP).hatStableObject (H.fingerMoveEuler P χ e) hd =
      H.hatStableObject χ (hW.hatDifferential_comp_self_of_leftFingerMove hP hR hd) := by
  rw [hatStableObject_def, hatStableObject_def, eq_comm, StableObject.mk_eq_mk_iff]
  exact ⟨.ofLinearHomotopyEquiv (hW.hatHomotopyEquivLeftFingerMove hP hR hd) _⟩

/-- **The stable hat invariant is unchanged by a finger move across a `β`-arc having the finger on
its left**, leaving into a region which contains a basepoint, or which is a bigon when both
diagrams are nice. -/
theorem WeaklyAdmissible.hatStableClass_leftFingerMove [Fintype Basepoint] :
    (H.leftFingerMove hP).hatStableClass (H.fingerMoveEuler P χ e) hd =
      H.hatStableClass χ (hW.hatDifferential_comp_self_of_leftFingerMove hP hR hd) := by
  rw [← stableClass_hatStableObject, ← stableClass_hatStableObject,
    hW.hatStableObject_leftFingerMove hP hR hd]

end Left

end HeegaardRegionSystem

end TauCeti
