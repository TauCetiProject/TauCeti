/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
import Mathlib.Tactic.Linarith

/-!
# Corners of the regions after a finger move, and nice isotopies

A nice isotopy of Ozsváth, Stipsicz and Szabó pushes a finger of an `α`-curve of a nice diagram
along an arc `γ` that leaves the `α`-curve into a region `R`, crosses some `β`-arcs and ends in a
region `D_f`, under conditions on the regions met by `γ` which make the result nice again. On the
incidence data `TauCeti.HeegaardRegionSystem` such an isotopy is modelled by a sequence of finger
moves (`TauCeti.HeegaardRegionSystem.fingerMove`, and `TauCeti.HeegaardRegionSystem.leftFingerMove`
for a `β`-arc having the region of the finger on its left), each across one `β`-arc: the first
leaves the `α`-arc starting at `γ(0)`, and each later one leaves the arc around the tip of the
previous finger, which has the region just entered on its left and the previous tip on its right.
This file computes how a finger move changes the numbers of corners of the regions, and when the
result is nice.

**Corners.** Write `R` for the region of the finger, to the left of the `α`-arc it leaves, `S` for
the region to the right of that arc, which contains the inside of the finger, and `R'` for the
region beyond the `β`-arc it crosses. Each of the two new points has one corner in each of `S`,
`R'`, the tip and a piece of `R`: the cut-off piece at the first new point and the rest of `R` at
the second. So the tip is a bigon, `S` and `R'` gain two corners each, the other old regions keep
theirs, and the two pieces of `R` have together two corners more than `R`, and more when `S` or
`R'` is `R` (`TauCeti.HeegaardRegionSystem.cornerCount_fingerMove_inl_of_ne`,
`TauCeti.HeegaardRegionSystem.cornerCount_fingerMove_inl_add_inr_zero`). These counts follow from
the point measures of transported domains
(`TauCeti.HeegaardRegionSystem.pointMeasure_fingerMove_fingerMoveDomain_inl`,
`TauCeti.HeegaardRegionSystem.pointMeasure_fingerMove_fingerMoveDomain_inr`), since the point
measures of a domain add up to a quarter of its multiplicities weighted by the numbers of corners
(`TauCeti.HeegaardRegionSystem.sum_pointMeasure`). How the corners of `R` are shared out depends on
the cut, so the number of corners of the cut-off piece is read on the new diagram.

**Niceness.** After a finger move `R'` has two more corners, so a nice diagram need not stay nice;
the condition that persists through the steps of a nice isotopy is to be nice away from the region
the tip has just entered (`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom`). For a diagram nice away
from `R`, the new diagram is nice away from `R'`
(`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNiceAwayFrom_fingerMove_iff`) exactly when

* `S` is a bigon or contains a basepoint, unless it is `R` or `R'`;
* the cut-off piece of `R`, which contains no basepoint, is a bigon or a square;
* the rest of `R`, unless it is the region `R'` just entered, is a disc and a bigon or a square, or
  contains a basepoint.

These are the conditions of a nice arc on the regions it starts from and passes through. At a later
step `S` is the previous tip, a bigon. The new diagram is nice
(`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNice_fingerMove_iff`) when moreover the rest of
`R` is nice whether or not it is `R'`, and the region `R'` where the finger ends, if it is not
`R`, is a bigon or contains a basepoint, and contains a basepoint if it is `S`, which then gains
four corners: the conditions of a nice arc on its last region. The basepoints stay in the old
regions in this model of the move, so a piece of `R` containing a basepoint is the rest of `R`, not
the cut-off piece. The cut-off piece is a disc in a nice diagram, which is why its Euler
characteristic is taken to be `1`. The same holds for
`TauCeti.HeegaardRegionSystem.leftFingerMove`, read through the reversal of the `β`-curves
(`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNiceAwayFrom_leftFingerMove_iff`,
`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNice_leftFingerMove_iff`).

## Main results

* `TauCeti.HeegaardRegionSystem.cornerCount_fingerMove_inr_one`: the tip of the finger is a bigon.
* `TauCeti.HeegaardRegionSystem.cornerCount_fingerMove_inl_of_ne`: the regions other than the
  region of the finger keep their corners, except that the inside of the finger and the region
  beyond the `β`-arc gain two each.
* `TauCeti.HeegaardRegionSystem.cornerCount_fingerMove_inl_add_inr_zero`: the two pieces of the
  region of the finger have together two corners more than it, and two more for each of `R'` and
  `S` that is that region.
* `TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNiceAwayFrom_fingerMove_iff` and
  `TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNice_fingerMove_iff`: when a finger move keeps
  a diagram nice away from the region the finger enters, and when it makes it nice; and their
  counterparts for `TauCeti.HeegaardRegionSystem.leftFingerMove`.
* `TauCeti.HeegaardRegionSystem.IsNice.of_fingerMove` and
  `TauCeti.HeegaardRegionSystem.IsNice.of_leftFingerMove`: conversely, the original diagram is nice
  if the new one is and the region of the finger is a bigon or a square or contains a basepoint.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.3 (nice arcs and nice isotopies) and Theorem 3.8 (nice moves preserve niceness).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777) (nice diagrams).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

section Corner

variable [Fintype Point] [DecidableEq Region]

/-- The tip of the finger is a bigon, with its corners at the two new points. -/
@[simp]
theorem cornerCount_fingerMove_inr_one : (H.fingerMove hP).cornerCount (Sum.inr 1) = 2 := by
  have hsymm (q : Point) : (H.fingerMoveAlphaNext P).symm (Sum.inl q) ≠ Sum.inr 0 := by
    rw [Ne, Equiv.symm_apply_eq, fingerMoveAlphaNext_inr_zero]
    exact Sum.inl_ne_inr
  simp only [cornerCount_eq_card, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [cornerRegion_eq, -fingerMoveAlphaLeft_inl, -fingerMoveAlphaRight_inl, hsymm]

/-- The numbers of corners of the regions after the finger move, weighted by a transported domain:
the point measures of the transported domain add up to those of the original one plus
`D(R') + D(S)`. -/
private theorem sum_mul_cornerCount_fingerMove [Fintype Region] (D : Region → ℤ) :
    ∑ r, (D r : ℚ) * (H.fingerMove hP).cornerCount (Sum.inl r) +
        D (H.alphaLeft P.alphaStart) * (H.fingerMove hP).cornerCount (Sum.inr 0) =
      ∑ r, (D r : ℚ) * H.cornerCount r + 2 * D (H.betaLeft P.betaStart) +
        2 * D (H.alphaRight P.alphaStart) + 2 * D (H.alphaLeft P.alphaStart) := by
  have hnew := (H.fingerMove hP).sum_pointMeasure (H.fingerMoveDomain P D)
  have hold := H.sum_pointMeasure D
  simp only [Fintype.sum_sum_type, H.pointMeasure_fingerMove_fingerMoveDomain_inl hP,
    H.pointMeasure_fingerMove_fingerMoveDomain_inr hP, Fin.sum_univ_two, fingerMoveDomain_inl,
    fingerMoveDomain_inr_zero, fingerMoveDomain_inr_one, H.cornerCount_fingerMove_inr_one hP]
    at hnew
  push_cast at hnew
  linarith

/-- **Corners after a finger move.** A region other than the region `R` of the finger keeps its
corners, except that the region `R'` beyond the `β`-arc and the region `S` inside the finger gain
two corners each, at the two new points. -/
theorem cornerCount_fingerMove_inl_of_ne {r : Region} (hr : r ≠ H.alphaLeft P.alphaStart) :
    (H.fingerMove hP).cornerCount (Sum.inl r) = H.cornerCount r +
      (if H.betaLeft P.betaStart = r then 2 else 0) +
        (if H.alphaRight P.alphaStart = r then 2 else 0) := by
  have := H.finite_region
  cases nonempty_fintype Region
  have h := H.sum_mul_cornerCount_fingerMove hP (Pi.single r 1)
  simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Ne.symm hr, ite_false, add_zero,
    mul_ite, mul_one, mul_zero] at h
  split_ifs at h ⊢ <;> (rw [← Nat.cast_inj (R := ℚ)]; push_cast; linarith)

/-- **Corners of the two pieces of the region of the finger.** The cut-off piece and the rest of
the region `R` of the finger have together the corners of `R`, one corner at each new point, and
two more corners at the new points for each of `R'` and `S` that is `R`. -/
theorem cornerCount_fingerMove_inl_add_inr_zero :
    (H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) +
        (H.fingerMove hP).cornerCount (Sum.inr 0) =
      H.cornerCount (H.alphaLeft P.alphaStart) + 2 +
        (if H.betaLeft P.betaStart = H.alphaLeft P.alphaStart then 2 else 0) +
          (if H.alphaRight P.alphaStart = H.alphaLeft P.alphaStart then 2 else 0) := by
  have := H.finite_region
  cases nonempty_fintype Region
  have h := H.sum_mul_cornerCount_fingerMove hP (Pi.single (H.alphaLeft P.alphaStart) 1)
  simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero] at h
  split_ifs at h ⊢ <;> (rw [← Nat.cast_inj (R := ℚ)]; push_cast; linarith)

end Corner

section Nice

variable {H} [Fintype Point] [DecidableEq Region] {χ : Region → ℤ}

/-- **A step of a nice isotopy.** Let the diagram be nice away from the region `R` of the finger.
After the finger move, the diagram is nice away from the region `R'` beyond the `β`-arc exactly
when the region `S` inside the finger is a bigon or contains a basepoint, unless it is `R` or `R'`;
the cut-off piece of `R` is a bigon or a square; and the rest of `R`, unless it is `R'`, contains a
basepoint or is a disc and a bigon or a square. The cut-off piece is taken to be a disc. -/
theorem IsNiceAwayFrom.isNiceAwayFrom_fingerMove_iff
    (h : H.IsNiceAwayFrom χ (H.alphaLeft P.alphaStart)) :
    (H.fingerMove hP).IsNiceAwayFrom (H.fingerMoveEuler P χ 1)
        (Sum.inl (H.betaLeft P.betaStart)) ↔
      (H.alphaRight P.alphaStart ≠ H.alphaLeft P.alphaStart →
        H.alphaRight P.alphaStart ≠ H.betaLeft P.betaStart →
          (∀ z, H.basepoint z ≠ H.alphaRight P.alphaStart) →
            H.cornerCount (H.alphaRight P.alphaStart) = 2) ∧
      ((H.fingerMove hP).cornerCount (Sum.inr 0) = 2 ∨
        (H.fingerMove hP).cornerCount (Sum.inr 0) = 4) ∧
      (H.alphaLeft P.alphaStart ≠ H.betaLeft P.betaStart →
        (∀ z, H.basepoint z ≠ H.alphaLeft P.alphaStart) →
          χ (H.alphaLeft P.alphaStart) = 1 ∧
            ((H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) = 2 ∨
              (H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) = 4)) := by
  rw [isNiceAwayFrom_iff] at h ⊢
  have hb (r : Region) :
      (∀ z, (H.fingerMove hP).basepoint z ≠ Sum.inl r) ↔ ∀ z, H.basepoint z ≠ r := by simp
  have hnb (k : Fin 2) (z : Basepoint) : (H.fingerMove hP).basepoint z ≠ Sum.inr k := by simp
  constructor
  · intro hnew
    refine ⟨fun hSR hSR' hS => ?_, (hnew (Sum.inr 0) (by simp) (hnb 0)).2, fun hRR' hR => ?_⟩
    · -- The region inside the finger gains two corners.
      have h₁ := (hnew (Sum.inl _) (by simpa using hSR') ((hb _).2 hS)).2
      rw [H.cornerCount_fingerMove_inl_of_ne hP hSR] at h₁
      simp only [Ne.symm hSR', ite_false, ite_true] at h₁
      obtain ⟨-, hc | hc⟩ := h _ hSR hS <;> omega
    · simpa using hnew (Sum.inl _) (by simpa using hRR') ((hb _).2 hR)
  · rintro ⟨hS, hcut, hR⟩ (r | k) hr' hbr
    · rw [hb] at hbr
      have hrR' : r ≠ H.betaLeft P.betaStart := fun h => hr' (by rw [h])
      by_cases hrR : r = H.alphaLeft P.alphaStart
      · -- The rest of the region of the finger.
        subst hrR
        simpa using hR hrR' hbr
      -- Another old region keeps its Euler characteristic, and gains two corners if it is the
      -- region inside the finger.
      obtain ⟨hχ, hc⟩ := h r hrR hbr
      rw [H.cornerCount_fingerMove_inl_of_ne hP hrR]
      simp only [Ne.symm hrR', ite_false, add_zero]
      refine ⟨by simpa using hχ, ?_⟩
      by_cases hSr : H.alphaRight P.alphaStart = r
      · subst hSr
        simp [hS hrR hrR' hbr]
      · simpa [hSr] using hc
    · -- The cut-off piece and the tip.
      fin_cases k
      · exact ⟨by simp, hcut⟩
      · exact ⟨by simp, Or.inl (H.cornerCount_fingerMove_inr_one hP)⟩

/-- **The last step of a nice isotopy.** Let the diagram be nice away from the region `R` of the
finger. After the finger move, the diagram is nice exactly when the conditions of
`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNiceAwayFrom_fingerMove_iff` hold, the rest of `R`
contains a basepoint or is a disc and a bigon or a square, and the region `R'` where the finger
ends, if it is not `R`, contains a basepoint or is a bigon other than `S`. -/
theorem IsNiceAwayFrom.isNice_fingerMove_iff
    (h : H.IsNiceAwayFrom χ (H.alphaLeft P.alphaStart)) :
    (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ 1) ↔
      (H.alphaRight P.alphaStart ≠ H.alphaLeft P.alphaStart →
        H.alphaRight P.alphaStart ≠ H.betaLeft P.betaStart →
          (∀ z, H.basepoint z ≠ H.alphaRight P.alphaStart) →
            H.cornerCount (H.alphaRight P.alphaStart) = 2) ∧
      ((H.fingerMove hP).cornerCount (Sum.inr 0) = 2 ∨
        (H.fingerMove hP).cornerCount (Sum.inr 0) = 4) ∧
      ((∀ z, H.basepoint z ≠ H.alphaLeft P.alphaStart) →
          χ (H.alphaLeft P.alphaStart) = 1 ∧
            ((H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) = 2 ∨
              (H.fingerMove hP).cornerCount (Sum.inl (H.alphaLeft P.alphaStart)) = 4)) ∧
      (H.betaLeft P.betaStart ≠ H.alphaLeft P.alphaStart →
        (∀ z, H.basepoint z ≠ H.betaLeft P.betaStart) →
          H.cornerCount (H.betaLeft P.betaStart) = 2 ∧
            H.alphaRight P.alphaStart ≠ H.betaLeft P.betaStart) := by
  rw [isNice_iff_isNiceAwayFrom (Sum.inl (H.betaLeft P.betaStart)),
    h.isNiceAwayFrom_fingerMove_iff]
  simp only [fingerMove_basepoint, Function.comp_apply, ne_eq, Sum.inl.injEq,
    fingerMoveEuler_inl, sub_self, Pi.single_zero, Pi.zero_apply, add_zero]
  by_cases hR'R : H.betaLeft P.betaStart = H.alphaLeft P.alphaStart
  · -- The finger ends in the rest of its own region.
    rw [hR'R]
    simp only [not_true_eq_false, false_implies, and_true]
    tauto
  -- Otherwise the region where the finger ends keeps its Euler characteristic and gains two
  -- corners, or four if it is also the region inside the finger.
  have hR' := (isNiceAwayFrom_iff.mp h) _ hR'R
  rw [H.cornerCount_fingerMove_inl_of_ne hP hR'R]
  simp only [ite_true]
  constructor
  · rintro ⟨⟨hS, hcut, hR⟩, hfin⟩
    refine ⟨hS, hcut, fun hb => hR (Ne.symm hR'R) hb, fun _ hb => ?_⟩
    obtain ⟨-, hc⟩ := hfin hb
    have hc' := (hR' hb).2
    by_cases hSR' : H.alphaRight P.alphaStart = H.betaLeft P.betaStart
    · simp only [hSR', ite_true] at hc
      omega
    · simp only [hSR', ite_false, add_zero] at hc
      exact ⟨by omega, hSR'⟩
  · rintro ⟨hS, hcut, hR, hfin⟩
    refine ⟨⟨hS, hcut, fun _ hb => hR hb⟩, fun hb => ?_⟩
    obtain ⟨hc, hSR'⟩ := hfin hR'R hb
    exact ⟨(hR' hb).1, by simp [hc, hSR']⟩

/-- **Niceness before a finger move.** If the diagram is nice after the finger move, and the region
`R` of the finger is a bigon or a square unless it contains a basepoint, then the original diagram
is nice. The condition on `R` is needed: a hexagon can be cut into two squares. -/
theorem IsNice.of_fingerMove {e : ℤ} (h : (H.fingerMove hP).IsNice (H.fingerMoveEuler P χ e))
    (hR : (∀ z, H.basepoint z ≠ H.alphaLeft P.alphaStart) →
      H.cornerCount (H.alphaLeft P.alphaStart) = 2 ∨
        H.cornerCount (H.alphaLeft P.alphaStart) = 4) : H.IsNice χ := by
  rw [isNice_iff] at h ⊢
  intro r hr
  obtain ⟨hχ, hc⟩ := h (Sum.inl r) (by simpa using hr)
  by_cases hrR : r = H.alphaLeft P.alphaStart
  · -- The cut-off piece is a disc, so the region of the finger keeps its Euler characteristic.
    subst hrR
    have he : e = 1 := by simpa using (h (Sum.inr 0) (by simp)).1
    exact ⟨by simpa [he] using hχ, hR hr⟩
  -- Another region keeps its Euler characteristic. It loses two corners if it is `R'` and two if it
  -- is `S`, and it keeps at least one, since these regions have a corner at an end of their arc.
  refine ⟨by simpa [hrR] using hχ, ?_⟩
  rw [H.cornerCount_fingerMove_inl_of_ne hP hrR] at hc
  have hpos (q : Point) (k : Fin 4) (hq : H.cornerRegion q k = r) : 0 < H.cornerCount r := by
    rw [cornerCount_eq_card]
    exact Finset.card_pos.mpr ⟨(q, k), by simpa using hq⟩
  have hβ (hR' : H.betaLeft P.betaStart = r) : 0 < H.cornerCount r := by
    rcases isCrossingCompatible_iff.mp (H.crossingCompatible P.betaStart) with
      ⟨h', -⟩ | ⟨-, -, -, h'⟩
    · exact hpos P.betaStart 0 (by simpa [cornerRegion_eq] using h'.trans hR')
    · exact hpos P.betaStart 3 (by simpa [cornerRegion_eq] using h'.trans hR')
  have hα (hS : H.alphaRight P.alphaStart = r) : 0 < H.cornerCount r :=
    hpos P.alphaStart 3 (by simpa [cornerRegion_eq] using hS)
  split_ifs at hc with hR' hS hS
  · have := hβ hR'
    omega
  · have := hβ hR'
    omega
  · have := hα hS
    omega
  · simpa using hc

/-! ### Finger moves across a `β`-arc having the finger on its left -/

variable {Q : FingerPath Point} (hQ : H.reverseBeta.IsFingerPath Q)

/-- **A step of a nice isotopy across a `β`-arc having the finger on its left.** The counterpart of
`TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNiceAwayFrom_fingerMove_iff` for
`TauCeti.HeegaardRegionSystem.leftFingerMove`, where the region beyond the `β`-arc ending at
`Q.betaStart` is the region to the right of the `β`-arc starting at `H.betaNext.symm Q.betaStart`.
-/
theorem IsNiceAwayFrom.isNiceAwayFrom_leftFingerMove_iff
    (h : H.IsNiceAwayFrom χ (H.alphaLeft Q.alphaStart)) :
    (H.leftFingerMove hQ).IsNiceAwayFrom (H.fingerMoveEuler Q χ 1)
        (Sum.inl (H.betaRight (H.betaNext.symm Q.betaStart))) ↔
      (H.alphaRight Q.alphaStart ≠ H.alphaLeft Q.alphaStart →
        H.alphaRight Q.alphaStart ≠ H.betaRight (H.betaNext.symm Q.betaStart) →
          (∀ z, H.basepoint z ≠ H.alphaRight Q.alphaStart) →
            H.cornerCount (H.alphaRight Q.alphaStart) = 2) ∧
      ((H.leftFingerMove hQ).cornerCount (Sum.inr 0) = 2 ∨
        (H.leftFingerMove hQ).cornerCount (Sum.inr 0) = 4) ∧
      (H.alphaLeft Q.alphaStart ≠ H.betaRight (H.betaNext.symm Q.betaStart) →
        (∀ z, H.basepoint z ≠ H.alphaLeft Q.alphaStart) →
          χ (H.alphaLeft Q.alphaStart) = 1 ∧
            ((H.leftFingerMove hQ).cornerCount (Sum.inl (H.alphaLeft Q.alphaStart)) = 2 ∨
              (H.leftFingerMove hQ).cornerCount (Sum.inl (H.alphaLeft Q.alphaStart)) = 4)) := by
  have h' : H.reverseBeta.IsNiceAwayFrom χ (H.reverseBeta.alphaLeft Q.alphaStart) := by
    simpa using h
  simpa [leftFingerMove_def] using h'.isNiceAwayFrom_fingerMove_iff hQ

/-- **The last step of a nice isotopy across a `β`-arc having the finger on its left.** The
counterpart of `TauCeti.HeegaardRegionSystem.IsNiceAwayFrom.isNice_fingerMove_iff` for
`TauCeti.HeegaardRegionSystem.leftFingerMove`. -/
theorem IsNiceAwayFrom.isNice_leftFingerMove_iff
    (h : H.IsNiceAwayFrom χ (H.alphaLeft Q.alphaStart)) :
    (H.leftFingerMove hQ).IsNice (H.fingerMoveEuler Q χ 1) ↔
      (H.alphaRight Q.alphaStart ≠ H.alphaLeft Q.alphaStart →
        H.alphaRight Q.alphaStart ≠ H.betaRight (H.betaNext.symm Q.betaStart) →
          (∀ z, H.basepoint z ≠ H.alphaRight Q.alphaStart) →
            H.cornerCount (H.alphaRight Q.alphaStart) = 2) ∧
      ((H.leftFingerMove hQ).cornerCount (Sum.inr 0) = 2 ∨
        (H.leftFingerMove hQ).cornerCount (Sum.inr 0) = 4) ∧
      ((∀ z, H.basepoint z ≠ H.alphaLeft Q.alphaStart) →
          χ (H.alphaLeft Q.alphaStart) = 1 ∧
            ((H.leftFingerMove hQ).cornerCount (Sum.inl (H.alphaLeft Q.alphaStart)) = 2 ∨
              (H.leftFingerMove hQ).cornerCount (Sum.inl (H.alphaLeft Q.alphaStart)) = 4)) ∧
      (H.betaRight (H.betaNext.symm Q.betaStart) ≠ H.alphaLeft Q.alphaStart →
        (∀ z, H.basepoint z ≠ H.betaRight (H.betaNext.symm Q.betaStart)) →
          H.cornerCount (H.betaRight (H.betaNext.symm Q.betaStart)) = 2 ∧
            H.alphaRight Q.alphaStart ≠ H.betaRight (H.betaNext.symm Q.betaStart)) := by
  have h' : H.reverseBeta.IsNiceAwayFrom χ (H.reverseBeta.alphaLeft Q.alphaStart) := by
    simpa using h
  simpa [leftFingerMove_def] using h'.isNice_fingerMove_iff hQ

/-- **Niceness before a finger move across a `β`-arc having the finger on its left.** The
counterpart of `TauCeti.HeegaardRegionSystem.IsNice.of_fingerMove` for
`TauCeti.HeegaardRegionSystem.leftFingerMove`. -/
theorem IsNice.of_leftFingerMove {e : ℤ}
    (h : (H.leftFingerMove hQ).IsNice (H.fingerMoveEuler Q χ e))
    (hR : (∀ z, H.basepoint z ≠ H.alphaLeft Q.alphaStart) →
      H.cornerCount (H.alphaLeft Q.alphaStart) = 2 ∨
        H.cornerCount (H.alphaLeft Q.alphaStart) = 4) : H.IsNice χ := by
  rw [← isNice_reverseBeta]
  refine IsNice.of_fingerMove hQ (e := e) ?_ (by simpa using hR)
  simpa [leftFingerMove_def] using h

end Nice

end HeegaardRegionSystem

end TauCeti
