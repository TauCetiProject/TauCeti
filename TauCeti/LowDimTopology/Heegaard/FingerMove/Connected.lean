/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.RegionBoundary
import TauCeti.GroupTheory.Perm.Cycle.Arc

/-!
# Existence of finger moves in regions with connected boundary

A finger move of a Heegaard diagram pushes a finger of an `α`-arc through the region `R` to its
left and across a `β`-arc having `R` to its right. The construction
`TauCeti.HeegaardRegionSystem.fingerMove` takes as data the way in which the finger cuts `R` into
two pieces (`TauCeti.HeegaardRegionSystem.IsFingerPath`). This file shows that such data exist
whenever the boundary of every region is a single closed walk for some signs of the crossings
compatible with the labels (`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`), as in a
diagram whose regions are discs, and that the new diagram has the same property, so that finger
moves can be iterated. The cut is made on the incidence data, along the boundary walk for these
signs; it is a cut of the region on the surface when the signs are the geometric ones.

**The cut.** Walked with `R` on the left, the boundary of `R` follows the `α`-arc of the finger
forwards and the `β`-arc backwards. So the part of the walk after the `β`-arc and before the
`α`-arc runs from the start of the `β`-arc to the start of the `α`-arc, and it is the part of the
old boundary on the cut-off piece.

**The new boundary walks.** The boundary of the cut-off piece consists of this part, of the first
part of the `α`-arc and of the first part of the `β`-arc; the boundary of the rest of `R` consists
of the other part of the old walk and of the last parts of the two arcs. The tip is a bigon, and the
walks around the regions beyond the two arcs only make a detour along the finger.

The finger must leave into a region other than the one behind the `α`-arc, and the region beyond
the `β`-arc must be another one too: otherwise a second side of one of the two arcs lies on the
boundary of `R`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsCrossingSign.exists_isFingerPath`: the finger move from an `α`-arc
  across a `β`-arc on the same boundary walk of the region to its left exists.
* `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries.exists_isFingerPath`: the finger move
  from an `α`-arc across a `β`-arc on the boundary of the region to its left exists, and it leaves
  the boundary of every region connected.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (winding a curve to make a diagram
  admissible).
-/


namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

open Function

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Cut

variable {a b : Point} {C : Set (ArcSide Point)}

open scoped Classical in
variable (H a b C) in
/-- The finger path from the `α`-arc starting at `a` to the `β`-arc starting at `b` whose cut-off
piece contains the sides in `C`, besides the first parts of these two arcs. -/
private noncomputable def cutPath : FingerPath Point :=
  letI := H.pointFintype
  ⟨a, b, {q | ArcSide.alphaLeft q ∈ C ∨ q = a}, {q | ArcSide.alphaRight q ∈ C},
    {q | ArcSide.betaLeft q ∈ C}, {q | ArcSide.betaRight q ∈ C ∨ q = b}⟩

@[simp]
private theorem cutPath_alphaStart : (cutPath H a b C).alphaStart = a := rfl

@[simp]
private theorem cutPath_betaStart : (cutPath H a b C).betaStart = b := rfl

private theorem mem_cutPath_alphaLeftCut {q : Point} :
    q ∈ (cutPath H a b C).alphaLeftCut ↔ ArcSide.alphaLeft q ∈ C ∨ q = a := by
  simp [cutPath]

private theorem mem_cutPath_alphaRightCut {q : Point} :
    q ∈ (cutPath H a b C).alphaRightCut ↔ ArcSide.alphaRight q ∈ C := by
  simp [cutPath]

private theorem mem_cutPath_betaLeftCut {q : Point} :
    q ∈ (cutPath H a b C).betaLeftCut ↔ ArcSide.betaLeft q ∈ C := by
  simp [cutPath]

private theorem mem_cutPath_betaRightCut {q : Point} :
    q ∈ (cutPath H a b C).betaRightCut ↔ ArcSide.betaRight q ∈ C ∨ q = b := by
  simp [cutPath]

variable (H a C) in
/-- The new region at the start of an old side along the boundary walk: the cut-off piece for the
sides of `C` and the `α`-arc of the finger, and the old region otherwise. -/
private noncomputable def startLabel (s : ArcSide Point) : Region ⊕ Fin 2 :=
  open scoped Classical in
  if s ∈ C ∨ s = .alphaLeft a then Sum.inr 0 else Sum.inl (H.sideRegion s)

variable (H b C) in
/-- The new region at the end of an old side along the boundary walk: the cut-off piece for the
sides of `C` and the `β`-arc of the finger, and the old region otherwise. -/
private noncomputable def endLabel (s : ArcSide Point) : Region ⊕ Fin 2 :=
  open scoped Classical in
  if s ∈ C ∨ s = .betaRight b then Sum.inr 0 else Sum.inl (H.sideRegion s)

private theorem fingerMoveAlphaLeft_cutPath_inl [DecidableEq Point] (q : Point) :
    H.fingerMoveAlphaLeft (cutPath H a b C) (Sum.inl q) = startLabel H a C (.alphaLeft q) := by
  rw [fingerMoveAlphaLeft_inl, startLabel, sideRegion_alphaLeft]
  classical exact if_congr (by simp [mem_cutPath_alphaLeftCut]) rfl rfl

private theorem fingerMoveAlphaRight_cutPath_inl [DecidableEq Point] (q : Point) :
    H.fingerMoveAlphaRight (cutPath H a b C) (Sum.inl q) = endLabel H b C (.alphaRight q) := by
  rw [fingerMoveAlphaRight_inl, endLabel, sideRegion_alphaRight]
  classical exact if_congr (by simp [mem_cutPath_alphaRightCut]) rfl rfl

private theorem fingerMoveBetaLeft_cutPath_inl [DecidableEq Point] (q : Point) :
    H.fingerMoveBetaLeft (cutPath H a b C) (Sum.inl q) = startLabel H a C (.betaLeft q) := by
  rw [fingerMoveBetaLeft_inl, startLabel, sideRegion_betaLeft]
  classical exact if_congr (by simp [mem_cutPath_betaLeftCut]) rfl rfl

private theorem fingerMoveBetaRight_cutPath_inl [DecidableEq Point] (q : Point) :
    H.fingerMoveBetaRight (cutPath H a b C) (Sum.inl q) = endLabel H b C (.betaRight q) := by
  rw [fingerMoveBetaRight_inl, endLabel, sideRegion_betaRight]
  classical exact if_congr (by simp [mem_cutPath_betaRightCut]) rfl rfl

/-- The hypotheses on the arc `C` of the boundary of the region of the finger, for the signs `σ` of
the crossings: it is the part of the boundary walk after the `β`-arc starting at `b` and before the
`α`-arc starting at `a`. -/
private structure IsCut (H : HeegaardRegionSystem n Point Region Basepoint) (σ : Point → Bool)
    (a b : Point) (C : Set (ArcSide Point)) : Prop where
  sign : H.IsCrossingSign σ
  region_eq : H.alphaLeft a = H.betaRight b
  alphaRight_ne : H.alphaRight a ≠ H.alphaLeft a
  betaLeft_ne : H.betaLeft b ≠ H.alphaLeft a
  alphaLeft_notMem : ArcSide.alphaLeft a ∉ C
  betaRight_notMem : ArcSide.betaRight b ∉ C
  region_eq_of_mem {s} : s ∈ C → H.sideRegion s = H.alphaLeft a
  mem_iff (s) : s ∈ C ∨ s = .betaRight b ↔
    H.boundaryNext σ s ∈ C ∨ H.boundaryNext σ s = .alphaLeft a

variable {σ : Point → Bool} (h : H.IsCut σ a b C)

include h

private theorem IsCut.alphaRight_notMem : ArcSide.alphaRight a ∉ C :=
  fun hs => h.alphaRight_ne (by simpa using h.region_eq_of_mem hs)

private theorem IsCut.betaLeft_notMem : ArcSide.betaLeft b ∉ C :=
  fun hs => h.betaLeft_ne (by simpa using h.region_eq_of_mem hs)

/-- The new regions agree at every corner at an old crossing. -/
private theorem IsCut.endLabel_eq (s : ArcSide Point) :
    endLabel H b C s = startLabel H a C (H.boundaryNext σ s) := by
  rw [endLabel, startLabel, h.sign.sideRegion_boundaryNext]
  classical exact if_congr (h.mem_iff s) rfl rfl

variable [DecidableEq Point]

private theorem IsCut.alphaLeft_symm (q : Point) :
    H.fingerMoveAlphaLeft (cutPath H a b C)
        ((H.fingerMoveAlphaNext (cutPath H a b C)).symm (Sum.inl q)) =
      endLabel H b C (.alphaLeft (H.alphaNext.symm q)) :=
  H.apply_fingerMoveAlphaNext_symm_inl _ (g := fun p => endLabel H b C (.alphaLeft p))
    (by simp [endLabel, cutPath_alphaStart, h.alphaLeft_notMem])
    (fun r hr => by
      rw [cutPath_alphaStart] at hr
      rw [fingerMoveAlphaLeft_inl, endLabel, sideRegion_alphaLeft]
      classical exact if_congr (by simp [mem_cutPath_alphaLeftCut, hr]) rfl rfl) q

private theorem IsCut.alphaRight_symm (q : Point) :
    H.fingerMoveAlphaRight (cutPath H a b C)
        ((H.fingerMoveAlphaNext (cutPath H a b C)).symm (Sum.inl q)) =
      startLabel H a C (.alphaRight (H.alphaNext.symm q)) :=
  H.apply_fingerMoveAlphaNext_symm_inl _ (g := fun p => startLabel H a C (.alphaRight p))
    (by simp [startLabel, cutPath_alphaStart, h.alphaRight_notMem])
    (fun r _ => by
      rw [fingerMoveAlphaRight_inl, startLabel, sideRegion_alphaRight]
      classical exact if_congr (by simp [mem_cutPath_alphaRightCut]) rfl rfl) q

private theorem IsCut.betaLeft_symm (q : Point) :
    H.fingerMoveBetaLeft (cutPath H a b C)
        ((H.fingerMoveBetaNext (cutPath H a b C)).symm (Sum.inl q)) =
      endLabel H b C (.betaLeft (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl _ (g := fun p => endLabel H b C (.betaLeft p))
    (by simp [endLabel, cutPath_betaStart, h.betaLeft_notMem])
    (fun r _ => by
      rw [fingerMoveBetaLeft_inl, endLabel, sideRegion_betaLeft]
      classical exact if_congr (by simp [mem_cutPath_betaLeftCut]) rfl rfl) q

private theorem IsCut.betaRight_symm (q : Point) :
    H.fingerMoveBetaRight (cutPath H a b C)
        ((H.fingerMoveBetaNext (cutPath H a b C)).symm (Sum.inl q)) =
      startLabel H a C (.betaRight (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl _ (g := fun p => startLabel H a C (.betaRight p))
    (by simp [startLabel, cutPath_betaStart, h.betaRight_notMem])
    (fun r hr => by
      rw [cutPath_betaStart] at hr
      rw [fingerMoveBetaRight_inl, startLabel, sideRegion_betaRight]
      classical exact if_congr (by simp [mem_cutPath_betaRightCut, hr]) rfl rfl) q

/-- The new labels at an old crossing `q` are those of a positive crossing if `σ q` is `true`, and
those of a crossing that is positive after reversing the `β`-curves otherwise. -/
private theorem IsCut.crossing_labels (q : Point) :
    let P := cutPath H a b C
    let p := (H.fingerMoveAlphaNext P).symm (Sum.inl q)
    let p' := (H.fingerMoveBetaNext P).symm (Sum.inl q)
    if σ q then
      H.fingerMoveAlphaLeft P p = H.fingerMoveBetaLeft P (Sum.inl q) ∧
        H.fingerMoveAlphaRight P p = H.fingerMoveBetaLeft P p' ∧
          H.fingerMoveAlphaLeft P (Sum.inl q) = H.fingerMoveBetaRight P (Sum.inl q) ∧
            H.fingerMoveAlphaRight P (Sum.inl q) = H.fingerMoveBetaRight P p'
    else
      H.fingerMoveAlphaLeft P p = H.fingerMoveBetaRight P p' ∧
        H.fingerMoveAlphaRight P p = H.fingerMoveBetaRight P (Sum.inl q) ∧
          H.fingerMoveAlphaLeft P (Sum.inl q) = H.fingerMoveBetaLeft P p' ∧
            H.fingerMoveAlphaRight P (Sum.inl q) = H.fingerMoveBetaLeft P (Sum.inl q) := by
  have h₁ := h.endLabel_eq (.alphaLeft (H.alphaNext.symm q))
  have h₂ := h.endLabel_eq (.betaLeft (H.betaNext.symm q))
  have h₃ := h.endLabel_eq (.betaRight q)
  have h₄ := h.endLabel_eq (.alphaRight q)
  simp only [fingerMoveAlphaLeft_cutPath_inl, fingerMoveAlphaRight_cutPath_inl,
    fingerMoveBetaLeft_cutPath_inl, fingerMoveBetaRight_cutPath_inl,
    h.alphaLeft_symm, h.alphaRight_symm, h.betaLeft_symm, h.betaRight_symm]
  cases hq : σ q <;> simp_all

/-- The arc `C` of the boundary walk describes a cut of the region of the finger. -/
private theorem IsCut.isFingerPath : H.IsFingerPath (cutPath H a b C) where
  alphaLeft_alphaStart_eq_betaRight_betaStart := h.region_eq
  alphaStart_mem_alphaLeftCut := mem_cutPath_alphaLeftCut.2 (Or.inr rfl)
  alphaStart_notMem_alphaRightCut := fun hs =>
    h.alphaRight_notMem (mem_cutPath_alphaRightCut.1 hs)
  betaStart_notMem_betaLeftCut := fun hs => h.betaLeft_notMem (mem_cutPath_betaLeftCut.1 hs)
  betaStart_mem_betaRightCut := mem_cutPath_betaRightCut.2 (Or.inr rfl)
  alphaLeft_eq_of_mem_alphaLeftCut hq := by
    rcases mem_cutPath_alphaLeftCut.1 hq with hq | rfl
    exacts [by simpa using h.region_eq_of_mem hq, rfl]
  alphaRight_eq_of_mem_alphaRightCut hq := by
    simpa using h.region_eq_of_mem (mem_cutPath_alphaRightCut.1 hq)
  betaLeft_eq_of_mem_betaLeftCut hq := by
    simpa using h.region_eq_of_mem (mem_cutPath_betaLeftCut.1 hq)
  betaRight_eq_of_mem_betaRightCut hq := by
    rcases mem_cutPath_betaRightCut.1 hq with hq | rfl
    exacts [by simpa using h.region_eq_of_mem hq, h.region_eq.symm]
  crossingCompatible q := by
    have hq := h.crossing_labels q
    rw [isCrossingCompatible_iff]
    split_ifs at hq
    exacts [Or.inl hq, Or.inr hq]

/-- The signs of the crossings after the finger move: the old signs, and opposite signs at the two
new points. -/
private def newSign (σ : Point → Bool) : Point ⊕ Fin 2 → Bool :=
  Sum.elim σ ![false, true]

omit h [DecidableEq Point] in
@[simp]
private theorem newSign_inl (q : Point) : newSign σ (Sum.inl q) = σ q := rfl

omit h [DecidableEq Point] in
@[simp]
private theorem newSign_inr_zero : newSign σ (Sum.inr 0) = false := rfl

omit h [DecidableEq Point] in
@[simp]
private theorem newSign_inr_one : newSign σ (Sum.inr 1) = true := rfl

private theorem IsCut.isCrossingSign :
    (H.fingerMove h.isFingerPath).IsCrossingSign (newSign σ) := by
  rw [isCrossingSign_iff]
  rintro (q | k)
  · rw [newSign_inl, isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
    simpa only [fingerMove_alphaLeft, fingerMove_alphaRight, fingerMove_betaLeft,
      fingerMove_betaRight, fingerMove_alphaNext, fingerMove_betaNext] using h.crossing_labels q
  · have ha := mem_cutPath_alphaLeftCut (H := H) (b := b) (C := C).2 (Or.inr (rfl : a = a))
    have ha' := mt (mem_cutPath_alphaRightCut (H := H) (a := a) (b := b)).1 h.alphaRight_notMem
    have hb := mem_cutPath_betaRightCut (H := H) (a := a) (C := C).2 (Or.inr (rfl : b = b))
    have hb' := mt (mem_cutPath_betaLeftCut (H := H) (a := a) (b := b)).1 h.betaLeft_notMem
    fin_cases k <;>
      simp [isPositiveCrossing_iff, ha, ha', hb, hb',
        h.region_eq]

variable (a b) in
/-- The first part of an old side along the boundary walk of the new diagram. -/
private def startSide : ArcSide Point → ArcSide (Point ⊕ Fin 2)
  | .alphaLeft p => .alphaLeft (Sum.inl p)
  | .alphaRight p => .alphaRight (if p = a then Sum.inr 1 else Sum.inl p)
  | .betaLeft p => .betaLeft (Sum.inl p)
  | .betaRight p => .betaRight (if p = b then Sum.inr 1 else Sum.inl p)

variable (a b) in
/-- The last part of an old side along the boundary walk of the new diagram. -/
private def endSide : ArcSide Point → ArcSide (Point ⊕ Fin 2)
  | .alphaLeft p => .alphaLeft (if p = a then Sum.inr 1 else Sum.inl p)
  | .alphaRight p => .alphaRight (Sum.inl p)
  | .betaLeft p => .betaLeft (if p = b then Sum.inr 1 else Sum.inl p)
  | .betaRight p => .betaRight (Sum.inl p)

omit h in
private theorem fingerMoveAlphaNext_cutPath_end (p : Point) :
    H.fingerMoveAlphaNext (cutPath H a b C) (if p = a then Sum.inr 1 else Sum.inl p) =
      Sum.inl (H.alphaNext p) := by
  split_ifs with hp
  · subst hp
    exact H.fingerMoveAlphaNext_inr_one (cutPath H p b C)
  · exact H.fingerMoveAlphaNext_inl_of_ne (cutPath H a b C) hp

omit h in
private theorem fingerMoveBetaNext_cutPath_end (p : Point) :
    H.fingerMoveBetaNext (cutPath H a b C) (if p = b then Sum.inr 1 else Sum.inl p) =
      Sum.inl (H.betaNext p) := by
  split_ifs with hp
  · subst hp
    exact H.fingerMoveBetaNext_inr_one (cutPath H a p C)
  · exact H.fingerMoveBetaNext_inl_of_ne (cutPath H a b C) hp

omit h in
private theorem fingerMoveAlphaNext_cutPath_symm (q : Point) :
    (H.fingerMoveAlphaNext (cutPath H a b C)).symm (Sum.inl q) =
      if H.alphaNext.symm q = a then Sum.inr 1 else Sum.inl (H.alphaNext.symm q) := by
  rw [Equiv.symm_apply_eq, fingerMoveAlphaNext_cutPath_end, Equiv.apply_symm_apply]

omit h in
private theorem fingerMoveBetaNext_cutPath_symm (q : Point) :
    (H.fingerMoveBetaNext (cutPath H a b C)).symm (Sum.inl q) =
      if H.betaNext.symm q = b then Sum.inr 1 else Sum.inl (H.betaNext.symm q) := by
  rw [Equiv.symm_apply_eq, fingerMoveBetaNext_cutPath_end, Equiv.apply_symm_apply]

/-- At an old crossing the new boundary walk turns as the old one does. -/
private theorem IsCut.boundaryNext_endSide (s : ArcSide Point) :
    (H.fingerMove h.isFingerPath).boundaryNext (newSign σ) (endSide a b s) =
      startSide a b (H.boundaryNext σ s) := by
  rcases s with p | p | p | p
  · simp only [endSide, boundaryNext_alphaLeft, fingerMove_alphaNext, fingerMove_betaNext,
      fingerMoveAlphaNext_cutPath_end, fingerMoveBetaNext_cutPath_symm, newSign_inl]
    cases σ (H.alphaNext p) <;> rfl
  · simp only [endSide, boundaryNext_alphaRight, fingerMove_betaNext,
      fingerMoveBetaNext_cutPath_symm, newSign_inl]
    cases σ p <;> rfl
  · simp only [endSide, boundaryNext_betaLeft, fingerMove_alphaNext, fingerMove_betaNext,
      fingerMoveBetaNext_cutPath_end, fingerMoveAlphaNext_cutPath_symm, newSign_inl]
    cases σ (H.betaNext p) <;> rfl
  · simp only [endSide, boundaryNext_betaRight, fingerMove_alphaNext,
      fingerMoveAlphaNext_cutPath_symm, newSign_inl]
    cases σ p <;> rfl

/-- Two new sides are related when they lie on the same boundary walk of the new diagram. -/
private def IsCut.Rel (h : H.IsCut σ a b C) (s t : ArcSide (Point ⊕ Fin 2)) : Prop :=
  ((H.fingerMove h.isFingerPath).boundaryNext (newSign σ)).SameCycle s t

omit h in
private theorem IsCut.Rel.of_eq {h : H.IsCut σ a b C} {s t : ArcSide (Point ⊕ Fin 2)}
    (hst : (H.fingerMove h.isFingerPath).boundaryNext (newSign σ) s = t) : h.Rel s t :=
  ⟨1, by simpa using hst⟩

private theorem IsCut.rel_endSide (s : ArcSide Point) :
    h.Rel (endSide a b s) (startSide a b (H.boundaryNext σ s)) :=
  .of_eq (h.boundaryNext_endSide s)

private theorem IsCut.rel_alphaLeft_start :
    h.Rel (.alphaLeft (Sum.inl a)) (.betaRight (Sum.inl b)) := by
  refine .of_eq ?_
  have h₁ := H.fingerMoveAlphaNext_inl_alphaStart (cutPath H a b C)
  have h₂ := H.fingerMoveBetaNext_symm_inr_zero (cutPath H a b C)
  rw [cutPath_alphaStart] at h₁
  rw [cutPath_betaStart] at h₂
  simp [h₁, h₂]

private theorem IsCut.rel_betaRight_inr_one :
    h.Rel (.betaRight (Sum.inr 1)) (.alphaLeft (Sum.inr 1)) :=
  .of_eq (by simp)

private theorem IsCut.rel_alphaLeft_inr_zero :
    h.Rel (.alphaLeft (Sum.inr 0)) (.betaLeft (Sum.inr 1)) :=
  .of_eq (by simp)

private theorem IsCut.rel_betaLeft_start :
    h.Rel (.betaLeft (Sum.inl b)) (.alphaLeft (Sum.inr 0)) := by
  refine .of_eq ?_
  have h₁ := H.fingerMoveBetaNext_inl_betaStart (cutPath H a b C)
  rw [cutPath_betaStart] at h₁
  simp [h₁]

private theorem IsCut.rel_alphaRight_inr_one :
    h.Rel (.alphaRight (Sum.inr 1)) (.betaRight (Sum.inr 0)) :=
  .of_eq (by simp)

private theorem IsCut.rel_betaRight_inr_zero :
    h.Rel (.betaRight (Sum.inr 0)) (.alphaRight (Sum.inl a)) := by
  refine .of_eq ?_
  have h₁ := H.fingerMoveAlphaNext_symm_inr_zero (cutPath H a b C)
  rw [cutPath_alphaStart] at h₁
  simp [h₁]

private theorem IsCut.rel_betaLeft_inr_zero :
    h.Rel (.betaLeft (Sum.inr 0)) (.alphaRight (Sum.inr 0)) :=
  .of_eq (by simp)

/-- The two parts of an old side are on the same new boundary walk, unless the side is one of the
two that bound the region of the finger along the finger. -/
private theorem IsCut.rel_endSide_startSide {s : ArcSide Point} (ha : s ≠ .alphaLeft a)
    (hb : s ≠ .betaRight b) : h.Rel (endSide a b s) (startSide a b s) := by
  rcases s with p | p | p | p
  · have hp : p ≠ a := fun hp => ha (hp ▸ rfl)
    simp only [endSide, startSide, ite_eq_right hp]
    exact .refl _ _
  · by_cases hp : p = a
    · subst hp
      simp only [endSide, startSide, ite_true]
      exact (h.rel_alphaRight_inr_one.trans h.rel_betaRight_inr_zero).symm
    · simp only [endSide, startSide, ite_eq_right hp]
      exact .refl _ _
  · by_cases hp : p = b
    · subst hp
      simp only [endSide, startSide, ite_true]
      exact (h.rel_betaLeft_start.trans h.rel_alphaLeft_inr_zero).symm
    · simp only [endSide, startSide, ite_eq_right hp]
      exact .refl _ _
  · have hp : p ≠ b := fun hp => hb (hp ▸ rfl)
    simp only [endSide, startSide, ite_eq_right hp]
    exact .refl _ _

private theorem IsCut.rel_endSide_alphaLeft :
    h.Rel (endSide a b (.alphaLeft a)) (startSide a b (.betaRight b)) := by
  simp only [endSide, startSide, ite_true]
  exact h.rel_betaRight_inr_one.symm

private theorem IsCut.rel_endSide_betaRight :
    h.Rel (endSide a b (.betaRight b)) (startSide a b (.alphaLeft a)) :=
  h.rel_alphaLeft_start.symm

open scoped Classical in
/-- On the region of the finger, the new boundary walk through an old side is that of the cut-off
piece or that of the rest, according to the cut. -/
private theorem IsCut.rel_startSide_of_sameCycle {s : ArcSide Point}
    (hs : (H.boundaryNext σ).SameCycle (.alphaLeft a) s) :
    h.Rel (startSide a b s)
      (startSide a b (if s ∈ C ∨ s = .alphaLeft a then .alphaLeft a else .betaRight b)) := by
  refine (hs.apply_eq_of_apply_eq (f := fun s => h.Rel (startSide a b s)
    (startSide a b (if s ∈ C ∨ s = .alphaLeft a then .alphaLeft a else .betaRight b)))
    fun t => propext ?_).mp (by simpa using .refl _ _)
  have hne : ArcSide.alphaLeft a ≠ .betaRight b := by simp
  have key : h.Rel (startSide a b (H.boundaryNext σ t)) (endSide a b t) := (h.rel_endSide t).symm
  rw [← if_congr (h.mem_iff t) rfl rfl]
  by_cases ha : t = .alphaLeft a
  · subst ha
    simp only [h.alphaLeft_notMem, hne, or_true, or_false, ite_true, ite_false]
    exact iff_of_true (key.trans h.rel_endSide_alphaLeft) (.refl _ _)
  by_cases hb : t = .betaRight b
  · subst hb
    simp only [h.betaRight_notMem, hne.symm, or_true, or_false, ite_true, ite_false]
    exact iff_of_true (key.trans h.rel_endSide_betaRight) (.refl _ _)
  have ht := key.trans (h.rel_endSide_startSide ha hb)
  simp only [ha, hb, or_false]
  exact ⟨ht.symm.trans, ht.trans⟩

/-- On the other regions the new boundary walks follow the old ones. -/
private theorem IsCut.rel_startSide_of_ne {s t : ArcSide Point}
    (hs : H.sideRegion s ≠ H.alphaLeft a) (hst : (H.boundaryNext σ).SameCycle s t) :
    h.Rel (startSide a b s) (startSide a b t) := by
  have hts : H.sideRegion s = H.sideRegion t :=
    hst.apply_eq_of_apply_eq h.sign.sideRegion_boundaryNext
  refine ((hst.apply_eq_of_apply_eq (f := fun t => H.sideRegion t = H.alphaLeft a ∨
    h.Rel (startSide a b s) (startSide a b t)) fun t => propext ?_).mp
      (Or.inr (.refl _ _))).resolve_left (hts ▸ hs)
  simp only [h.sign.sideRegion_boundaryNext]
  by_cases ht : H.sideRegion t = H.alphaLeft a
  · simp only [ht, true_or]
  rw [or_iff_right ht, or_iff_right ht]
  have ha : t ≠ .alphaLeft a := by
    rintro rfl
    simp at ht
  have hb : t ≠ .betaRight b := by
    rintro rfl
    simp [h.region_eq] at ht
  have key := (h.rel_endSide t).symm.trans (h.rel_endSide_startSide ha hb)
  exact ⟨fun hr => hr.trans key, fun hr => hr.trans key.symm⟩

/-- Old sides whose first parts lie on the same new region are on the same new boundary walk. -/
private theorem IsCut.rel_startSide
    (hc : ∀ s t, H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t)
    {s t : ArcSide Point} (hst : startLabel H a C s = startLabel H a C t) :
    h.Rel (startSide a b s) (startSide a b t) := by
  have hreg {s : ArcSide Point} (hs : s ∈ C ∨ s = .alphaLeft a) :
      H.sideRegion s = H.alphaLeft a := by
    rcases hs with hs | rfl
    exacts [h.region_eq_of_mem hs, H.sideRegion_alphaLeft a]
  have hin {s : ArcSide Point} (hs : H.sideRegion s = H.alphaLeft a) :=
    h.rel_startSide_of_sameCycle (hc (.alphaLeft a) s (by rw [hs, sideRegion_alphaLeft]))
  rw [startLabel, startLabel] at hst
  split_ifs at hst with hs ht ht
  · have h₁ := hin (hreg hs)
    have h₂ := hin (hreg ht)
    rw [ite_eq_left hs] at h₁
    rw [ite_eq_left ht] at h₂
    exact h₁.trans h₂.symm
  · have hst := Sum.inl_injective hst
    by_cases hr : H.sideRegion s = H.alphaLeft a
    · have h₁ := hin hr
      have h₂ := hin (hst ▸ hr)
      rw [ite_eq_right hs] at h₁
      rw [ite_eq_right ht] at h₂
      exact h₁.trans h₂.symm
    · exact h.rel_startSide_of_ne hr (hc s t hst)

/-- Every new side is on the tip, or on the new boundary walk through the first part of an old
side. -/
private theorem IsCut.exists_rel_startSide (s' : ArcSide (Point ⊕ Fin 2)) :
    ((H.fingerMove h.isFingerPath).sideRegion s' = Sum.inr 1 ∧
      h.Rel s' (.alphaRight (Sum.inr 0))) ∨
    ∃ s, h.Rel s' (startSide a b s) ∧
      (H.fingerMove h.isFingerPath).sideRegion s' = startLabel H a C s := by
  have hend (s : ArcSide Point) : ∃ t, h.Rel (endSide a b s) (startSide a b t) ∧
      endLabel H b C s = startLabel H a C t :=
    ⟨_, h.rel_endSide s, h.endLabel_eq s⟩
  have hβ : startLabel H a C (.betaLeft b) = Sum.inl (H.betaLeft b) := by
    simp [startLabel, h.betaLeft_notMem]
  have hα : startLabel H a C (.alphaRight a) = Sum.inl (H.alphaRight a) := by
    simp [startLabel, h.alphaRight_notMem]
  have hR : startLabel H a C (.betaRight b) = Sum.inl (H.betaRight b) := by
    simp [startLabel, h.betaRight_notMem]
  have hα' : startSide a b (.alphaRight a) = .alphaRight (Sum.inr 1) := by simp [startSide]
  have hR' : startSide a b (.betaRight b) = .betaRight (Sum.inr 1) := by simp [startSide]
  rcases s' with (p | k) | (p | k) | (p | k) | (p | k)
  · exact Or.inr ⟨.alphaLeft p, .refl _ _,
      by rw [sideRegion_alphaLeft, fingerMove_alphaLeft, fingerMoveAlphaLeft_cutPath_inl]⟩
  · fin_cases k
    · exact Or.inr ⟨.betaLeft b, h.rel_betaLeft_start.symm, by simp [hβ]⟩
    · exact Or.inr ⟨.betaRight b, hR' ▸ h.rel_betaRight_inr_one.symm, by simp [hR, h.region_eq]⟩
  · obtain ⟨t, ht, hl⟩ := hend (.alphaRight p)
    exact Or.inr ⟨t, ht, by
      rw [sideRegion_alphaRight, fingerMove_alphaRight, fingerMoveAlphaRight_cutPath_inl, hl]⟩
  · fin_cases k
    · exact Or.inl ⟨by simp, .refl _ _⟩
    · exact Or.inr ⟨.alphaRight a, hα' ▸ .refl _ _, by simp [hα]⟩
  · exact Or.inr ⟨.betaLeft p, .refl _ _,
      by rw [sideRegion_betaLeft, fingerMove_betaLeft, fingerMoveBetaLeft_cutPath_inl]⟩
  · fin_cases k
    · exact Or.inl ⟨by simp, h.rel_betaLeft_inr_zero⟩
    · exact Or.inr ⟨.betaLeft b, (h.rel_betaLeft_start.trans h.rel_alphaLeft_inr_zero).symm,
        by simp [hβ]⟩
  · obtain ⟨t, ht, hl⟩ := hend (.betaRight p)
    exact Or.inr ⟨t, ht, by
      rw [sideRegion_betaRight, fingerMove_betaRight, fingerMoveBetaRight_cutPath_inl, hl]⟩
  · fin_cases k
    · exact Or.inr ⟨.alphaRight a, hα' ▸ h.rel_alphaRight_inr_one.symm, by simp [hα]⟩
    · exact Or.inr ⟨.betaRight b, hR' ▸ .refl _ _, by simp [hR]⟩

/-- **The finger move leaves the boundary of every region connected.** -/
private theorem IsCut.hasConnectedRegionBoundaries
    (hc : ∀ s t, H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t) :
    (H.fingerMove h.isFingerPath).HasConnectedRegionBoundaries := by
  refine hasConnectedRegionBoundaries_iff.2 ⟨newSign σ, h.isCrossingSign, fun s' t' hst => ?_⟩
  have htip (s : ArcSide Point) : startLabel H a C s ≠ Sum.inr 1 := by
    rw [startLabel]
    split_ifs <;> simp
  rcases h.exists_rel_startSide s' with ⟨hs, hs'⟩ | ⟨s, hs', hs⟩ <;>
    rcases h.exists_rel_startSide t' with ⟨ht, ht'⟩ | ⟨t, ht', ht⟩
  · exact hs'.trans ht'.symm
  · exact (htip t (ht.symm.trans (hst.symm.trans hs))).elim
  · exact (htip s (hs.symm.trans (hst.trans ht))).elim
  · exact (hs'.trans (h.rel_startSide hc (hs.symm.trans (hst.trans ht)))).trans ht'.symm

end Cut

/-- Two sides on one boundary walk cut it, so that the arc between them describes a cut of their
region. -/
private theorem IsCrossingSign.exists_isCut {σ : Point → Bool} (hσ : H.IsCrossingSign σ)
    {a b : Point} (hab : (H.boundaryNext σ).SameCycle (.betaRight b) (.alphaLeft a))
    (ha : H.alphaRight a ≠ H.alphaLeft a) (hb : H.betaLeft b ≠ H.alphaLeft a) :
    ∃ C, H.IsCut σ a b C := by
  let _ := H.pointFintype
  obtain ⟨C, haC, hbC, hC, hbs⟩ := hab.exists_arc (by simp)
  have hreg {s : ArcSide Point} (hs : (H.boundaryNext σ).SameCycle (.betaRight b) s) :
      H.sideRegion s = H.betaRight b := by
    rw [← hs.apply_eq_of_apply_eq hσ.sideRegion_boundaryNext, sideRegion_betaRight]
  have hR : H.alphaLeft a = H.betaRight b := by simpa using hreg hab
  exact ⟨C, hσ, hR, ha, hb, haC, hbC, fun hs => (hreg (hbs _ hs)).trans hR.symm, hC⟩

/-- **Finger moves exist between two arcs on the same boundary walk.** Let the left side of the
`α`-arc starting at `a` and the right side of the `β`-arc starting at `b` lie on the same boundary
walk, for some signs of the crossings compatible with the labels, and let the regions on the other
sides of these two arcs be other ones. Then the finger of the `α`-arc can be pushed across the
`β`-arc. The other boundary walks are arbitrary, also those of the same region. -/
public theorem IsCrossingSign.exists_isFingerPath [DecidableEq Point] {σ : Point → Bool}
    (hσ : H.IsCrossingSign σ) {a b : Point}
    (hab : (H.boundaryNext σ).SameCycle (.betaRight b) (.alphaLeft a))
    (ha : H.alphaRight a ≠ H.alphaLeft a) (hb : H.betaLeft b ≠ H.alphaLeft a) :
    ∃ P : FingerPath Point, P.alphaStart = a ∧ P.betaStart = b ∧ H.IsFingerPath P := by
  obtain ⟨C, hC⟩ := hσ.exists_isCut hab ha hb
  exact ⟨cutPath H a b C, rfl, rfl, hC.isFingerPath⟩

/-- **Finger moves exist when the boundaries of the regions are connected.** Let the region to the
left of the `α`-arc starting at `a` be the region to the right of the `β`-arc starting at `b`, and
let the regions on the other sides of these two arcs be other ones. If the boundary of every region
is a single closed walk for some signs of the crossings compatible with the labels, then the finger
of the `α`-arc can be pushed across the `β`-arc, and the new diagram has the same property. -/
public theorem HasConnectedRegionBoundaries.exists_isFingerPath [DecidableEq Point]
    (h : H.HasConnectedRegionBoundaries) {a b : Point} (hab : H.alphaLeft a = H.betaRight b)
    (ha : H.alphaRight a ≠ H.alphaLeft a) (hb : H.betaLeft b ≠ H.alphaLeft a) :
    ∃ P : FingerPath Point, P.alphaStart = a ∧ P.betaStart = b ∧
      ∃ hP : H.IsFingerPath P, (H.fingerMove hP).HasConnectedRegionBoundaries := by
  obtain ⟨σ, hσ, hc⟩ := hasConnectedRegionBoundaries_iff.1 h
  obtain ⟨C, hC⟩ := hσ.exists_isCut (hc (.betaRight b) (.alphaLeft a) (by simp [hab])) ha hb
  exact ⟨cutPath H a b C, rfl, rfl, hC.isFingerPath, hC.hasConnectedRegionBoundaries hc⟩

end HeegaardRegionSystem

end TauCeti
