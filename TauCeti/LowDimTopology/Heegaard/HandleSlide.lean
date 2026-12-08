/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Handle slides of a Heegaard diagram

A handle slide of the `α`-curve `α₁` over the `α`-curve `α₂` is specified by an embedded arc `δ`
from `α₁` to `α₂` meeting no other `α`-curve. The slide replaces `α₁` by the band sum `α₁'` of
`α₁` with a parallel copy of `α₂` along `δ`, and keeps `α₂`. This file performs the slide on the
incidence data `TauCeti.HeegaardRegionSystem` (`TauCeti.HeegaardRegionSystem.handleSlide`), when
the interior of `δ` lies in one region `R` and one of the two pieces into which `δ` cuts `R` is
bounded by a single `β`-arc: the situation of the nice handle slides of Ozsváth, Stipsicz and
Szabó, where `R` is a square.

**The data of the slide.** The arc `δ` leaves the `α₁`-arc starting at a point `a`, which has `R`
on its left, and reaches the `α₂`-arc starting at a point `c`, which has `R` on its right, so that
along `R` the two curves are oriented the same way. The region `D` on the other side of the
`α₁`-arc is where the band opens after the slide. The piece of `R` beyond `δ` in the direction of
the two curves is bounded by the rest of the two arcs and by the `β`-arc from `alphaNext a` to
`alphaNext c`, which crosses both curves positively
(`TauCeti.HeegaardRegionSystem.IsHandleSlideArc`). When that `β`-arc runs from `alphaNext c` to
`alphaNext a` instead, the same construction applies to the diagram with the `β`-curves reversed,
`TauCeti.HeegaardRegionSystem.reverseBeta`, in which it crosses both curves positively. When the
curves `α₁` and `α₂` are oriented oppositely along `R`, the orientation of `α₂` alone is reversed
first: that slide is `TauCeti.HeegaardRegionSystem.oppositeHandleSlide`, in
`TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite`.

**The new diagram.** The copy of `α₂` runs alongside `α₂` on the side of `R`, so every
intersection point `q` of `α₂` has a copy `Sum.inr q` on `α₁'` and on the `β`-curve of `q`. The
new `α₁'` runs from `a` along the band to the copy of `c`, backwards along the copy of `α₂` to the
copy of `alphaNext c`, and back along the band to `alphaNext a`
(`TauCeti.HeegaardRegionSystem.handleSlideAlphaNext`). Along a `β`-curve the copy of `q` comes just
before `q` when the crossing at `q` is positive and just after it otherwise
(`TauCeti.HeegaardRegionSystem.handleSlideBetaNext`). The regions are relabelled by
`Region ⊕ {q // α q = α₂}`:

* the thin strip between the `α₂`-arc starting at `q` and its copy is `Sum.inr q`, except that
  the strip along the `α₂`-arc starting at `c` is joined through the band to `D`, which keeps its
  label;
* `δ` cuts `R` into the piece containing the corners of `R` at `a` and at the copy of `c`, which
  keeps the label `Sum.inl R`, and the piece cut off by the `β`-arc, a bigon with corners at
  `alphaNext a` and at the copy of `alphaNext c`, which takes the free label `Sum.inr c`;
* every other region keeps its label.

So, when `R ≠ D`, `D` gains the four corners of the strip along `c` (when `R = D` the common
region gains these four and loses the two corners passed to `Sum.inr c`), and the pieces of `R` are
the two bigons `B_u` and `B_d` of Ozsváth, Stipsicz and Szabó when `R` is a square.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsHandleSlideArc`: the incidence conditions on the arcs `a` and
  `c` that specify a handle slide.
* `TauCeti.HeegaardRegionSystem.handleSlide`: the diagram after the handle slide.
* `TauCeti.HeegaardRegionSystem.handleSlideAlphaNext`,
  `TauCeti.HeegaardRegionSystem.handleSlideBetaNext`: the successors along the new curves.
* `TauCeti.HeegaardRegionSystem.handleSlideAlphaLeft`,
  `TauCeti.HeegaardRegionSystem.handleSlideAlphaRight`,
  `TauCeti.HeegaardRegionSystem.handleSlideBetaLeft`,
  `TauCeti.HeegaardRegionSystem.handleSlideBetaRight`: the regions on the two sides of the new arcs.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and the proof of Theorem 3.8 (the regions after a nice
  handle slide, Figure 9).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section CopySwap

variable (c : Point)

/-- The swap of the old points `p` satisfying `s` on the curve of `c` with their copies. -/
private def copySwapFun (s : Point → Prop) [DecidablePred s] :
    Point ⊕ {q // H.alpha q = H.alpha c} → Point ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim (fun p => if h : H.alpha p = H.alpha c ∧ s p then Sum.inr ⟨p, h.left⟩ else Sum.inl p)
    fun q => if s q then Sum.inl q.val else Sum.inr q

private theorem copySwapFun_involutive (s : Point → Prop) [DecidablePred s] :
    Function.Involutive (H.copySwapFun c s) := by
  rintro (p | q)
  · by_cases h : H.alpha p = H.alpha c ∧ s p
    · simp [copySwapFun, h]
    · simp [copySwapFun, h]
  · by_cases h : s q
    · simp [copySwapFun, h, q.property]
    · simp [copySwapFun, h]

/-- The swap of the old points `p` satisfying `s` on the curve of `c` with their copies, as a
permutation. -/
private def copySwap (s : Point → Prop) [DecidablePred s] :
    Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) :=
  Function.Involutive.toPerm _ (H.copySwapFun_involutive c s)

private theorem copySwap_apply (s : Point → Prop) [DecidablePred s] (x) :
    H.copySwap c s x = H.copySwapFun c s x :=
  (rfl)

variable {c} in
private theorem copySwap_inl_of_mem (s : Point → Prop) [DecidablePred s] {p : Point}
    (hp : H.alpha p = H.alpha c) (hs : s p) :
    H.copySwap c s (Sum.inl p) = Sum.inr ⟨p, hp⟩ := by
  simp [copySwap_apply, copySwapFun, hp, hs]

variable {c} in
private theorem copySwap_inl_of_not_mem (s : Point → Prop) [DecidablePred s] {p : Point}
    (h : ¬(H.alpha p = H.alpha c ∧ s p)) : H.copySwap c s (Sum.inl p) = Sum.inl p := by
  simp [copySwap_apply, copySwapFun, h]

variable {c} in
private theorem copySwap_inr_of_mem (s : Point → Prop) [DecidablePred s]
    {q : {q // H.alpha q = H.alpha c}} (hs : s q) :
    H.copySwap c s (Sum.inr q) = Sum.inl q.val := by
  simp [copySwap_apply, copySwapFun, hs]

variable {c} in
private theorem copySwap_inr_of_not_mem (s : Point → Prop) [DecidablePred s]
    {q : {q // H.alpha q = H.alpha c}} (hs : ¬s q) : H.copySwap c s (Sum.inr q) = Sum.inr q := by
  simp [copySwap_apply, copySwapFun, hs]

end CopySwap

section Construction

variable [DecidableEq Point] (a c : Point)

/-- The region to the right of the `α`-arc starting at `p` after the handle slide along the arcs
starting at `a` and `c`: for `p` on the curve `α₂` of `c` it is the strip between that arc and its
copy, which for `p = c` is joined to the region `D` to the right of the arc starting at `a`; for
other `p` it is the old region. -/
def handleSlideRightRegion (p : Point) : Region ⊕ {q // H.alpha q = H.alpha c} :=
  if h : H.alpha p = H.alpha c then
    if p = c then Sum.inl (H.alphaRight a) else Sum.inr ⟨p, h⟩
  else Sum.inl (H.alphaRight p)

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_alpha_ne {p : Point} (hp : H.alpha p ≠ H.alpha c) :
    H.handleSlideRightRegion a c p = Sum.inl (H.alphaRight p) := by
  simp [handleSlideRightRegion, hp]

@[simp]
theorem handleSlideRightRegion_self :
    H.handleSlideRightRegion a c c = Sum.inl (H.alphaRight a) := by
  simp [handleSlideRightRegion]

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_ne {p : Point} (hp : H.alpha p = H.alpha c) (hpc : p ≠ c) :
    H.handleSlideRightRegion a c p = Sum.inr ⟨p, hp⟩ := by
  simp [handleSlideRightRegion, hp, hpc]

/-- The successor along the `α`-curves after the handle slide: `a` is followed by the copy of `c`,
the copies are traversed backwards along `α₂`, and the copy of `alphaNext c` is followed by
`alphaNext a`. -/
def handleSlideAlphaNext : Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) :=
  Equiv.Perm.sumCongr H.alphaNext
      ((H.alphaNext⁻¹ : Equiv.Perm Point).subtypePerm fun _ => by simp) *
    Equiv.swap (Sum.inl a) (Sum.inr ⟨H.alphaNext c, by simp⟩)

/-- The successor of `a` along `α₁'` is the copy of `c`. -/
@[simp]
theorem handleSlideAlphaNext_inl_self :
    H.handleSlideAlphaNext a c (Sum.inl a) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideAlphaNext]

/-- The successor of the copy of `alphaNext c` along `α₁'` is `alphaNext a`. -/
@[simp]
theorem handleSlideAlphaNext_inr_alphaNext :
    H.handleSlideAlphaNext a c (Sum.inr ⟨H.alphaNext c, by simp⟩) = Sum.inl (H.alphaNext a) := by
  simp [handleSlideAlphaNext]

variable {a c} in
/-- Every other old point is followed by its old successor. -/
@[simp]
theorem handleSlideAlphaNext_inl_of_ne {p : Point} (hp : p ≠ a) :
    H.handleSlideAlphaNext a c (Sum.inl p) = Sum.inl (H.alphaNext p) := by
  simp [handleSlideAlphaNext, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hp)]

variable {a c} in
/-- Every other copy is followed by the copy of the old predecessor along `α₂`. -/
@[simp]
theorem handleSlideAlphaNext_inr_of_ne {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ H.alphaNext c) :
    H.handleSlideAlphaNext a c (Sum.inr q) =
      Sum.inr ⟨H.alphaNext.symm q, by simp [q.property]⟩ := by
  have hq' : q ≠ ⟨H.alphaNext c, by simp⟩ := fun h => hq (by rw [h])
  simp [handleSlideAlphaNext, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
    (Sum.inr_injective.ne hq')]

/-- The predecessor of the copy of `c` along `α₁'` is `a`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_self :
    (H.handleSlideAlphaNext a c).symm (Sum.inr ⟨c, rfl⟩) = Sum.inl a := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_self]

/-- The predecessor of `alphaNext a` along `α₁'` is the copy of `alphaNext c`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_alphaNext :
    (H.handleSlideAlphaNext a c).symm (Sum.inl (H.alphaNext a)) =
      Sum.inr ⟨H.alphaNext c, by simp⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_alphaNext]

variable {a c} in
/-- Every other old point has its old predecessor. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_of_ne {p : Point} (hp : p ≠ H.alphaNext a) :
    (H.handleSlideAlphaNext a c).symm (Sum.inl p) = Sum.inl (H.alphaNext.symm p) := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_of_ne, Equiv.apply_symm_apply]
  rintro rfl
  simp at hp

variable {a c} in
/-- Every other copy has as predecessor the copy of its old successor along `α₂`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_of_ne {q : {q // H.alpha q = H.alpha c}} (hq : q.val ≠ c) :
    (H.handleSlideAlphaNext a c).symm (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simp [q.property]⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_of_ne]
  · simp
  · simpa using hq

/-- The successor along `α₁'` stays on the curves: the copies lie on `α₁'`. -/
theorem sumElim_handleSlideAlphaNext (x : Point ⊕ {q // H.alpha q = H.alpha c}) :
    Sum.elim H.alpha (fun _ => H.alpha a) (H.handleSlideAlphaNext a c x) =
      Sum.elim H.alpha (fun _ => H.alpha a) x := by
  rcases x with p | q
  · by_cases hp : p = a
    · subst hp
      simp
    · simp [hp]
  · by_cases hq : q.val = H.alphaNext c
    · obtain ⟨q, hq'⟩ := q
      subst hq
      simp
    · simp [hq]

end Construction

section Beta

variable (c : Point)

open scoped Classical in
/-- The successor along the `β`-curves after the handle slide: the copy of a point `q` of `α₂`
comes just before `q` when the crossing at `q` is positive and just after it otherwise. -/
noncomputable def handleSlideBetaNext : Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) :=
  H.copySwap c H.IsPositiveCrossing * Equiv.Perm.sumCongr H.betaNext 1 *
    H.copySwap c fun p => ¬H.IsPositiveCrossing p

variable {c}

/-- At a negative crossing on `α₂`, the copy follows the old point along the `β`-curve. -/
@[simp]
theorem handleSlideBetaNext_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inr ⟨p, hp⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_mem _ hp hn, Equiv.Perm.sumCongr_apply, Sum.map_inr,
    Equiv.Perm.one_apply]
  exact H.copySwap_inr_of_not_mem _ (q := ⟨p, hp⟩) hn

/-- At a positive crossing on `α₂`, the copy is followed by the old point along the `β`-curve. -/
@[simp]
theorem handleSlideBetaNext_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) : H.handleSlideBetaNext c (Sum.inr q) = Sum.inl q.val := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [H.copySwap_inr_of_not_mem _ (not_not.mpr hq)]
  rw [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply]
  exact H.copySwap_inr_of_mem _ hq

/-- Away from the negative crossings on `α₂`, an old point is followed along its `β`-curve by the
copy of its old successor when that successor is a positive crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext p) = H.alpha c) (hτp : H.IsPositiveCrossing (H.betaNext p)) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inr ⟨H.betaNext p, hτ⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_not_mem _ hp, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  exact H.copySwap_inl_of_mem _ hτ hτp

/-- Away from the negative crossings on `α₂`, an old point is followed along its `β`-curve by its
old successor unless that successor is a positive crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext p) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext p))) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inl (H.betaNext p) := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_not_mem _ hp, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  exact H.copySwap_inl_of_not_mem _ hτ

/-- At a negative crossing on `α₂`, the copy is followed along the `β`-curve by the copy of the old
successor when that successor is a positive crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inr {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) (hτ : H.alpha (H.betaNext q) = H.alpha c)
    (hτp : H.IsPositiveCrossing (H.betaNext q)) :
    H.handleSlideBetaNext c (Sum.inr q) = Sum.inr ⟨H.betaNext q, hτ⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [H.copySwap_inr_of_mem (fun p => ¬H.IsPositiveCrossing p) hq, Equiv.Perm.sumCongr_apply,
    Sum.map_inl]
  exact H.copySwap_inl_of_mem _ hτ hτp

/-- At a negative crossing on `α₂`, the copy is followed along the `β`-curve by the old successor
unless that successor is a positive crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inl
    {q : {q // H.alpha q = H.alpha c}} (hq : ¬H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext q) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext q))) :
    H.handleSlideBetaNext c (Sum.inr q) = Sum.inl (H.betaNext q) := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [H.copySwap_inr_of_mem (fun p => ¬H.IsPositiveCrossing p) hq, Equiv.Perm.sumCongr_apply,
    Sum.map_inl]
  exact H.copySwap_inl_of_not_mem _ hτ

/-- At a positive crossing on `α₂`, the copy precedes the old point along the `β`-curve. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_of_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hpos : H.IsPositiveCrossing p) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inr ⟨p, hp⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideBetaNext_inr_of_isPositiveCrossing _ hpos]

/-- At a negative crossing on `α₂`, the old point precedes the copy along the `β`-curve. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing
    {q : {q // H.alpha q = H.alpha c}} (hq : ¬H.IsPositiveCrossing q) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inl q.val := by
  rw [Equiv.symm_apply_eq, handleSlideBetaNext_inl_of_not_isPositiveCrossing _ q.property hq]

/-- The predecessor along its `β`-curve of an old point other than a positive crossing on `α₂` is
the copy of its old predecessor when that is a negative crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext.symm p) = H.alpha c)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm p)) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inr ⟨H.betaNext.symm p, hτ⟩ := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inr_eq_inl hτn]
  · simp
  · simpa using hp

/-- The predecessor along its `β`-curve of an old point other than a positive crossing on `α₂` is
its old predecessor unless that is a negative crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext.symm p) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm p))) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inl (H.betaNext.symm p) := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inl_eq_inl hτ]
  · simp
  · simpa using hp

/-- The predecessor along its `β`-curve of the copy of a positive crossing on `α₂` is the copy of
the old predecessor when that is a negative crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inr
    {q : {q // H.alpha q = H.alpha c}} (hq : H.IsPositiveCrossing q)
    (hτ : H.alpha (H.betaNext.symm q) = H.alpha c)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm q)) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inr ⟨H.betaNext.symm q, hτ⟩ := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inr_eq_inr
    (q := ⟨H.betaNext.symm q, hτ⟩) hτn (by simpa using q.property) (by simpa using hq)]
  simp

/-- The predecessor along its `β`-curve of the copy of a positive crossing on `α₂` is the old
predecessor unless that is a negative crossing on `α₂`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inl
    {q : {q // H.alpha q = H.alpha c}} (hq : H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext.symm q) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm q))) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inl (H.betaNext.symm q) := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inl_eq_inr hτ
    (by simpa using q.property) (by simpa using hq)]
  simp

/-- The copies lie on the `β`-curves of their points. -/
theorem sumElim_handleSlideBetaNext (x : Point ⊕ {q // H.alpha q = H.alpha c}) :
    Sum.elim H.beta (H.beta ∘ Subtype.val) (H.handleSlideBetaNext c x) =
      Sum.elim H.beta (H.beta ∘ Subtype.val) x := by
  rcases x with p | q
  · by_cases hp : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
    · rw [H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hp.1 hp.2]
      rfl
    by_cases hτ : H.alpha (H.betaNext p) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext p)
    · rw [H.handleSlideBetaNext_inl_eq_inr hp hτ.1 hτ.2]
      exact H.beta_betaNext p
    · rw [H.handleSlideBetaNext_inl_eq_inl hp hτ]
      exact H.beta_betaNext p
  · by_cases hq : H.IsPositiveCrossing q
    · rw [H.handleSlideBetaNext_inr_of_isPositiveCrossing hq]
      rfl
    by_cases hτ : H.alpha (H.betaNext q) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext q)
    · rw [H.handleSlideBetaNext_inr_eq_inr hq hτ.1 hτ.2]
      exact H.beta_betaNext q
    · rw [H.handleSlideBetaNext_inr_eq_inl hq hτ]
      exact H.beta_betaNext q

/-- The copy of a positive crossing on `α₂` lies on the cycle of the old point. -/
private theorem sameCycle_handleSlideBetaNext_inr_inl {q : Point} (hq : H.alpha q = H.alpha c)
    (hpos : H.IsPositiveCrossing q) :
    (H.handleSlideBetaNext c).SameCycle (Sum.inr ⟨q, hq⟩) (Sum.inl q) := by
  have h := H.handleSlideBetaNext_inr_of_isPositiveCrossing (q := ⟨q, hq⟩) hpos
  exact ⟨1, by simpa using h⟩

/-- Along a `β`-curve, the step from `p` to its old successor stays on one new cycle. -/
private theorem sameCycle_handleSlideBetaNext_inl_betaNext (p : Point) :
    (H.handleSlideBetaNext c).SameCycle (Sum.inl p) (Sum.inl (H.betaNext p)) := by
  have hstep (y) : (H.handleSlideBetaNext c).SameCycle y (H.handleSlideBetaNext c y) := ⟨1, by simp⟩
  -- From an old point or a copy whose next old point is `betaNext p`.
  have hlast (y) (hy : H.handleSlideBetaNext c y = Sum.inl (H.betaNext p) ∨
      ∃ h : H.alpha (H.betaNext p) = H.alpha c, H.IsPositiveCrossing (H.betaNext p) ∧
        H.handleSlideBetaNext c y = Sum.inr ⟨H.betaNext p, h⟩) :
      (H.handleSlideBetaNext c).SameCycle y (Sum.inl (H.betaNext p)) := by
    rcases hy with hy | ⟨h, hpos, hy⟩
    · exact hy ▸ hstep y
    · exact (hy ▸ hstep y).trans (H.sameCycle_handleSlideBetaNext_inr_inl h hpos)
  by_cases hp : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
  · have h₁ := H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hp.1 hp.2
    refine (h₁ ▸ hstep (Sum.inl p)).trans (hlast _ ?_)
    by_cases hτ : H.alpha (H.betaNext p) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext p)
    · exact Or.inr ⟨hτ.1, hτ.2, H.handleSlideBetaNext_inr_eq_inr
        (q := ⟨p, hp.1⟩) hp.2 hτ.1 hτ.2⟩
    · exact Or.inl (H.handleSlideBetaNext_inr_eq_inl
        (q := ⟨p, hp.1⟩) hp.2 hτ)
  · refine hlast _ ?_
    by_cases hτ : H.alpha (H.betaNext p) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext p)
    · exact Or.inr ⟨hτ.1, hτ.2, H.handleSlideBetaNext_inl_eq_inr hp
        hτ.1 hτ.2⟩
    · exact Or.inl (H.handleSlideBetaNext_inl_eq_inl hp hτ)

/-- The successor along the `β`-curves after the handle slide is one cycle on every new
`β`-curve. -/
theorem handleSlideBetaNext_isCycleOn (j : Fin n) :
    (H.handleSlideBetaNext c).IsCycleOn
      {x | Sum.elim H.beta (H.beta ∘ Subtype.val) x = j} := by
  refine Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply (e := Sum.inl) (f := H.beta)
    H.betaNext_isCycleOn (H.sumElim_handleSlideBetaNext (c := c)) (fun _ => rfl)
    (H.sameCycle_handleSlideBetaNext_inl_betaNext (c := c)) ?_ j
  rintro (p | ⟨q, hq⟩)
  · exact ⟨p, Equiv.Perm.SameCycle.refl _ _⟩
  · by_cases hpos : H.IsPositiveCrossing q
    · exact ⟨q, (H.sameCycle_handleSlideBetaNext_inr_inl hq hpos).symm⟩
    · refine ⟨q, ⟨1, ?_⟩⟩
      simpa using H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hq hpos

end Beta

section Arc

variable (a c : Point)

/-- **A handle slide arc.** The arc `δ` leaves the `α`-arc starting at `a` on its left, into the
region `R`, and reaches the `α`-arc starting at `c`, on another `α`-curve `α₂`, which has `R` on its
right. The piece of `R` beyond `δ`, in the direction of the two curves, is bounded by the rest of
these two arcs and by the `β`-arc from `alphaNext a` to `alphaNext c`, which crosses both curves
positively. -/
@[mk_iff]
structure IsHandleSlideArc : Prop where
  /-- The arc joins two different `α`-curves. -/
  alpha_ne : H.alpha a ≠ H.alpha c
  /-- The region `R` to the left of the `α`-arc starting at `a` is to the right of the `α`-arc
  starting at `c`. -/
  alphaRight_eq_alphaLeft : H.alphaRight c = H.alphaLeft a
  /-- The `β`-arc bounding the piece of `R` beyond the arc crosses `α₁` positively. -/
  isPositiveCrossing_start : H.IsPositiveCrossing (H.alphaNext a)
  /-- That `β`-arc runs from the end of the `α`-arc starting at `a` to the end of the `α`-arc
  starting at `c`. -/
  betaNext_alphaNext : H.betaNext (H.alphaNext a) = H.alphaNext c
  /-- That `β`-arc crosses `α₂` positively. -/
  isPositiveCrossing_end : H.IsPositiveCrossing (H.alphaNext c)

namespace IsHandleSlideArc

variable {H} {a c} (h : H.IsHandleSlideArc a c)
include h

/-- The end of the `α`-arc starting at `a` is not on `α₂`. -/
theorem alpha_alphaNext_ne : H.alpha (H.alphaNext a) ≠ H.alpha c := by
  simpa using h.alpha_ne

/-- A point of `α₂` is not the end of the `α`-arc starting at `a`. -/
theorem ne_alphaNext {p : Point} (hp : H.alpha p = H.alpha c) :
    p ≠ H.alphaNext a := by
  rintro rfl
  exact h.alpha_alphaNext_ne hp

/-- The `β`-arc starting at the end of the `α`-arc starting at `a` is the one ending at the end of
the `α`-arc starting at `c`. -/
theorem betaNext_symm_eq_iff {p : Point} :
    H.betaNext.symm p = H.alphaNext a ↔ p = H.alphaNext c := by
  rw [Equiv.symm_apply_eq, h.betaNext_alphaNext, eq_comm]

end IsHandleSlideArc

end Arc

section Construction

variable [DecidableEq Point] (a c : Point)

/-- The successor along the `α`-curves after the handle slide is one cycle on every new
`α`-curve: the band joins the cycle of `α₁` to the cycle of the copies of `α₂`. -/
theorem handleSlideAlphaNext_isCycleOn (i : Fin n) :
    (H.handleSlideAlphaNext a c).IsCycleOn
      {x | Sum.elim H.alpha (fun _ => H.alpha a) x = i} := by
  have := H.pointFintype
  set ρ : Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) := Equiv.Perm.sumCongr H.alphaNext
      ((H.alphaNext⁻¹ : Equiv.Perm Point).subtypePerm fun _ => by simp) with hρ
  -- The slide merges the cycle of `alphaNext a` with the cycle of the copies.
  have hswap : H.handleSlideAlphaNext a c =
      Equiv.swap (Sum.inl (H.alphaNext a))
        (Sum.inr ⟨c, rfl⟩ : Point ⊕ {q // H.alpha q = H.alpha c}) * ρ := by
    rw [handleSlideAlphaNext, Equiv.mul_swap_eq_swap_mul]
    simp [hρ]
  have hab : (Equiv.swap (Sum.inl (H.alphaNext a))
      (Sum.inr ⟨c, rfl⟩ : Point ⊕ {q // H.alpha q = H.alpha c}) * ρ).SameCycle
      (Sum.inl (H.alphaNext a)) (Sum.inr ⟨c, rfl⟩) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ρ.injective.mem_periodicPts _) (Equiv.Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
  have hρα {x y} (hxy : ρ.SameCycle x y) : (H.handleSlideAlphaNext a c).SameCycle x y := by
    rw [hswap]
    exact hab.swap_mul_of_sameCycle hxy
  have hcopy (q q' : {q // H.alpha q = H.alpha c}) : ρ.SameCycle (Sum.inr q) (Sum.inr q') := by
    rw [hρ, Equiv.Perm.sameCycle_sumCongr_inr, Equiv.Perm.sameCycle_subtypePerm,
      Equiv.Perm.sameCycle_inv]
    exact (H.alphaNext_isCycleOn _).2 q.property q'.property
  have hold {p p'} (hpp' : H.alpha p = H.alpha p') : ρ.SameCycle (Sum.inl p) (Sum.inl p') := by
    rw [hρ, Equiv.Perm.sameCycle_sumCongr_inl]
    exact (H.alphaNext_isCycleOn (H.alpha p)).2 rfl hpp'.symm
  have hmix (p q) (hp : H.alpha p = H.alpha a) :
      (H.handleSlideAlphaNext a c).SameCycle (Sum.inl p) (Sum.inr q) := by
    have h₁ := hρα (hold (p' := H.alphaNext a) (by simpa using hp))
    rw [hswap] at h₁ ⊢
    exact (h₁.trans hab).trans (hab.swap_mul_of_sameCycle (hcopy _ _))
  refine ⟨(H.handleSlideAlphaNext a c).bijOn fun x => by
    simp only [Set.mem_ofPred_eq, sumElim_handleSlideAlphaNext], ?_⟩
  rintro (p | q) hx (p' | q') hy <;> simp only [Set.mem_ofPred_eq, Sum.elim_inl,
    Sum.elim_inr] at hx hy
  · exact hρα (hold (hx.trans hy.symm))
  · exact hmix p q' (hx.trans hy.symm)
  · exact (hmix p' q (hy.trans hx.symm)).symm
  · exact hρα (hcopy q q')

/-- The regions to the left of the `α`-arcs after the handle slide: the old regions along the old
arcs, the region to the right of the parallel `α₂`-arc along the copy of an arc of `α₂`, and the
bigon `Sum.inr c` cut off from `R` along the arc of `α₁'` from the copy of `alphaNext c` to
`alphaNext a`. -/
def handleSlideAlphaLeft : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim (fun p => Sum.inl (H.alphaLeft p)) fun q =>
    if q.val = H.alphaNext c then Sum.inr ⟨c, rfl⟩
    else Sum.inl (H.alphaRight (H.alphaNext.symm q))

/-- The regions to the right of the `α`-arcs after the handle slide: the strips along the arcs of
`α₂` and along their copies, and the old regions along the other old arcs. -/
def handleSlideAlphaRight : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim (H.handleSlideRightRegion a c) fun q => H.handleSlideRightRegion a c (H.alphaNext.symm q)

open scoped Classical in
/-- The regions to the left of the `β`-arcs after the handle slide. The `β`-arc between a point of
`α₂` and its copy runs through the strips on the two sides of the point. Every other `β`-arc is
part of an old `β`-arc and has its old regions on its two sides, except that the bigon
`Sum.inr c` replaces `R` along the `β`-arc starting at `alphaNext a`. -/
noncomputable def handleSlideBetaLeft : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim
    (fun p => if H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p then H.handleSlideRightRegion a c p
      else if p = H.alphaNext a then Sum.inr ⟨c, rfl⟩ else Sum.inl (H.betaLeft p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c (H.alphaNext.symm q)
      else Sum.inl (H.betaLeft q)

open scoped Classical in
/-- The regions to the right of the `β`-arcs after the handle slide: the strips along the `β`-arc
between a point of `α₂` and its copy, and the old region along every other `β`-arc. -/
noncomputable def handleSlideBetaRight : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim
    (fun p => if H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p then
        H.handleSlideRightRegion a c (H.alphaNext.symm p)
      else Sum.inl (H.betaRight p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c q
      else Sum.inl (H.betaRight q)

@[simp]
theorem handleSlideAlphaLeft_inl (p : Point) :
    H.handleSlideAlphaLeft c (Sum.inl p) = Sum.inl (H.alphaLeft p) :=
  (rfl)

/-- The bigon cut off from `R` lies to the left of the arc of `α₁'` from the copy of
`alphaNext c`. -/
@[simp]
theorem handleSlideAlphaLeft_inr_alphaNext :
    H.handleSlideAlphaLeft c (Sum.inr ⟨H.alphaNext c, by simp⟩) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideAlphaLeft]

variable {c} in
@[simp]
theorem handleSlideAlphaLeft_inr_of_ne {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ H.alphaNext c) :
    H.handleSlideAlphaLeft c (Sum.inr q) = Sum.inl (H.alphaRight (H.alphaNext.symm q)) := by
  simp [handleSlideAlphaLeft, hq]

@[simp]
theorem handleSlideAlphaRight_inl (p : Point) :
    H.handleSlideAlphaRight a c (Sum.inl p) = H.handleSlideRightRegion a c p :=
  (rfl)

@[simp]
theorem handleSlideAlphaRight_inr (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaRight a c (Sum.inr q) =
      H.handleSlideRightRegion a c (H.alphaNext.symm q) :=
  (rfl)

variable {a c}

@[simp]
theorem handleSlideBetaLeft_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaLeft a c (Sum.inl p) = H.handleSlideRightRegion a c p := by
  simp [handleSlideBetaLeft, hp, hn]

@[simp]
theorem handleSlideBetaLeft_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p)) (hpa : p ≠ H.alphaNext a) :
    H.handleSlideBetaLeft a c (Sum.inl p) = Sum.inl (H.betaLeft p) := by
  classical
  simp only [handleSlideBetaLeft, Sum.elim_inl, hp, hpa, ↓reduceIte]

/-- The bigon cut off from `R` lies to the left of the `β`-arc starting at `alphaNext a`. -/
@[simp]
theorem handleSlideBetaLeft_inl_alphaNext (ha : H.alpha a ≠ H.alpha c) :
    H.handleSlideBetaLeft a c (Sum.inl (H.alphaNext a)) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideBetaLeft, ha]

@[simp]
theorem handleSlideBetaLeft_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (Sum.inr q) = H.handleSlideRightRegion a c (H.alphaNext.symm q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaLeft_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (Sum.inr q) = Sum.inl (H.betaLeft q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaRight_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaRight a c (Sum.inl p) = H.handleSlideRightRegion a c (H.alphaNext.symm p) := by
  simp [handleSlideBetaRight, hp, hn]

@[simp]
theorem handleSlideBetaRight_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p)) :
    H.handleSlideBetaRight a c (Sum.inl p) = Sum.inl (H.betaRight p) := by
  classical
  simp only [handleSlideBetaRight, Sum.elim_inl, hp, ↓reduceIte]

@[simp]
theorem handleSlideBetaRight_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (Sum.inr q) = H.handleSlideRightRegion a c q := by
  simp [handleSlideBetaRight, hq]

@[simp]
theorem handleSlideBetaRight_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (Sum.inr q) = Sum.inl (H.betaRight q) := by
  simp [handleSlideBetaRight, hq]

section Labels

variable {H} (h : H.IsHandleSlideArc a c)
include h

/-- The labels on the two sides of the `β`-arc starting at `y`, when `y` is an old point `u` other
than a negative crossing on `α₂`, or the copy of a negative crossing `u` on `α₂`: the old labels of
the `β`-arc starting at `u`, except along the `β`-arc starting at `alphaNext a`. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels
    {y : Point ⊕ {q // H.alpha q = H.alpha c}} {u : Point}
    (hy : (∃ hu : H.alpha u = H.alpha c, ¬H.IsPositiveCrossing u ∧ y = Sum.inr ⟨u, hu⟩) ∨
      (¬(H.alpha u = H.alpha c ∧ ¬H.IsPositiveCrossing u) ∧ y = Sum.inl u)) :
    H.handleSlideBetaLeft a c y =
        (if u = H.alphaNext a then Sum.inr ⟨c, rfl⟩ else Sum.inl (H.betaLeft u)) ∧
      H.handleSlideBetaRight a c y = Sum.inl (H.betaRight u) := by
  rcases hy with ⟨hu, hn, rfl⟩ | ⟨hu, rfl⟩
  · rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hn,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hn]
    simp [h.ne_alphaNext hu]
  · refine ⟨?_, H.handleSlideBetaRight_inl hu⟩
    by_cases hua : u = H.alphaNext a
    · subst hua
      simp [handleSlideBetaLeft_inl_alphaNext _ h.alpha_ne]
    · simp [hua, H.handleSlideBetaLeft_inl hu hua]

/-- The labels on the two sides of the `β`-arc ending at an old point other than a positive
crossing on `α₂` after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p)) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext c).symm (Sum.inl p)) =
        (if p = H.alphaNext c then Sum.inr ⟨c, rfl⟩
          else Sum.inl (H.betaLeft (H.betaNext.symm p))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext c).symm (Sum.inl p)) =
        Sum.inl (H.betaRight (H.betaNext.symm p)) := by
  simp_rw [← h.betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm p) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm p)
  · exact Or.inl ⟨hu.1, hu.2,
      H.handleSlideBetaNext_symm_inl_eq_inr hp hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inl_eq_inl
      hp hu⟩

/-- The labels on the two sides of the `β`-arc ending at the copy of a positive crossing on `α₂`
after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inr {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext c).symm (Sum.inr q)) =
        (if q.val = H.alphaNext c then Sum.inr ⟨c, rfl⟩
          else Sum.inl (H.betaLeft (H.betaNext.symm q))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext c).symm (Sum.inr q)) =
        Sum.inl (H.betaRight (H.betaNext.symm q)) := by
  simp_rw [← h.betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm q) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm q)
  · exact Or.inl ⟨hu.1, hu.2,
      H.handleSlideBetaNext_symm_inr_eq_inr hq hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inr_eq_inl
      hq hu⟩

/-- The regions meet consistently at a point of `α₂` after the slide: its corners on the side of
the copy are strips. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl_of_alpha_eq {p : Point}
    (hpC : H.alpha p = H.alpha c) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inl p) (Sum.inl p) := by
  rw [isCrossingCompatible_iff]
  have hpa := h.ne_alphaNext hpC
  rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
    handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl, handleSlideAlphaRight_inl]
  by_cases hpos : H.IsPositiveCrossing p
  · left
    rw [H.handleSlideBetaNext_symm_inl_of_isPositiveCrossing hpC hpos,
      H.handleSlideBetaLeft_inl (fun h' => h'.2 hpos) hpa,
      H.handleSlideBetaRight_inl (fun h' => h'.2 hpos),
      H.handleSlideBetaLeft_inr_of_isPositiveCrossing (q := ⟨p, hpC⟩) hpos,
      H.handleSlideBetaRight_inr_of_isPositiveCrossing (q := ⟨p, hpC⟩) hpos]
    obtain ⟨h₁, -, h₃, -⟩ := H.isPositiveCrossing_iff.1 hpos
    exact ⟨by rw [h₁], rfl, by rw [h₃], rfl⟩
  · right
    obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inl (p := p) fun h' => hpos h'.2
    have hpc : p ≠ H.alphaNext c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    rw [hl, hr, H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hpC hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hpC hpos]
    obtain ⟨h₁, -, h₃, -⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible p)).resolve_left
      fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    simp only [hpc, ↓reduceIte, h₁, h₃, and_self]

/-- The regions meet consistently at every old point after the slide. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl (p : Point) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inl p) (Sum.inl p) := by
  by_cases hpC : H.alpha p = H.alpha c
  · exact h.isCrossingCompatible_inl_of_alpha_eq hpC
  rw [isCrossingCompatible_iff]
  have hpC' : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpC'' : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpc : p ≠ H.alphaNext c := fun e => hpC (by simp [e])
  obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inl hpC'
  rw [hl, hr, H.handleSlideBetaRight_inl hpC'']
  simp only [hpc, ↓reduceIte]
  by_cases hpa : p = H.alphaNext a
  · -- The corner of `R` at `alphaNext a` now belongs to the bigon cut off from `R`.
    subst hpa
    left
    rw [handleSlideAlphaNext_symm_inl_alphaNext, handleSlideAlphaLeft_inr_alphaNext,
      handleSlideAlphaRight_inr, handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl,
      handleSlideBetaLeft_inl_alphaNext _ h.alpha_ne, H.handleSlideRightRegion_of_alpha_ne hpC]
    obtain ⟨-, h₂, h₃, h₄⟩ := H.isPositiveCrossing_iff.1 h.isPositiveCrossing_start
    rw [Equiv.symm_apply_apply] at h₂
    simp only [Equiv.symm_apply_apply, handleSlideRightRegion_self, h₂, h₃, h₄, and_self]
  · -- Any other old point keeps its corners.
    rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
      handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl, handleSlideAlphaRight_inl,
      H.handleSlideBetaLeft_inl hpC'' hpa, H.handleSlideRightRegion_of_alpha_ne hpC,
      H.handleSlideRightRegion_of_alpha_ne (by simpa using hpC)]
    simpa only [Sum.inl.injEq] using isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-- The region to the left of the arc of `α₁'` ending at the copy of a point `q` of `α₂` is the
old region to the right of the `α₂`-arc starting at `q`. -/
theorem IsHandleSlideArc.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaLeft c ((H.handleSlideAlphaNext a c).symm (Sum.inr q)) =
      Sum.inl (H.alphaRight q) := by
  obtain ⟨q, hq⟩ := q
  by_cases hqc : q = c
  · subst q
    rw [handleSlideAlphaNext_symm_inr_self, handleSlideAlphaLeft_inl, h.alphaRight_eq_alphaLeft]
  · have hσ : H.alphaNext q ≠ H.alphaNext c := fun e => hqc (H.alphaNext.injective e)
    rw [H.handleSlideAlphaNext_symm_inr_of_ne (q := ⟨q, hq⟩) hqc,
      H.handleSlideAlphaLeft_inr_of_ne hσ, Equiv.symm_apply_apply]

/-- The region to the right of the arc of `α₁'` ending at the copy of a point `q` of `α₂` is the
strip along the `α₂`-arc starting at `q`. -/
theorem IsHandleSlideArc.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaRight a c ((H.handleSlideAlphaNext a c).symm (Sum.inr q)) =
      H.handleSlideRightRegion a c q := by
  obtain ⟨q, hq⟩ := q
  by_cases hqc : q = c
  · subst q
    rw [handleSlideAlphaNext_symm_inr_self, handleSlideAlphaRight_inl,
      H.handleSlideRightRegion_of_alpha_ne h.alpha_ne, handleSlideRightRegion_self]
  · rw [H.handleSlideAlphaNext_symm_inr_of_ne (q := ⟨q, hq⟩) hqc, handleSlideAlphaRight_inr,
      Equiv.symm_apply_apply]

/-- The regions meet consistently at every copy after the slide. The copy runs against `α₂`, so a
positive crossing of `α₂` gives a negative crossing of `α₁'` and conversely. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inr (q : {q // H.alpha q = H.alpha c}) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inr q) (Sum.inr q) := by
  rw [isCrossingCompatible_iff, h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]
  obtain ⟨q, hqC⟩ := q
  by_cases hpos : H.IsPositiveCrossing q
  · right
    obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inr (q := ⟨q, hqC⟩) hpos
    rw [hl, hr, H.handleSlideBetaLeft_inr_of_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaRight_inr_of_isPositiveCrossing (q := ⟨q, hqC⟩) hpos]
    obtain ⟨-, h₂, -, h₄⟩ := H.isPositiveCrossing_iff.1 hpos
    refine ⟨by rw [h₄], rfl, ?_, rfl⟩
    by_cases hqσ : q = H.alphaNext c
    · subst hqσ
      simp only [↓reduceIte]
      exact H.handleSlideAlphaLeft_inr_alphaNext c
    · rw [H.handleSlideAlphaLeft_inr_of_ne (q := ⟨q, hqC⟩) hqσ, h₂]
      simp [hqσ]
  · left
    have hqσ : q ≠ H.alphaNext c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    obtain ⟨-, h₂, -, h₄⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
      fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    rw [H.handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hqC hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hqC hpos,
      H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideAlphaLeft_inr_of_ne (q := ⟨q, hqC⟩) hqσ, h₂, h₄]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every region of the new diagram lies on a side of an arc: the old regions where they did
before, or where their old side has moved, the strips along the arcs of `α₂` and the bigon cut off
from `R` along the arc of `α₁'` from the copy of `alphaNext c`. -/
private theorem IsHandleSlideArc.exists_handleSlide_label_eq
    (r : Region ⊕ {q // H.alpha q = H.alpha c}) :
    ∃ x, H.handleSlideAlphaLeft c x = r ∨ H.handleSlideAlphaRight a c x = r ∨
      H.handleSlideBetaLeft a c x = r ∨ H.handleSlideBetaRight a c x = r := by
  rcases r with r | ⟨q, hq⟩
  · rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | ⟨hE, -⟩
    · exact ⟨Sum.inl p, Or.inl (by rw [handleSlideAlphaLeft_inl, hp])⟩
    · by_cases hpC : H.alpha p = H.alpha c
      · by_cases hpc : p = c
        · subst hpc
          refine ⟨Sum.inl a, Or.inl ?_⟩
          rw [handleSlideAlphaLeft_inl, ← h.alphaRight_eq_alphaLeft, hp]
        · refine ⟨Sum.inr ⟨H.alphaNext p, by simpa using hpC⟩, Or.inl ?_⟩
          rw [H.handleSlideAlphaLeft_inr_of_ne (by simpa using hpc)]
          simp [hp]
      · exact ⟨Sum.inl p, Or.inr (Or.inl (by
          rw [handleSlideAlphaRight_inl, H.handleSlideRightRegion_of_alpha_ne hpC, hp]))⟩
    · by_cases hpC : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
      · refine ⟨Sum.inr ⟨p, hpC.1⟩, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      by_cases hpa : p = H.alphaNext a
      · subst hpa
        refine ⟨Sum.inl a, Or.inl ?_⟩
        obtain ⟨h₁, -⟩ := H.isPositiveCrossing_iff.1 h.isPositiveCrossing_start
        rw [handleSlideAlphaLeft_inl, ← hp, ← h₁, Equiv.symm_apply_apply]
      · exact ⟨Sum.inl p, Or.inr (Or.inr (Or.inl (by
          rw [H.handleSlideBetaLeft_inl hpC hpa, hp])))⟩
    · by_cases hpC : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
      · refine ⟨Sum.inr ⟨p, hpC.1⟩, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [H.handleSlideBetaRight_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      · exact ⟨Sum.inl p, Or.inr (Or.inr (Or.inr (by
          rw [H.handleSlideBetaRight_inl hpC, hp])))⟩
    · exact (hE.false a).elim
  · by_cases hqc : q = c
    · subst q
      exact ⟨Sum.inr ⟨H.alphaNext c, by simp⟩, Or.inl (H.handleSlideAlphaLeft_inr_alphaNext c)⟩
    · exact ⟨Sum.inl q, Or.inr (Or.inl (by
        rw [handleSlideAlphaRight_inl, H.handleSlideRightRegion_of_ne hq hqc]))⟩

end Labels

variable {H} in
/-- **The handle slide along a handle slide arc.** Slide the `α`-curve `α₁` through `a` over the
`α`-curve `α₂` through `c`, along an arc from the `α`-arc starting at `a` to the `α`-arc starting at
`c` through the region `R` to the left of the first and to the right of the second. The new curve
`α₁'` passes through the old points of `α₁` and through the copies `Sum.inr q` of the points `q` of
`α₂`, and `α₂` and the other curves are unchanged. The strip along the `α₂`-arc starting at `q` is
the new region `Sum.inr q`, except that the strip along the arc starting at `c` joins the region `D`
to the right of the `α`-arc starting at `a`; `R` loses to the band the bigon `Sum.inr c` beyond the
arc. The basepoints stay in their regions. -/
noncomputable def handleSlide (h : H.IsHandleSlideArc a c) :
    HeegaardRegionSystem n (Point ⊕ {q // H.alpha q = H.alpha c})
      (Region ⊕ {q // H.alpha q = H.alpha c}) Basepoint where
  pointFintype := letI := H.pointFintype; inferInstance
  alpha := Sum.elim H.alpha fun _ => H.alpha a
  beta := Sum.elim H.beta (H.beta ∘ Subtype.val)
  alphaNext := H.handleSlideAlphaNext a c
  alphaNext_isCycleOn := H.handleSlideAlphaNext_isCycleOn a c
  betaNext := H.handleSlideBetaNext c
  betaNext_isCycleOn := H.handleSlideBetaNext_isCycleOn
  alphaLeft := H.handleSlideAlphaLeft c
  alphaRight := H.handleSlideAlphaRight a c
  betaLeft := H.handleSlideBetaLeft a c
  betaRight := H.handleSlideBetaRight a c
  regionNonempty := ⟨Sum.inl (H.alphaLeft a)⟩
  crossingCompatible
    | Sum.inl p => h.isCrossingCompatible_inl p
    | Sum.inr q => h.isCrossingCompatible_inr q
  regionCovered r := Or.inl (h.exists_handleSlide_label_eq r)
  basepoint := Sum.inl ∘ H.basepoint

variable {H} (h : H.IsHandleSlideArc a c)

/-- The copies of the points of `α₂` lie on `α₁'`. -/
@[simp]
theorem handleSlide_alpha : (H.handleSlide h).alpha = Sum.elim H.alpha fun _ => H.alpha a :=
  (rfl)

/-- The copy of a point lies on its `β`-curve. -/
@[simp]
theorem handleSlide_beta : (H.handleSlide h).beta = Sum.elim H.beta (H.beta ∘ Subtype.val) :=
  (rfl)

@[simp]
theorem handleSlide_alphaNext : (H.handleSlide h).alphaNext = H.handleSlideAlphaNext a c :=
  (rfl)

@[simp]
theorem handleSlide_betaNext : (H.handleSlide h).betaNext = H.handleSlideBetaNext c :=
  (rfl)

@[simp]
theorem handleSlide_alphaLeft : (H.handleSlide h).alphaLeft = H.handleSlideAlphaLeft c :=
  (rfl)

@[simp]
theorem handleSlide_alphaRight : (H.handleSlide h).alphaRight = H.handleSlideAlphaRight a c :=
  (rfl)

@[simp]
theorem handleSlide_betaLeft : (H.handleSlide h).betaLeft = H.handleSlideBetaLeft a c :=
  (rfl)

@[simp]
theorem handleSlide_betaRight : (H.handleSlide h).betaRight = H.handleSlideBetaRight a c :=
  (rfl)

/-- The basepoints stay in their regions. -/
@[simp]
theorem handleSlide_basepoint : (H.handleSlide h).basepoint = Sum.inl ∘ H.basepoint :=
  (rfl)

end Construction

end HeegaardRegionSystem

end TauCeti
