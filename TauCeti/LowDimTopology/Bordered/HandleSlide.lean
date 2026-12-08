/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Handle slides of a bordered Heegaard diagram

Two bordered Heegaard diagrams of the same bordered three-manifold are related by isotopies,
stabilizations and handle slides. In a bordered diagram an `α`-arc or an `α`-circle may be slid
over an `α`-circle, but nothing is slid over an `α`-arc: that would move the ends of the arcs on
the boundary. A handle slide of the `α`-curve `α₁` over the `α`-circle `C` is specified by an
embedded arc `δ` from `α₁` to `C` meeting no other `α`-curve. The slide replaces `α₁` by the band
sum `α₁'` of `α₁` with a parallel copy of `C` along `δ`, and keeps `C`. This file performs the
slide on the incidence data `TauCeti.BorderedHeegaardRegionSystem`
(`TauCeti.BorderedHeegaardRegionSystem.handleSlide`), as
`TauCeti.LowDimTopology.Heegaard.HandleSlide` does for closed diagrams, when the interior of `δ`
lies in one region `R` and one of the two pieces into which `δ` cuts `R` is bounded by a single
`β`-arc.

**The successor along a circle.** On an `α`-circle every node is an intersection point, so the
successor along the `α`-curves restricts to a permutation of the points of the circle
(`TauCeti.BorderedHeegaardRegionSystem.circleNext`), with one cycle
(`TauCeti.BorderedHeegaardRegionSystem.sameCycle_circleNext`).

**The data of the slide.** The arc `δ` leaves the `α₁`-segment starting at the node `a`, which has
`R` on its left, and reaches the segment of `C` starting at the point `c`, which has `R` on its
right, so that along `R` the two curves are oriented the same way. The node `a` is an intersection
point or, when `α₁` is an arc, its boundary node, whose segment is the initial segment of the arc.
The piece of `R` beyond `δ` in the direction of the two curves is bounded by the rest of the two
segments and by the `β`-arc from the end of the segment starting at `a` to the successor of `c`,
which crosses both curves positively
(`TauCeti.BorderedHeegaardRegionSystem.IsHandleSlideArc`).

**The new diagram.** The copy of `C` runs alongside `C` on the side of `R`, so every intersection
point `q` of `C` has a copy `Sum.inr q` on `α₁'` and on the `β`-circle of `q`. The new `α₁'` runs
from `a` along the band to the copy of `c`, backwards along the copy of `C` to the copy of the
successor of `c`, and back along the band to the old successor of `a`. Along a `β`-circle the copy
of `q` comes just before `q` when the crossing at `q` is positive and just after it otherwise. The
nodes of the new diagram are `(Point ⊕ {q // α q = C}) ⊕ Arc`; the successor along the new
`α`-curves and the labels of the `α`-segments are computed on the nodes reordered as
`(Point ⊕ Arc) ⊕ {q // α q = C}` by `Equiv.sumRightComm`
(`TauCeti.BorderedHeegaardRegionSystem.handleSlideAlphaNext`). The regions are relabelled by
`Region ⊕ {q // α q = C}`:

* the thin strip between the segment of `C` starting at `q` and its copy is `Sum.inr q`, except
  that the strip along the segment starting at `c` is joined through the band to the region on the
  other side of the `α₁`-segment starting at `a`, which keeps its label;
* `δ` cuts `R` into the piece containing the corners of `R` at `a` and at the copy of `c`, which
  keeps the label `Sum.inl R`, and the bigon cut off by the `β`-arc, which takes the free label
  `Sum.inr c`;
* every other region keeps its label.

The band lies in the interior of the surface: the ends of the arcs, the regions beside the
boundary and therefore the pointed matched circle and its matching are unchanged
(`TauCeti.BorderedHeegaardRegionSystem.handleSlide_matching`). The successor along `α₁'` is one
cycle because the band joins the cycle of `α₁` to the finite cycle of the copies, so the points
are assumed to be finitely many.

**Generators.** Every old generator is a generator of the new diagram, using none of the copies
and occupying the same `α`-arcs
(`TauCeti.BorderedHeegaardRegionSystem.handleSlideGenerator`,
`TauCeti.BorderedHeegaardRegionSystem.occupied_handleSlideGenerator`), so it keeps its
idempotents. The comparison of the domains and periodic domains of the two diagrams is not treated
here.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.circleNext`: the successor of a point along its
  `α`-circle.
* `TauCeti.BorderedHeegaardRegionSystem.IsHandleSlideArc`: the incidence conditions on the node
  `a` and the point `c` that specify a handle slide.
* `TauCeti.BorderedHeegaardRegionSystem.handleSlide`: the diagram after the handle slide.
* `TauCeti.BorderedHeegaardRegionSystem.handleSlideAlphaNext`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideBetaNext`: the successors along the new curves.
* `TauCeti.BorderedHeegaardRegionSystem.handleSlideAlphaLeft`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideAlphaRight`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideBetaLeft`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideBetaRight`: the regions on the two sides of the
  new segments and arcs.
* `TauCeti.BorderedHeegaardRegionSystem.handleSlideGenerator`: an old generator in the new diagram.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4:
  bordered Heegaard diagrams and the moves relating them, among them handle slides of `α`-arcs and
  `α`-circles over `α`-circles.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and the proof of Theorem 3.8 (the regions after a handle
  slide, Figure 9).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

open Function

/-! ### The successor along an `α`-circle -/

section CircleNext

variable (C : AlphaCircle)

/-- A node on an `α`-circle is an intersection point: the boundary node of an arc lies on that
arc. -/
theorem isLeft_of_alphaCurve_eq_inr {v : Point ⊕ Arc} (hv : H.alphaCurve v = .inr C) :
    v.isLeft := by
  rcases v with p | a
  · rfl
  · simp at hv

/-- The intersection points on the `α`-circle `C` are the nodes on `C`. -/
private def circleNodeEquiv :
    {q : Point // H.alpha q = .inr C} ≃ {v : Point ⊕ Arc // H.alphaCurve v = .inr C} where
  toFun q := ⟨.inl q, (H.alphaCurve_inl q).trans q.property⟩
  invFun v := ⟨v.val.getLeft (H.isLeft_of_alphaCurve_eq_inr C v.property), by
    obtain ⟨p | a, hv⟩ := v
    · simpa using hv
    · simp at hv⟩
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨p | a, hv⟩ := v
    · rfl
    · simp at hv

/-- The successor of an intersection point along the `α`-circle `C`: its next node, which on a
circle is again an intersection point. -/
def circleNext : Equiv.Perm {q : Point // H.alpha q = .inr C} :=
  (H.circleNodeEquiv C).symm.permCongr (H.alphaNext.subtypePerm fun v => by simp)

/-- The successor along `C` is the next node. -/
@[simp]
theorem inl_circleNext (q : {q : Point // H.alpha q = .inr C}) :
    (.inl (H.circleNext C q : Point) : Point ⊕ Arc) = H.alphaNext (.inl q) := by
  rw [circleNext, Equiv.permCongr_apply, Equiv.symm_symm]
  exact Sum.inl_getLeft _ _

/-- The predecessor along `C` is the previous node. -/
@[simp]
theorem inl_circleNext_symm (q : {q : Point // H.alpha q = .inr C}) :
    (.inl ((H.circleNext C).symm q : Point) : Point ⊕ Arc) = H.alphaNext.symm (.inl q) := by
  rw [Equiv.eq_symm_apply, ← inl_circleNext, Equiv.apply_symm_apply]

/-- The points of an `α`-circle form one cycle of the successor along it. -/
theorem sameCycle_circleNext (q q' : {q : Point // H.alpha q = .inr C}) :
    (H.circleNext C).SameCycle q q' := by
  rw [circleNext, Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_symm,
    Equiv.Perm.sameCycle_subtypePerm]
  exact (H.alphaNext_isCycleOn_alphaCurve (.inr C)).2 ((H.alphaCurve_inl _).trans q.property)
    ((H.alphaCurve_inl _).trans q'.property)

end CircleNext

/-! ### The successors along the new curves -/

section CopySwap

variable (C : AlphaCircle)

open scoped Classical in
/-- The swap of the old points `p` satisfying `s` on the `α`-circle `C` with their copies. -/
private noncomputable def copySwapFun (s : Point → Prop) [DecidablePred s] :
    Point ⊕ {q // H.alpha q = .inr C} → Point ⊕ {q // H.alpha q = .inr C} :=
  Sum.elim (fun p => if h : H.alpha p = .inr C ∧ s p then .inr ⟨p, h.left⟩ else .inl p)
    fun q => if s q then .inl q.val else .inr q

private theorem copySwapFun_involutive (s : Point → Prop) [DecidablePred s] :
    Function.Involutive (H.copySwapFun C s) := by
  rintro (p | q)
  · by_cases h : H.alpha p = .inr C ∧ s p
    · simp [copySwapFun, h]
    · simp [copySwapFun, h]
  · by_cases h : s q
    · simp [copySwapFun, h, q.property]
    · simp [copySwapFun, h]

/-- The swap of the old points `p` satisfying `s` on the `α`-circle `C` with their copies, as a
permutation. -/
private noncomputable def copySwap (s : Point → Prop) [DecidablePred s] :
    Equiv.Perm (Point ⊕ {q // H.alpha q = .inr C}) :=
  Function.Involutive.toPerm _ (H.copySwapFun_involutive C s)

variable {C}

private theorem copySwap_inl_of_mem (s : Point → Prop) [DecidablePred s] {p : Point}
    (hp : H.alpha p = .inr C) (hs : s p) : H.copySwap C s (.inl p) = .inr ⟨p, hp⟩ := by
  simp [copySwap, copySwapFun, hp, hs]

private theorem copySwap_inl_of_not_mem (s : Point → Prop) [DecidablePred s] {p : Point}
    (h : ¬(H.alpha p = .inr C ∧ s p)) : H.copySwap C s (.inl p) = .inl p := by
  simp [copySwap, copySwapFun, h]

private theorem copySwap_inr_of_mem (s : Point → Prop) [DecidablePred s]
    {q : {q // H.alpha q = .inr C}} (hs : s q) : H.copySwap C s (.inr q) = .inl q.val := by
  simp [copySwap, copySwapFun, hs]

private theorem copySwap_inr_of_not_mem (s : Point → Prop) [DecidablePred s]
    {q : {q // H.alpha q = .inr C}} (hs : ¬s q) : H.copySwap C s (.inr q) = .inr q := by
  simp [copySwap, copySwapFun, hs]

end CopySwap

section Construction

variable {C : AlphaCircle} [DecidableEq Point] [DecidableEq Arc] (a : Point ⊕ Arc)
  (c : {q : Point // H.alpha q = .inr C})

open scoped Classical in
/-- The region to the right of the `α`-segment starting at an old point `p` after the handle slide
along the segments starting at `a` and `c`: for `p` on the `α`-circle `C` of `c` it is the strip
between that segment and its copy, which for `p = c` is joined to the region to the right of the
segment starting at `a`; for other `p` it is the old region. -/
noncomputable def handleSlideRightRegion (p : Point) : Region ⊕ {q // H.alpha q = .inr C} :=
  if h : H.alpha p = .inr C then
    if p = c then .inl (H.alphaRight a) else .inr ⟨p, h⟩
  else .inl (H.alphaRight (.inl p))

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_alpha_ne {p : Point} (hp : H.alpha p ≠ .inr C) :
    H.handleSlideRightRegion a c p = .inl (H.alphaRight (.inl p)) := by
  simp [handleSlideRightRegion, hp]

@[simp]
theorem handleSlideRightRegion_self :
    H.handleSlideRightRegion a c c = .inl (H.alphaRight a) := by
  simp [handleSlideRightRegion, c.property]

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_ne {p : Point} (hp : H.alpha p = .inr C) (hpc : p ≠ c) :
    H.handleSlideRightRegion a c p = .inr ⟨p, hp⟩ := by
  simp [handleSlideRightRegion, hp, hpc]

/-- The successor along the `α`-curves after the handle slide, on the old nodes and the copies of
the points of `C`: `a` is followed by the copy of `c`, the copies are traversed backwards along
`C`, and the copy of the successor of `c` is followed by the old successor of `a`. -/
def handleSlideAlphaNext : Equiv.Perm ((Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :=
  Equiv.Perm.sumCongr H.alphaNext (H.circleNext C)⁻¹ *
    Equiv.swap (.inl a) (.inr (H.circleNext C c))

/-- The successor of `a` along the slid curve is the copy of `c`. -/
@[simp]
theorem handleSlideAlphaNext_inl_self : H.handleSlideAlphaNext a c (.inl a) = .inr c := by
  simp [handleSlideAlphaNext]

/-- The successor of the copy of the successor of `c` is the old successor of `a`. -/
@[simp]
theorem handleSlideAlphaNext_inr_circleNext :
    H.handleSlideAlphaNext a c (.inr (H.circleNext C c)) = .inl (H.alphaNext a) := by
  simp [handleSlideAlphaNext]

variable {a c} in
/-- Every other old node is followed by its old successor. -/
@[simp]
theorem handleSlideAlphaNext_inl_of_ne {v : Point ⊕ Arc} (hv : v ≠ a) :
    H.handleSlideAlphaNext a c (.inl v) = .inl (H.alphaNext v) := by
  simp [handleSlideAlphaNext, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hv)]

variable {a c} in
/-- Every other copy is followed by the copy of its old predecessor along `C`. -/
@[simp]
theorem handleSlideAlphaNext_inr_of_ne {q : {q // H.alpha q = .inr C}}
    (hq : q ≠ H.circleNext C c) :
    H.handleSlideAlphaNext a c (.inr q) = .inr ((H.circleNext C).symm q) := by
  simp [handleSlideAlphaNext, Equiv.Perm.inv_def,
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hq)]

/-- The predecessor of the copy of `c` is `a`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_self :
    (H.handleSlideAlphaNext a c).symm (.inr c) = .inl a := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_self]

/-- The predecessor of the old successor of `a` is the copy of the successor of `c`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_alphaNext :
    (H.handleSlideAlphaNext a c).symm (.inl (H.alphaNext a)) = .inr (H.circleNext C c) := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_circleNext]

variable {a c} in
/-- Every other old node has its old predecessor. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_of_ne {v : Point ⊕ Arc} (hv : v ≠ H.alphaNext a) :
    (H.handleSlideAlphaNext a c).symm (.inl v) = .inl (H.alphaNext.symm v) := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_of_ne, Equiv.apply_symm_apply]
  rintro rfl
  simp at hv

variable {a c} in
/-- Every other copy has as predecessor the copy of its old successor along `C`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_of_ne {q : {q // H.alpha q = .inr C}} (hq : q ≠ c) :
    (H.handleSlideAlphaNext a c).symm (.inr q) = .inr (H.circleNext C q) := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_of_ne]
  · simp
  · simpa using hq

/-- The successor along the new `α`-curves stays on the curves: the copies lie on the slid curve
through `a`. -/
theorem sumElim_handleSlideAlphaNext (x : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :
    Sum.elim H.alphaCurve (fun _ => H.alphaCurve a) (H.handleSlideAlphaNext a c x) =
      Sum.elim H.alphaCurve (fun _ => H.alphaCurve a) x := by
  rcases x with v | q
  · by_cases hv : v = a
    · subst hv
      simp
    · simp [hv]
  · by_cases hq : q = H.circleNext C c
    · subst hq
      simp
    · simp [hq]

end Construction

section Beta

variable (C : AlphaCircle)

open scoped Classical in
/-- The successor along the `β`-circles after the handle slide: the copy of a point `q` of the
`α`-circle `C` comes just before `q` when the crossing at `q` is positive and just after it
otherwise. -/
noncomputable def handleSlideBetaNext : Equiv.Perm (Point ⊕ {q // H.alpha q = .inr C}) :=
  H.copySwap C H.IsPositiveCrossing * Equiv.Perm.sumCongr H.betaNext 1 *
    H.copySwap C fun p => ¬H.IsPositiveCrossing p

variable {C}

/-- At a negative crossing on `C`, the copy follows the old point along the `β`-circle. -/
@[simp]
theorem handleSlideBetaNext_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = .inr C) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaNext C (.inl p) = .inr ⟨p, hp⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_mem _ hp hn, Equiv.Perm.sumCongr_apply, Sum.map_inr,
    Equiv.Perm.one_apply]
  exact H.copySwap_inr_of_not_mem _ (q := ⟨p, hp⟩) hn

/-- At a positive crossing on `C`, the copy is followed by the old point along the `β`-circle. -/
@[simp]
theorem handleSlideBetaNext_inr_of_isPositiveCrossing {q : {q // H.alpha q = .inr C}}
    (hq : H.IsPositiveCrossing q) : H.handleSlideBetaNext C (.inr q) = .inl q.val := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inr_of_not_mem _ (not_not.mpr hq), Equiv.Perm.sumCongr_apply, Sum.map_inr,
    Equiv.Perm.one_apply]
  exact H.copySwap_inr_of_mem _ hq

/-- Away from the negative crossings on `C`, an old point is followed along its `β`-circle by the
copy of its old successor when that successor is a positive crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext p) = .inr C) (hτp : H.IsPositiveCrossing (H.betaNext p)) :
    H.handleSlideBetaNext C (.inl p) = .inr ⟨H.betaNext p, hτ⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_not_mem _ hp, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  exact H.copySwap_inl_of_mem _ hτ hτp

/-- Away from the negative crossings on `C`, an old point is followed along its `β`-circle by its
old successor unless that successor is a positive crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext p) = .inr C ∧ H.IsPositiveCrossing (H.betaNext p))) :
    H.handleSlideBetaNext C (.inl p) = .inl (H.betaNext p) := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inl_of_not_mem _ hp, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  exact H.copySwap_inl_of_not_mem _ hτ

/-- At a negative crossing on `C`, the copy is followed along the `β`-circle by the copy of the old
successor when that successor is a positive crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inr {q : {q // H.alpha q = .inr C}}
    (hq : ¬H.IsPositiveCrossing q) (hτ : H.alpha (H.betaNext q) = .inr C)
    (hτp : H.IsPositiveCrossing (H.betaNext q)) :
    H.handleSlideBetaNext C (.inr q) = .inr ⟨H.betaNext q, hτ⟩ := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inr_of_mem (fun p => ¬H.IsPositiveCrossing p) hq, Equiv.Perm.sumCongr_apply,
    Sum.map_inl]
  exact H.copySwap_inl_of_mem _ hτ hτp

/-- At a negative crossing on `C`, the copy is followed along the `β`-circle by the old successor
unless that successor is a positive crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inl {q : {q // H.alpha q = .inr C}}
    (hq : ¬H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext q) = .inr C ∧ H.IsPositiveCrossing (H.betaNext q))) :
    H.handleSlideBetaNext C (.inr q) = .inl (H.betaNext q) := by
  classical
  rw [handleSlideBetaNext, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    H.copySwap_inr_of_mem (fun p => ¬H.IsPositiveCrossing p) hq, Equiv.Perm.sumCongr_apply,
    Sum.map_inl]
  exact H.copySwap_inl_of_not_mem _ hτ

/-- At a positive crossing on `C`, the copy precedes the old point along the `β`-circle. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_of_isPositiveCrossing {p : Point}
    (hp : H.alpha p = .inr C) (hpos : H.IsPositiveCrossing p) :
    (H.handleSlideBetaNext C).symm (.inl p) = .inr ⟨p, hp⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideBetaNext_inr_of_isPositiveCrossing _ hpos]

/-- At a negative crossing on `C`, the old point precedes the copy along the `β`-circle. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing
    {q : {q // H.alpha q = .inr C}} (hq : ¬H.IsPositiveCrossing q) :
    (H.handleSlideBetaNext C).symm (.inr q) = .inl q.val := by
  rw [Equiv.symm_apply_eq, handleSlideBetaNext_inl_of_not_isPositiveCrossing _ q.property hq]

/-- The predecessor along its `β`-circle of an old point other than a positive crossing on `C` is
the copy of its old predecessor when that is a negative crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext.symm p) = .inr C)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm p)) :
    (H.handleSlideBetaNext C).symm (.inl p) = .inr ⟨H.betaNext.symm p, hτ⟩ := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inr_eq_inl hτn]
  · simp
  · simpa using hp

/-- The predecessor along its `β`-circle of an old point other than a positive crossing on `C` is
its old predecessor unless that is a negative crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext.symm p) = .inr C ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm p))) :
    (H.handleSlideBetaNext C).symm (.inl p) = .inl (H.betaNext.symm p) := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inl_eq_inl hτ]
  · simp
  · simpa using hp

/-- The predecessor along its `β`-circle of the copy of a positive crossing on `C` is the copy of
the old predecessor when that is a negative crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inr
    {q : {q // H.alpha q = .inr C}} (hq : H.IsPositiveCrossing q)
    (hτ : H.alpha (H.betaNext.symm q) = .inr C)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm q)) :
    (H.handleSlideBetaNext C).symm (.inr q) = .inr ⟨H.betaNext.symm q, hτ⟩ := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inr_eq_inr
    (q := ⟨H.betaNext.symm q, hτ⟩) hτn (by simpa using q.property) (by simpa using hq)]
  simp

/-- The predecessor along its `β`-circle of the copy of a positive crossing on `C` is the old
predecessor unless that is a negative crossing on `C`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inl
    {q : {q // H.alpha q = .inr C}} (hq : H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext.symm q) = .inr C ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm q))) :
    (H.handleSlideBetaNext C).symm (.inr q) = .inl (H.betaNext.symm q) := by
  rw [Equiv.symm_apply_eq, H.handleSlideBetaNext_inl_eq_inr hτ
    (by simpa using q.property) (by simpa using hq)]
  simp

/-- The copies lie on the `β`-circles of their points. -/
theorem sumElim_handleSlideBetaNext (x : Point ⊕ {q // H.alpha q = .inr C}) :
    Sum.elim H.beta (H.beta ∘ Subtype.val) (H.handleSlideBetaNext C x) =
      Sum.elim H.beta (H.beta ∘ Subtype.val) x := by
  rcases x with p | q
  · by_cases hp : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p
    · rw [H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hp.1 hp.2]
      rfl
    by_cases hτ : H.alpha (H.betaNext p) = .inr C ∧ H.IsPositiveCrossing (H.betaNext p)
    · rw [H.handleSlideBetaNext_inl_eq_inr hp hτ.1 hτ.2]
      exact H.beta_betaNext p
    · rw [H.handleSlideBetaNext_inl_eq_inl hp hτ]
      exact H.beta_betaNext p
  · by_cases hq : H.IsPositiveCrossing q
    · rw [H.handleSlideBetaNext_inr_of_isPositiveCrossing hq]
      rfl
    by_cases hτ : H.alpha (H.betaNext q) = .inr C ∧ H.IsPositiveCrossing (H.betaNext q)
    · rw [H.handleSlideBetaNext_inr_eq_inr hq hτ.1 hτ.2]
      exact H.beta_betaNext q
    · rw [H.handleSlideBetaNext_inr_eq_inl hq hτ]
      exact H.beta_betaNext q

/-- The copy of a positive crossing on `C` lies on the cycle of the old point. -/
private theorem sameCycle_handleSlideBetaNext_inr_inl {q : Point} (hq : H.alpha q = .inr C)
    (hpos : H.IsPositiveCrossing q) :
    (H.handleSlideBetaNext C).SameCycle (.inr ⟨q, hq⟩) (.inl q) := by
  have h := H.handleSlideBetaNext_inr_of_isPositiveCrossing (q := ⟨q, hq⟩) hpos
  exact ⟨1, by simpa using h⟩

/-- Along a `β`-circle, the step from `p` to its old successor stays on one new cycle. -/
private theorem sameCycle_handleSlideBetaNext_inl_betaNext (p : Point) :
    (H.handleSlideBetaNext C).SameCycle (.inl p) (.inl (H.betaNext p)) := by
  have hstep (y) : (H.handleSlideBetaNext C).SameCycle y (H.handleSlideBetaNext C y) :=
    ⟨1, by simp⟩
  -- From an old point or a copy whose next old point is `betaNext p`.
  have hlast (y) (hy : H.handleSlideBetaNext C y = .inl (H.betaNext p) ∨
      ∃ h : H.alpha (H.betaNext p) = .inr C, H.IsPositiveCrossing (H.betaNext p) ∧
        H.handleSlideBetaNext C y = .inr ⟨H.betaNext p, h⟩) :
      (H.handleSlideBetaNext C).SameCycle y (.inl (H.betaNext p)) := by
    rcases hy with hy | ⟨h, hpos, hy⟩
    · exact hy ▸ hstep y
    · exact (hy ▸ hstep y).trans (H.sameCycle_handleSlideBetaNext_inr_inl h hpos)
  by_cases hp : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p
  · have h₁ := H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hp.1 hp.2
    refine (h₁ ▸ hstep (.inl p)).trans (hlast _ ?_)
    by_cases hτ : H.alpha (H.betaNext p) = .inr C ∧ H.IsPositiveCrossing (H.betaNext p)
    · exact Or.inr ⟨hτ.1, hτ.2,
        H.handleSlideBetaNext_inr_eq_inr (q := ⟨p, hp.1⟩) hp.2 hτ.1 hτ.2⟩
    · exact Or.inl (H.handleSlideBetaNext_inr_eq_inl (q := ⟨p, hp.1⟩) hp.2 hτ)
  · refine hlast _ ?_
    by_cases hτ : H.alpha (H.betaNext p) = .inr C ∧ H.IsPositiveCrossing (H.betaNext p)
    · exact Or.inr ⟨hτ.1, hτ.2, H.handleSlideBetaNext_inl_eq_inr hp hτ.1 hτ.2⟩
    · exact Or.inl (H.handleSlideBetaNext_inl_eq_inl hp hτ)

/-- The successor along the `β`-circles after the handle slide is one cycle on every
`β`-circle. -/
theorem handleSlideBetaNext_isCycleOn (j : Fin g) :
    (H.handleSlideBetaNext C).IsCycleOn {x | Sum.elim H.beta (H.beta ∘ Subtype.val) x = j} := by
  refine Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply (e := Sum.inl) (f := H.beta)
    H.betaNext_isCycleOn (H.sumElim_handleSlideBetaNext (C := C)) (fun _ => rfl)
    (H.sameCycle_handleSlideBetaNext_inl_betaNext (C := C)) ?_ j
  rintro (p | ⟨q, hq⟩)
  · exact ⟨p, Equiv.Perm.SameCycle.refl _ _⟩
  · by_cases hpos : H.IsPositiveCrossing q
    · exact ⟨q, (H.sameCycle_handleSlideBetaNext_inr_inl hq hpos).symm⟩
    · refine ⟨q, ⟨1, ?_⟩⟩
      simpa using H.handleSlideBetaNext_inl_of_not_isPositiveCrossing hq hpos

end Beta

/-! ### Handle slide arcs -/

section Arc

variable {C : AlphaCircle} (a : Point ⊕ Arc) (c : {q : Point // H.alpha q = .inr C})

/-- **A handle slide arc.** The arc `δ` leaves the `α`-segment starting at the node `a` on its
left, into the region `R`, and reaches the segment of the `α`-circle `C` starting at `c`, which has
`R` on its right; the curve of `a` is an `α`-arc or another `α`-circle. The piece of `R` beyond
`δ`, in the direction of the two curves, is bounded by the rest of these two segments and by the
`β`-arc from the end of the segment starting at `a` to the successor of `c` along `C`, which
crosses both curves positively. -/
@[mk_iff]
structure IsHandleSlideArc : Prop where
  /-- The arc joins the curve of `a` to a different `α`-curve, the circle `C`. -/
  alphaCurve_ne : H.alphaCurve a ≠ .inr C
  /-- The region `R` to the left of the `α`-segment starting at `a` is to the right of the
  segment starting at `c`. -/
  alphaRight_eq_alphaLeft : H.alphaRight (.inl c) = H.alphaLeft a
  /-- The `α`-segment starting at `a` ends at an intersection point, the start of the `β`-arc
  ending at the successor of `c` along `C`. -/
  alphaNext_eq : H.alphaNext a = .inl (H.betaNext.symm (H.circleNext C c))
  /-- That `β`-arc crosses the curve of `a` positively. -/
  isPositiveCrossing_start : H.IsPositiveCrossing (H.betaNext.symm (H.circleNext C c))
  /-- That `β`-arc crosses `C` positively. -/
  isPositiveCrossing_end : H.IsPositiveCrossing (H.circleNext C c)

namespace IsHandleSlideArc

variable {H} {a c} (h : H.IsHandleSlideArc a c)
include h

/-- A point of `C` is not the end of the `α`-segment starting at `a`. -/
theorem inl_ne_alphaNext {p : Point} (hp : H.alpha p = .inr C) :
    (.inl p : Point ⊕ Arc) ≠ H.alphaNext a := by
  intro hpa
  apply h.alphaCurve_ne
  rw [← H.alphaCurve_alphaNext, ← hpa, alphaCurve_inl, hp]

/-- The end of the `α`-segment starting at `a` is the start of a `β`-arc exactly when that arc
ends at the successor of `c` along `C`. -/
theorem inl_betaNext_symm_eq_iff {p : Point} :
    (.inl (H.betaNext.symm p) : Point ⊕ Arc) = H.alphaNext a ↔ p = H.circleNext C c := by
  rw [h.alphaNext_eq, Sum.inl.injEq, Equiv.apply_eq_iff_eq]

/-- The boundary node of an arc is not the end of the `α`-segment starting at `a`. -/
theorem inr_ne_alphaNext (e : Arc) : (.inr e : Point ⊕ Arc) ≠ H.alphaNext a := by
  simp [h.alphaNext_eq]

end IsHandleSlideArc

end Arc

section Labels

variable {C : AlphaCircle} [DecidableEq Point] [DecidableEq Arc] (a : Point ⊕ Arc)
  (c : {q : Point // H.alpha q = .inr C})

/-- The successor along the `α`-curves after the handle slide is one cycle on every new
`α`-curve: the band joins the cycle of the curve of `a` to the cycle of the copies of `C`. The
curve `C` has finitely many points, so its copies form a finite cycle. -/
theorem handleSlideAlphaNext_isCycleOn [Finite Point] (i : Arc ⊕ AlphaCircle) :
    (H.handleSlideAlphaNext a c).IsCycleOn
      {x | Sum.elim H.alphaCurve (fun _ => H.alphaCurve a) x = i} := by
  set ρ : Equiv.Perm ((Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :=
    Equiv.Perm.sumCongr H.alphaNext (H.circleNext C)⁻¹ with hρ
  -- The slide merges the cycle of the successor of `a` with the cycle of the copies.
  have hswap : H.handleSlideAlphaNext a c = Equiv.swap (.inl (H.alphaNext a)) (.inr c) * ρ := by
    rw [handleSlideAlphaNext, Equiv.mul_swap_eq_swap_mul]
    simp [hρ]
  have hper :
      (.inr c : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) ∈ Function.periodicPts ρ := by
    rw [← Function.minimalPeriod_pos_iff_mem_periodicPts, hρ,
      Equiv.Perm.minimalPeriod_sumCongr_inr, Function.minimalPeriod_pos_iff_mem_periodicPts]
    exact (H.circleNext C)⁻¹.injective.mem_periodicPts c
  have hab : (Equiv.swap (.inl (H.alphaNext a) : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C})
      (.inr c) * ρ).SameCycle (.inl (H.alphaNext a)) (.inr c) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper
      (Equiv.Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
  have hρα {x y} (hxy : ρ.SameCycle x y) : (H.handleSlideAlphaNext a c).SameCycle x y := by
    rw [hswap]
    exact hab.swap_mul_of_sameCycle hxy
  have hcopy (q q' : {q // H.alpha q = .inr C}) : ρ.SameCycle (.inr q) (.inr q') := by
    rw [hρ, Equiv.Perm.sameCycle_sumCongr_inr, Equiv.Perm.sameCycle_inv]
    exact H.sameCycle_circleNext C q q'
  have hold {v v'} (hvv' : H.alphaCurve v = H.alphaCurve v') :
      ρ.SameCycle (.inl v) (.inl v') := by
    rw [hρ, Equiv.Perm.sameCycle_sumCongr_inl]
    exact (H.alphaNext_isCycleOn_alphaCurve (H.alphaCurve v)).2 rfl hvv'.symm
  have hmix (v q) (hv : H.alphaCurve v = H.alphaCurve a) :
      (H.handleSlideAlphaNext a c).SameCycle (.inl v) (.inr q) := by
    have h₁ := hρα (hold (v' := H.alphaNext a) (by simpa using hv))
    rw [hswap] at h₁ ⊢
    exact (h₁.trans hab).trans (hab.swap_mul_of_sameCycle (hcopy _ _))
  refine ⟨(H.handleSlideAlphaNext a c).bijOn fun x => by
    simp only [Set.mem_ofPred_eq, sumElim_handleSlideAlphaNext], ?_⟩
  rintro (v | q) hx (v' | q') hy <;>
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hx hy
  · exact hρα (hold (hx.trans hy.symm))
  · exact hmix v q' (hx.trans hy.symm)
  · exact (hmix v' q (hy.trans hx.symm)).symm
  · exact hρα (hcopy q q')

/-- The regions to the left of the `α`-segments after the handle slide: the old regions along the
old segments, the region to the right of the parallel segment of `C` along the copy of a segment
of `C`, and the bigon `Sum.inr c` cut off from `R` along the segment of the slid curve from the copy
of the successor of `c` to the old successor of `a`. -/
def handleSlideAlphaLeft : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C} →
    Region ⊕ {q // H.alpha q = .inr C} :=
  Sum.elim (fun v => .inl (H.alphaLeft v)) fun q =>
    if q = H.circleNext C c then .inr c else .inl (H.alphaRight (.inl ((H.circleNext C).symm q)))

/-- The regions to the right of the `α`-segments after the handle slide: the strips along the
segments of `C` and along their copies, and the old regions along the other old segments. -/
noncomputable def handleSlideAlphaRight : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C} →
    Region ⊕ {q // H.alpha q = .inr C} :=
  Sum.elim (Sum.elim (H.handleSlideRightRegion a c) fun e => .inl (H.alphaRight (.inr e)))
    fun q => H.handleSlideRightRegion a c ((H.circleNext C).symm q)

open scoped Classical in
/-- The regions to the left of the `β`-arcs after the handle slide. The `β`-arc between a point of
`C` and its copy runs through the strips on the two sides of the point. Every other `β`-arc is
part of an old `β`-arc and has its old regions on its two sides, except that the bigon `Sum.inr c`
replaces `R` along the `β`-arc starting at the end of the segment starting at `a`. -/
noncomputable def handleSlideBetaLeft : Point ⊕ {q // H.alpha q = .inr C} →
    Region ⊕ {q // H.alpha q = .inr C} :=
  Sum.elim
    (fun p => if H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p then H.handleSlideRightRegion a c p
      else if (.inl p : Point ⊕ Arc) = H.alphaNext a then .inr c else .inl (H.betaLeft p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c ((H.circleNext C).symm q)
      else .inl (H.betaLeft q)

open scoped Classical in
/-- The regions to the right of the `β`-arcs after the handle slide: the strips along the `β`-arc
between a point of `C` and its copy, and the old region along every other `β`-arc. -/
noncomputable def handleSlideBetaRight : Point ⊕ {q // H.alpha q = .inr C} →
    Region ⊕ {q // H.alpha q = .inr C} :=
  Sum.elim
    (fun p => if h : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p then
        H.handleSlideRightRegion a c ((H.circleNext C).symm ⟨p, h.1⟩)
      else .inl (H.betaRight p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c q
      else .inl (H.betaRight q)

omit [DecidableEq Arc] in
@[simp]
theorem handleSlideAlphaLeft_inl (v : Point ⊕ Arc) :
    H.handleSlideAlphaLeft c (.inl v) = .inl (H.alphaLeft v) :=
  (rfl)

omit [DecidableEq Arc] in
/-- The bigon cut off from `R` lies to the left of the segment of the slid curve from the copy of
the successor of `c`. -/
@[simp]
theorem handleSlideAlphaLeft_inr_circleNext :
    H.handleSlideAlphaLeft c (.inr (H.circleNext C c)) = .inr c := by
  simp [handleSlideAlphaLeft]

omit [DecidableEq Arc] in
variable {c} in
@[simp]
theorem handleSlideAlphaLeft_inr_of_ne {q : {q // H.alpha q = .inr C}}
    (hq : q ≠ H.circleNext C c) :
    H.handleSlideAlphaLeft c (.inr q) = .inl (H.alphaRight (.inl ((H.circleNext C).symm q))) := by
  simp [handleSlideAlphaLeft, hq]

@[simp]
theorem handleSlideAlphaRight_inl_inl (p : Point) :
    H.handleSlideAlphaRight a c (.inl (.inl p)) = H.handleSlideRightRegion a c p :=
  (rfl)

@[simp]
theorem handleSlideAlphaRight_inl_inr (e : Arc) :
    H.handleSlideAlphaRight a c (.inl (.inr e)) = .inl (H.alphaRight (.inr e)) :=
  (rfl)

@[simp]
theorem handleSlideAlphaRight_inr (q : {q // H.alpha q = .inr C}) :
    H.handleSlideAlphaRight a c (.inr q) =
      H.handleSlideRightRegion a c ((H.circleNext C).symm q) :=
  (rfl)

variable {a c}

/-- Off `C`, the region to the right of an old segment is unchanged. -/
theorem handleSlideAlphaRight_inl_of_alphaCurve_ne {v : Point ⊕ Arc}
    (hv : H.alphaCurve v ≠ .inr C) :
    H.handleSlideAlphaRight a c (.inl v) = .inl (H.alphaRight v) := by
  rcases v with p | e
  · exact H.handleSlideRightRegion_of_alpha_ne (by simpa using hv)
  · rfl

/-- The region to the right of the segment of `C` ending at a point `p` of `C`. -/
theorem handleSlideAlphaRight_inl_alphaNext_symm_inl {p : Point} (hp : H.alpha p = .inr C) :
    H.handleSlideAlphaRight a c (.inl (H.alphaNext.symm (.inl p))) =
      H.handleSlideRightRegion a c ((H.circleNext C).symm ⟨p, hp⟩) := by
  have h := H.inl_circleNext_symm C ⟨p, hp⟩
  simp only at h
  rw [← h]
  rfl

@[simp]
theorem handleSlideBetaLeft_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = .inr C) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaLeft a c (.inl p) = H.handleSlideRightRegion a c p := by
  simp [handleSlideBetaLeft, hp, hn]

@[simp]
theorem handleSlideBetaLeft_inl {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p))
    (hpa : (.inl p : Point ⊕ Arc) ≠ H.alphaNext a) :
    H.handleSlideBetaLeft a c (.inl p) = .inl (H.betaLeft p) := by
  classical
  simp only [handleSlideBetaLeft, Sum.elim_inl, hp, hpa, ↓reduceIte]

/-- The bigon cut off from `R` lies to the left of the `β`-arc starting at the end of the
segment starting at `a`. -/
@[simp]
theorem handleSlideBetaLeft_inl_of_inl_eq {p : Point} (hp : H.alpha p ≠ .inr C)
    (hpa : (.inl p : Point ⊕ Arc) = H.alphaNext a) :
    H.handleSlideBetaLeft a c (.inl p) = .inr c := by
  simp [handleSlideBetaLeft, hp, hpa]

@[simp]
theorem handleSlideBetaLeft_inr_of_isPositiveCrossing {q : {q // H.alpha q = .inr C}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (.inr q) =
      H.handleSlideRightRegion a c ((H.circleNext C).symm q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaLeft_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = .inr C}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (.inr q) = .inl (H.betaLeft q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaRight_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = .inr C) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaRight a c (.inl p) =
      H.handleSlideRightRegion a c ((H.circleNext C).symm ⟨p, hp⟩) := by
  simp [handleSlideBetaRight, hp, hn]

@[simp]
theorem handleSlideBetaRight_inl {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p)) :
    H.handleSlideBetaRight a c (.inl p) = .inl (H.betaRight p) := by
  classical
  simp only [handleSlideBetaRight, Sum.elim_inl, hp, ↓reduceDIte]

@[simp]
theorem handleSlideBetaRight_inr_of_isPositiveCrossing {q : {q // H.alpha q = .inr C}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (.inr q) = H.handleSlideRightRegion a c q := by
  simp [handleSlideBetaRight, hq]

@[simp]
theorem handleSlideBetaRight_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = .inr C}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (.inr q) = .inl (H.betaRight q) := by
  simp [handleSlideBetaRight, hq]

end Labels

section Crossing

variable {H} {C : AlphaCircle} [DecidableEq Point] [DecidableEq Arc] {a : Point ⊕ Arc}
  {c : {q : Point // H.alpha q = .inr C}} (h : H.IsHandleSlideArc a c)
include h

/-- The labels on the two sides of the `β`-arc starting at `y`, when `y` is an old point `u` other
than a negative crossing on `C`, or the copy of a negative crossing `u` on `C`: the old labels of
the `β`-arc starting at `u`, except along the `β`-arc starting at the end of the segment starting
at `a`. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels
    {y : Point ⊕ {q // H.alpha q = .inr C}} {u : Point}
    (hy : (∃ hu : H.alpha u = .inr C, ¬H.IsPositiveCrossing u ∧ y = .inr ⟨u, hu⟩) ∨
      (¬(H.alpha u = .inr C ∧ ¬H.IsPositiveCrossing u) ∧ y = .inl u)) :
    H.handleSlideBetaLeft a c y =
        (if (.inl u : Point ⊕ Arc) = H.alphaNext a then .inr c else .inl (H.betaLeft u)) ∧
      H.handleSlideBetaRight a c y = .inl (H.betaRight u) := by
  rcases hy with ⟨hu, hn, rfl⟩ | ⟨hu, rfl⟩
  · rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hn,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hn]
    simp [h.inl_ne_alphaNext hu]
  · refine ⟨?_, H.handleSlideBetaRight_inl hu⟩
    by_cases hua : (.inl u : Point ⊕ Arc) = H.alphaNext a
    · rw [H.handleSlideBetaLeft_inl_of_inl_eq (fun hu' => h.inl_ne_alphaNext hu' hua) hua]
      simp only [hua, ↓reduceIte]
    · rw [H.handleSlideBetaLeft_inl hu hua]
      simp only [hua, ↓reduceIte]

/-- The labels on the two sides of the `β`-arc ending at an old point other than a positive
crossing on `C` after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inl {p : Point}
    (hp : ¬(H.alpha p = .inr C ∧ H.IsPositiveCrossing p)) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext C).symm (.inl p)) =
        (if p = H.circleNext C c then .inr c else .inl (H.betaLeft (H.betaNext.symm p))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext C).symm (.inl p)) =
        .inl (H.betaRight (H.betaNext.symm p)) := by
  simp_rw [← h.inl_betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm p) = .inr C ∧ ¬H.IsPositiveCrossing (H.betaNext.symm p)
  · exact Or.inl ⟨hu.1, hu.2, H.handleSlideBetaNext_symm_inl_eq_inr hp hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inl_eq_inl hp hu⟩

/-- The labels on the two sides of the `β`-arc ending at the copy of a positive crossing on `C`
after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inr {q : {q // H.alpha q = .inr C}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext C).symm (.inr q)) =
        (if q = H.circleNext C c then .inr c else .inl (H.betaLeft (H.betaNext.symm q))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext C).symm (.inr q)) =
        .inl (H.betaRight (H.betaNext.symm q)) := by
  simp_rw [← Subtype.coe_inj, ← h.inl_betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm q) = .inr C ∧ ¬H.IsPositiveCrossing (H.betaNext.symm q)
  · exact Or.inl ⟨hu.1, hu.2, H.handleSlideBetaNext_symm_inr_eq_inr hq hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inr_eq_inl hq hu⟩

/-- The regions meet consistently at a point of `C` after the slide: its corners on the side of
the copy are strips. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl_of_alpha_eq {p : Point}
    (hpC : H.alpha p = .inr C) :
    HeegaardRegionSystem.IsCrossingCompatible (H.handleSlideAlphaNext a c)
      (H.handleSlideAlphaLeft c) (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext C)
      (H.handleSlideBetaLeft a c) (H.handleSlideBetaRight a c) (.inl (.inl p)) (.inl p) := by
  rw [HeegaardRegionSystem.isCrossingCompatible_iff]
  have hpa := h.inl_ne_alphaNext hpC
  rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
    handleSlideAlphaLeft_inl, H.handleSlideAlphaRight_inl_alphaNext_symm_inl hpC,
    handleSlideAlphaRight_inl_inl]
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
    have hpc : p ≠ H.circleNext C c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    rw [hl, hr, H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hpC hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hpC hpos]
    obtain ⟨h₁, -, h₃, -⟩ :=
      (HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible p)).resolve_left
        fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    simp only [hpc, ↓reduceIte, h₁, h₃, and_self]

/-- The regions meet consistently at every old point after the slide. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl (p : Point) :
    HeegaardRegionSystem.IsCrossingCompatible (H.handleSlideAlphaNext a c)
      (H.handleSlideAlphaLeft c) (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext C)
      (H.handleSlideBetaLeft a c) (H.handleSlideBetaRight a c) (.inl (.inl p)) (.inl p) := by
  by_cases hpC : H.alpha p = .inr C
  · exact h.isCrossingCompatible_inl_of_alpha_eq hpC
  rw [HeegaardRegionSystem.isCrossingCompatible_iff]
  have hpC' : ¬(H.alpha p = .inr C ∧ H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpC'' : ¬(H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpc : p ≠ H.circleNext C c := fun e => hpC (e ▸ (H.circleNext C c).property)
  have hcurve : H.alphaCurve (.inl p) ≠ .inr C := by simpa using hpC
  obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inl hpC'
  rw [hl, hr, H.handleSlideBetaRight_inl hpC'']
  simp only [hpc, ↓reduceIte]
  by_cases hpa : (.inl p : Point ⊕ Arc) = H.alphaNext a
  · -- The corner of `R` at the end of the segment starting at `a` now belongs to the bigon.
    left
    have hp : p = H.betaNext.symm (H.circleNext C c) :=
      Sum.inl_injective (hpa.trans h.alphaNext_eq)
    obtain ⟨-, h₂, h₃, h₄⟩ := H.isPositiveCrossing_iff.1 (hp ▸ h.isPositiveCrossing_start)
    rw [hpa, Equiv.symm_apply_apply] at h₂
    rw [hpa] at h₃ h₄
    rw [H.handleSlideBetaLeft_inl_of_inl_eq hpC hpa, hpa, handleSlideAlphaNext_symm_inl_alphaNext,
      handleSlideAlphaLeft_inr_circleNext, handleSlideAlphaRight_inr, Equiv.symm_apply_apply,
      handleSlideRightRegion_self, handleSlideAlphaLeft_inl,
      H.handleSlideAlphaRight_inl_of_alphaCurve_ne (hpa ▸ hcurve)]
    exact ⟨rfl, by rw [h₂], by rw [h₃], by rw [h₄]⟩
  · -- Any other old point keeps its corners.
    rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
      handleSlideAlphaLeft_inl,
      H.handleSlideAlphaRight_inl_of_alphaCurve_ne (v := H.alphaNext.symm (.inl p))
        (by simpa using hcurve),
      H.handleSlideAlphaRight_inl_of_alphaCurve_ne hcurve, H.handleSlideBetaLeft_inl hpC'' hpa]
    simpa only [Sum.inl.injEq] using
      HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-- The region to the left of the segment of the slid curve ending at the copy of a point `q` of
`C` is the old region to the right of the segment of `C` starting at `q`. -/
theorem IsHandleSlideArc.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = .inr C}) :
    H.handleSlideAlphaLeft c ((H.handleSlideAlphaNext a c).symm (.inr q)) =
      .inl (H.alphaRight (.inl q)) := by
  by_cases hqc : q = c
  · subst hqc
    rw [handleSlideAlphaNext_symm_inr_self, handleSlideAlphaLeft_inl, h.alphaRight_eq_alphaLeft]
  · have hσ : H.circleNext C q ≠ H.circleNext C c := fun e => hqc ((H.circleNext C).injective e)
    rw [H.handleSlideAlphaNext_symm_inr_of_ne hqc, H.handleSlideAlphaLeft_inr_of_ne hσ,
      Equiv.symm_apply_apply]

/-- The region to the right of the segment of the slid curve ending at the copy of a point `q` of
`C` is the strip along the segment of `C` starting at `q`. -/
theorem IsHandleSlideArc.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = .inr C}) :
    H.handleSlideAlphaRight a c ((H.handleSlideAlphaNext a c).symm (.inr q)) =
      H.handleSlideRightRegion a c q := by
  by_cases hqc : q = c
  · subst hqc
    rw [handleSlideAlphaNext_symm_inr_self,
      H.handleSlideAlphaRight_inl_of_alphaCurve_ne h.alphaCurve_ne, handleSlideRightRegion_self]
  · rw [H.handleSlideAlphaNext_symm_inr_of_ne hqc, handleSlideAlphaRight_inr,
      Equiv.symm_apply_apply]

/-- The regions meet consistently at every copy after the slide. The copy runs against `C`, so a
positive crossing of `C` gives a negative crossing of the slid curve and conversely. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inr (q : {q // H.alpha q = .inr C}) :
    HeegaardRegionSystem.IsCrossingCompatible (H.handleSlideAlphaNext a c)
      (H.handleSlideAlphaLeft c) (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext C)
      (H.handleSlideBetaLeft a c) (H.handleSlideBetaRight a c) (.inr q) (.inr q) := by
  rw [HeegaardRegionSystem.isCrossingCompatible_iff,
    h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]
  by_cases hpos : H.IsPositiveCrossing q
  · right
    obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inr hpos
    rw [hl, hr, H.handleSlideBetaLeft_inr_of_isPositiveCrossing hpos,
      H.handleSlideBetaRight_inr_of_isPositiveCrossing hpos]
    obtain ⟨-, h₂, -, h₄⟩ := H.isPositiveCrossing_iff.1 hpos
    refine ⟨by rw [h₄], rfl, ?_, rfl⟩
    by_cases hqσ : q = H.circleNext C c
    · subst hqσ
      simp only [↓reduceIte]
      exact H.handleSlideAlphaLeft_inr_circleNext c
    · rw [H.handleSlideAlphaLeft_inr_of_ne hqσ, H.inl_circleNext_symm, h₂]
      simp [hqσ]
  · left
    have hqσ : q ≠ H.circleNext C c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    obtain ⟨-, h₂, -, h₄⟩ :=
      (HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
        fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    rw [H.handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing hpos,
      H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing q.property hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing q.property hpos,
      H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hpos,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hpos,
      H.handleSlideAlphaLeft_inr_of_ne hqσ, H.inl_circleNext_symm, h₂, h₄]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every region of the new diagram lies on a side of a segment or of a `β`-arc, or beside the
boundary: the old regions where they did before, or where their old side has moved, the strips along
the segments of `C` and the bigon cut off from `R`. -/
private theorem IsHandleSlideArc.exists_handleSlide_label_eq
    (r : Region ⊕ {q // H.alpha q = .inr C}) :
    (∃ x, H.handleSlideAlphaLeft c x = r ∨ H.handleSlideAlphaRight a c x = r) ∨
      (∃ y, H.handleSlideBetaLeft a c y = r ∨ H.handleSlideBetaRight a c y = r) ∨
        ∃ i, (.inl (H.borderRegion i) : Region ⊕ {q // H.alpha q = .inr C}) = r := by
  rcases r with r | q
  · rcases H.regionCovered r with ⟨v, hv | hv⟩ | ⟨p, hp | hp⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨.inl v, Or.inl (by rw [handleSlideAlphaLeft_inl, hv])⟩
    · rcases v with p | e
      · by_cases hpC : H.alpha p = .inr C
        · by_cases hpc : p = c
          · subst hpc
            refine Or.inl ⟨.inl a, Or.inl ?_⟩
            rw [handleSlideAlphaLeft_inl, ← h.alphaRight_eq_alphaLeft, hv]
          · have hσ : H.circleNext C ⟨p, hpC⟩ ≠ H.circleNext C c := fun e =>
              hpc (congrArg Subtype.val ((H.circleNext C).injective e))
            refine Or.inl ⟨.inr (H.circleNext C ⟨p, hpC⟩), Or.inl ?_⟩
            rw [H.handleSlideAlphaLeft_inr_of_ne hσ, Equiv.symm_apply_apply, hv]
        · refine Or.inl ⟨.inl (.inl p), Or.inr ?_⟩
          rw [handleSlideAlphaRight_inl_inl, H.handleSlideRightRegion_of_alpha_ne hpC, hv]
      · exact Or.inl ⟨.inl (.inr e), Or.inr (by rw [handleSlideAlphaRight_inl_inr, hv])⟩
    · by_cases hpC : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p
      · refine Or.inr (Or.inl ⟨.inr ⟨p, hpC.1⟩, Or.inl ?_⟩)
        rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      by_cases hpa : (.inl p : Point ⊕ Arc) = H.alphaNext a
      · have hp' : p = H.betaNext.symm (H.circleNext C c) :=
          Sum.inl_injective (hpa.trans h.alphaNext_eq)
        obtain ⟨h₁, -⟩ := H.isPositiveCrossing_iff.1 (hp' ▸ h.isPositiveCrossing_start)
        refine Or.inl ⟨.inl a, Or.inl ?_⟩
        rw [handleSlideAlphaLeft_inl, ← hp, ← h₁, hpa, Equiv.symm_apply_apply]
      · exact Or.inr (Or.inl ⟨.inl p, Or.inl (by rw [H.handleSlideBetaLeft_inl hpC hpa, hp])⟩)
    · by_cases hpC : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p
      · refine Or.inr (Or.inl ⟨.inr ⟨p, hpC.1⟩, Or.inr ?_⟩)
        rw [H.handleSlideBetaRight_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      · exact Or.inr (Or.inl ⟨.inl p, Or.inr (by rw [H.handleSlideBetaRight_inl hpC, hp])⟩)
    · exact Or.inr (Or.inr ⟨i, by rw [hi]⟩)
  · by_cases hqc : q = c
    · subst hqc
      exact Or.inl ⟨.inr (H.circleNext C q), Or.inl (H.handleSlideAlphaLeft_inr_circleNext q)⟩
    · refine Or.inl ⟨.inl (.inl q), Or.inr ?_⟩
      rw [handleSlideAlphaRight_inl_inl,
        H.handleSlideRightRegion_of_ne q.property (fun e => hqc (Subtype.ext e))]

end Crossing

/-! ### The diagram after the handle slide -/

section HandleSlide

/-- Crossing compatibility of labels on the `α`-nodes, transported along an equivalence of the
nodes. -/
private theorem isCrossingCompatible_permCongr {A A' B R : Type*} (e : A ≃ A')
    (σ : Equiv.Perm A) (aL aR : A → R) (bN : Equiv.Perm B) (bL bR : B → R) (a₀ : A') (b₀ : B) :
    HeegaardRegionSystem.IsCrossingCompatible (e.permCongr σ) (aL ∘ e.symm) (aR ∘ e.symm) bN bL
        bR a₀ b₀ ↔
      HeegaardRegionSystem.IsCrossingCompatible σ aL aR bN bL bR (e.symm a₀) b₀ := by
  simp only [HeegaardRegionSystem.isCrossingCompatible_iff, Equiv.permCongr_def,
    Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

variable {C : AlphaCircle} [DecidableEq Point] [DecidableEq Arc] [Finite Point]
  {a : Point ⊕ Arc} {c : {q : Point // H.alpha q = .inr C}}

variable {H} in
/-- **The handle slide along a handle slide arc.** Slide the `α`-curve through the node `a`, an
`α`-arc or an `α`-circle, over the `α`-circle `C` through `c`, along an arc from the segment
starting at `a` to the segment starting at `c` through the region `R` to the left of the first and
to the right of the second. The new curve passes through the old points of the curve of `a` and
through the copies `Sum.inr q` of the points `q` of `C`, and `C` and the other curves are
unchanged. The strip along the segment of `C` starting at `q` is the new region `Sum.inr q`, except
that the strip along the segment starting at `c` joins the region to the right of the segment
starting at `a`; `R` loses to the band the bigon `Sum.inr c` beyond the arc. The slide takes place
in the interior of the surface: the ends of the arcs, the regions beside the boundary and so the
pointed matched circle are unchanged. -/
noncomputable def handleSlide (h : H.IsHandleSlideArc a c) :
    BorderedHeegaardRegionSystem g n Arc AlphaCircle (Point ⊕ {q // H.alpha q = .inr C})
      (Region ⊕ {q // H.alpha q = .inr C}) where
  alpha := Sum.elim H.alpha fun _ => H.alphaCurve a
  beta := Sum.elim H.beta (H.beta ∘ Subtype.val)
  arcEnd := H.arcEnd
  alphaNext := (Equiv.sumRightComm _ _ _).permCongr (H.handleSlideAlphaNext a c)
  alphaNext_isCycleOn i := by
    have hc := (H.handleSlideAlphaNext_isCycleOn a c i).permCongr (Equiv.sumRightComm _ _ _)
    rw [Equiv.image_eq_preimage_symm] at hc
    convert hc using 1
    ext ((p | q) | e) <;> simp
  betaNext := H.handleSlideBetaNext C
  betaNext_isCycleOn := H.handleSlideBetaNext_isCycleOn
  alphaLeft := H.handleSlideAlphaLeft c ∘ (Equiv.sumRightComm _ _ _).symm
  alphaRight := H.handleSlideAlphaRight a c ∘ (Equiv.sumRightComm _ _ _).symm
  betaLeft := H.handleSlideBetaLeft a c
  betaRight := H.handleSlideBetaRight a c
  borderRegion := Sum.inl ∘ H.borderRegion
  crossingCompatible x := by
    rw [isCrossingCompatible_permCongr]
    rcases x with p | q
    · exact h.isCrossingCompatible_inl p
    · exact h.isCrossingCompatible_inr q
  alphaLeft_inr e := by simp [H.alphaLeft_inr]
  alphaRight_inr e := by simp [H.alphaRight_inr]
  alphaLeft_symm_inr e := by
    simp only [Function.comp_apply, Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    simp [H.handleSlideAlphaNext_symm_inl_of_ne (h.inr_ne_alphaNext e), H.alphaLeft_symm_inr]
  alphaRight_symm_inr e := by
    simp only [Function.comp_apply, Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    simp [H.handleSlideAlphaNext_symm_inl_of_ne (h.inr_ne_alphaNext e),
      H.handleSlideAlphaRight_inl_of_alphaCurve_ne (v := H.alphaNext.symm (.inr e)) (by simp),
      H.alphaRight_symm_inr]
  borderRegion_last := by simp [H.borderRegion_last]
  regionCovered r := by
    rcases h.exists_handleSlide_label_eq r with ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨Equiv.sumRightComm _ _ _ x, by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx⟩
    · exact Or.inr (Or.inl ⟨y, hy⟩)
    · exact Or.inr (Or.inr ⟨i, hi⟩)

variable {H} (h : H.IsHandleSlideArc a c)

/-- The copies of the points of `C` lie on the slid curve. -/
@[simp]
theorem handleSlide_alpha : (H.handleSlide h).alpha = Sum.elim H.alpha fun _ => H.alphaCurve a :=
  (rfl)

/-- The copy of a point lies on its `β`-circle. -/
@[simp]
theorem handleSlide_beta : (H.handleSlide h).beta = Sum.elim H.beta (H.beta ∘ Subtype.val) :=
  (rfl)

/-- The ends of the arcs on the boundary are unchanged. -/
@[simp]
theorem handleSlide_arcEnd : (H.handleSlide h).arcEnd = H.arcEnd :=
  (rfl)

@[simp]
theorem handleSlide_alphaNext :
    (H.handleSlide h).alphaNext =
      (Equiv.sumRightComm _ _ _).permCongr (H.handleSlideAlphaNext a c) :=
  (rfl)

@[simp]
theorem handleSlide_betaNext : (H.handleSlide h).betaNext = H.handleSlideBetaNext C :=
  (rfl)

@[simp]
theorem handleSlide_alphaLeft :
    (H.handleSlide h).alphaLeft = H.handleSlideAlphaLeft c ∘ (Equiv.sumRightComm _ _ _).symm :=
  (rfl)

@[simp]
theorem handleSlide_alphaRight :
    (H.handleSlide h).alphaRight =
      H.handleSlideAlphaRight a c ∘ (Equiv.sumRightComm _ _ _).symm :=
  (rfl)

@[simp]
theorem handleSlide_betaLeft : (H.handleSlide h).betaLeft = H.handleSlideBetaLeft a c :=
  (rfl)

@[simp]
theorem handleSlide_betaRight : (H.handleSlide h).betaRight = H.handleSlideBetaRight a c :=
  (rfl)

/-- The regions beside the boundary are unchanged. -/
@[simp]
theorem handleSlide_borderRegion : (H.handleSlide h).borderRegion = Sum.inl ∘ H.borderRegion :=
  (rfl)

/-- The matching of the boundary points is unchanged. -/
@[simp]
theorem handleSlide_matching : (H.handleSlide h).matching = H.matching := by
  ext i
  obtain ⟨e, rfl⟩ := H.arcEnd.surjective i
  have h₁ := (H.handleSlide h).matching_arcEnd_inl
  have h₂ := (H.handleSlide h).matching_arcEnd_inr
  rw [handleSlide_arcEnd] at h₁ h₂
  rcases e with a | a <;> simp [h₁, h₂]

/-! ### Generators -/

/-- A generator of the original diagram is a generator of the diagram after the handle slide,
using none of the copies of the points of `C`. -/
def handleSlideGenerator (x : H.Generator) : (H.handleSlide h).Generator where
  point j := .inl (x.point j)
  beta_point j := by simp
  alpha_comp_point_injective := by simpa [comp_def] using x.alpha_comp_point_injective
  exists_alpha_point_eq_inr C' := by simpa using x.exists_alpha_point_eq_inr C'

/-- The point of `H.handleSlideGenerator h x` on the `β`-circle `j` is that of `x`. -/
@[simp]
theorem handleSlideGenerator_point (x : H.Generator) (j : Fin g) :
    (H.handleSlideGenerator h x).point j = .inl (x.point j) :=
  (rfl)

theorem handleSlideGenerator_injective : Injective (H.handleSlideGenerator h) := by
  intro x y hxy
  refine BorderedHeegaardIntersectionSystem.Generator.ext (funext fun j => ?_)
  simpa using congrArg (fun z : (H.handleSlide h).Generator => z.point j) hxy

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem handleSlideGenerator_inj {x y : H.Generator} :
    H.handleSlideGenerator h x = H.handleSlideGenerator h y ↔ x = y :=
  (H.handleSlideGenerator_injective h).eq_iff

/-- An old generator occupies the same `α`-arcs in the new diagram. -/
@[simp]
theorem occupied_handleSlideGenerator (x : H.Generator) :
    (H.handleSlide h).occupied (H.handleSlideGenerator h x) = H.occupied x := by
  ext e
  simp

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
copies. -/
@[simp]
theorem generatorChain_handleSlideGenerator (x : H.Generator) :
    (H.handleSlide h).generatorChain (H.handleSlideGenerator h x) =
      Sum.elim (H.generatorChain x) 0 := by
  ext (q | q) <;> simp

end HandleSlide

end BorderedHeegaardRegionSystem

end TauCeti
