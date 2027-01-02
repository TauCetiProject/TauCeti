/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Nice
public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
import TauCeti.GroupTheory.Perm.Cycle.Invariant

/-!
# Domains, periodic domains and admissibility after a handle slide

Slide the `α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c` along an arc through
the region `R` to the left of the `α`-arc starting at `a`, as described by
`TauCeti.HeegaardRegionSystem.IsHandleSlideArc`, and write `D` for the region to the right of
that arc. This file compares the domains of the diagram
`TauCeti.HeegaardRegionSystem.handleSlide` with those of the original diagram, and shows that
the slide preserves weak admissibility, the Maslov index of domains between old generators, and
weak and strong admissibility at an old generator. Handle slides are among the elementary moves
connecting two Heegaard diagrams of the same three-manifold, and these statements keep track of
the domains and of admissibility along such a move.

**Generators.** Every old generator is a generator of the new diagram, using none of the copies
of the points of `α₂` (`TauCeti.HeegaardRegionSystem.handleSlideGenerator`).

**Transport of domains.** A domain `E` of the old diagram is transported
(`TauCeti.HeegaardRegionSystem.handleSlideDomain`) to the domain with the same multiplicities
on the old region labels, the multiplicity `E(R)` on the bigon `Sum.inr c` cut off from `R`, and
`E(R_q) - ∂E(a)` on the strip `Sum.inr q` along the `α₂`-arc starting at `q ≠ c`, where `R_q` is
the old region to the right of that arc and `∂E(a) = E(R) - E(D)` is the coefficient of the
`α`-part of `∂E` on the `α`-arc starting at `a`. The strip along the arc starting at `c` belongs
to `D`, whose multiplicity `E(D) = E(R) - ∂E(a)` follows the same rule, since `R` is to the
right of that arc.

The boundary of a transported domain is computed from the old one. Its `α`-part has the old
coefficients off `α₂`, the old coefficients plus `∂E(a)` on the arcs of `α₂`, and `∂E(a)` on
every copied arc of the band sum `α₁'`
(`TauCeti.HeegaardRegionSystem.alphaBoundary_handleSlide_handleSlideDomain`); in homology,
`α₁' = α₁ + α₂`. Its `β`-part is the old `β`-part on the subdivided `β`-arcs
(`TauCeti.HeegaardRegionSystem.betaBoundary_handleSlide_handleSlideDomain`). So:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them in the old diagram
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`): a domain without corners at
  the copies has the same `α`-coefficient on all the copied arcs, which fixes its multiplicities
  on the bigon and on the strips
  (`TauCeti.HeegaardRegionSystem.eq_handleSlideDomain_of_alphaArcBoundary`);
* the periodic domains of the two diagrams correspond under transport
  (`TauCeti.HeegaardRegionSystem.mem_periodicDomains_handleSlide_iff`,
  `TauCeti.HeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`);
* with Euler characteristic one for the bigon and the strips, as in
  `TauCeti.HeegaardRegionSystem.IsNice.handleSlide`, the Euler measure of a transported domain
  gains `∂E(a)`, the four corners of each strip bringing it in, while the point measure at each
  old generator loses `∂E(a) / 2` at its point of `α₂`. So a transported domain between old
  generators has the Maslov index of the original one
  (`TauCeti.HeegaardRegionSystem.maslovIndex_handleSlide_handleSlideDomain`), and the periodic
  Maslov indices at old generators are unchanged
  (`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_handleSlide`).

Every periodic domain of the new diagram restricts to one of the old diagram, with the same
coefficients on the old region labels, so weak admissibility, and weak and strong admissibility
at an old generator, all pass to the new diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlide`,
`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.handleSlide`,
`TauCeti.HeegaardRegionSystem.StronglyAdmissible.handleSlide`), and the relative grading of two old
generators is unchanged (`TauCeti.HeegaardRegionSystem.coe_relativeGrading_handleSlide`,
`TauCeti.HeegaardRegionSystem.relativeGrading_handleSlide`). As for finger moves, the argument does
not run backwards: the coefficient `P(R_q) - ∂P(a)` of a transported periodic domain on a strip
can be negative while its old coefficients are not.

**Corners.** The corners along the `α`-curves of any domain of the new diagram at a point of `α₂`,
at `alphaNext a` and at a copy are read off from its multiplicities
(`TauCeti.HeegaardRegionSystem.alphaArcBoundary_alphaBoundary_handleSlide_inl_of_alpha_eq`,
`TauCeti.HeegaardRegionSystem.alphaArcBoundary_alphaBoundary_handleSlide_inl_alphaNext`,
`TauCeti.HeegaardRegionSystem.alphaArcBoundary_alphaBoundary_handleSlide_inr`). Those at the copies
add up to the difference between its multiplicities on what is left of `R` and on the bigon
(`TauCeti.HeegaardRegionSystem.sum_alphaArcBoundary_alphaBoundary_handleSlide_inr`), so a domain
from an old generator to one using a copy has multiplicity on the bigon one less than on `R`
(`TauCeti.HeegaardRegionSystem.IsDomainBetween.handleSlide_inr_self_add_one`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.handleSlideGenerator`: an old generator in the new diagram.
* `TauCeti.HeegaardRegionSystem.handleSlideDomain`: the transport of domains.
* `TauCeti.HeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`: the periodic domains of the two
  diagrams are identified by transport.

## Main results

* `TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`: domains between old generators.
* `TauCeti.HeegaardRegionSystem.mem_periodicDomains_handleSlide_iff`: periodic domains.
* `TauCeti.HeegaardRegionSystem.maslovIndex_handleSlide_handleSlideDomain` and
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_handleSlide`: Maslov indices are unchanged.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlide`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.handleSlide` and
  `TauCeti.HeegaardRegionSystem.StronglyAdmissible.handleSlide`: admissibility is preserved.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_handleSlide` and
  `TauCeti.HeegaardRegionSystem.relativeGrading_handleSlide`: the relative grading of old
  generators is unchanged.
* `TauCeti.HeegaardRegionSystem.sum_alphaArcBoundary_alphaBoundary_handleSlide_inr`: the corners of
  a domain at the copies.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §4.2 (admissibility) and §7.3 (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides).
-/

public section

open Function

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Generator

variable [DecidableEq Point] {a c : Point} {H} (h : H.IsHandleSlideArc a c)

/-- A generator of the original diagram is a generator of the diagram after the handle slide,
using none of the copies of the points of `α₂`. -/
def handleSlideGenerator (x : H.Generator) : (H.handleSlide h).Generator :=
  ⟨x.1, fun i => ⟨Sum.inl (x.2 i), by simp⟩⟩

@[simp]
theorem handleSlideGenerator_fst (x : H.Generator) : (handleSlideGenerator h x).1 = x.1 :=
  (rfl)

/-- The intersection point of `handleSlideGenerator h x` on the `α`-curve `i` is that of `x`. -/
@[simp]
theorem handleSlideGenerator_val (x : H.Generator) (i : Fin n) :
    ((handleSlideGenerator h x).2 i : Point ⊕ {q // H.alpha q = H.alpha c}) =
      Sum.inl (x.2 i : Point) :=
  (rfl)

theorem handleSlideGenerator_injective : Injective (handleSlideGenerator h) := by
  intro x y hxy
  refine H.point_injective (funext fun i => ?_)
  have hi := congrArg
    (fun g : (H.handleSlide h).Generator => (g.2 i : Point ⊕ {q // H.alpha q = H.alpha c})) hxy
  simpa using hi

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem handleSlideGenerator_inj {x y : H.Generator} :
    handleSlideGenerator h x = handleSlideGenerator h y ↔ x = y :=
  (handleSlideGenerator_injective h).eq_iff

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
copies. -/
@[simp]
theorem generatorChain_handleSlideGenerator (x : H.Generator) :
    (H.handleSlide h).generatorChain (handleSlideGenerator h x) =
      Sum.elim (H.generatorChain x) 0 := by
  ext (q | q) <;> simp [HeegaardIntersectionSystem.generatorChain_apply, handleSlideGenerator]

end Generator

section Domain

variable [DecidableEq Point] (a c : Point)

/-- **The transport of domains along the handle slide.** A domain `E` of the original diagram
becomes the domain with the same multiplicities on the old region labels, the multiplicity `E(R)`
of the region `R = H.alphaLeft a` on the bigon `Sum.inr c` cut off from it, and
`E(R_q) - ∂E(a)` on the strip `Sum.inr q` along the `α₂`-arc starting at `q ≠ c`, where
`R_q = H.alphaRight q` is the old region to the right of that arc and
`∂E(a) = H.alphaBoundary E a` is the coefficient of the `α`-part of `∂E` on the `α`-arc starting
at `a`. These are the multiplicities for which the boundary of the transported domain has no
corners at the copies: its `α`-part has the coefficient `∂E(a)` on every copied arc of `α₁'`. -/
def handleSlideDomain : (Region → ℤ) →+ (Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) where
  toFun E := Sum.elim E fun q =>
    if q.val = c then E (H.alphaLeft a) else E (H.alphaRight q) - H.alphaBoundary E a
  map_zero' := by
    ext (r | q)
    · rfl
    · simp
  map_add' E F := by
    ext (r | q)
    · rfl
    · simp only [Sum.elim_inr, Pi.add_apply, map_add]
      split_ifs <;> ring

@[simp]
theorem handleSlideDomain_inl (E : Region → ℤ) (r : Region) :
    H.handleSlideDomain a c E (Sum.inl r) = E r :=
  (rfl)

/-- The bigon cut off from `R` carries the multiplicity of `R`. -/
@[simp]
theorem handleSlideDomain_inr_self (E : Region → ℤ) :
    H.handleSlideDomain a c E (Sum.inr ⟨c, rfl⟩) = E (H.alphaLeft a) := by
  simp [handleSlideDomain]

variable {a c} in
/-- The strip along the `α₂`-arc starting at `q ≠ c` carries the old multiplicity to the right of
that arc minus the coefficient of `∂E` on the `α`-arc starting at `a`. -/
@[simp]
theorem handleSlideDomain_inr_of_ne (E : Region → ℤ) {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ c) :
    H.handleSlideDomain a c E (Sum.inr q) = E (H.alphaRight q) - H.alphaBoundary E a := by
  simp [handleSlideDomain, hq]

/-- Restricting a transported domain to the old regions recovers it. -/
@[simp]
theorem handleSlideDomain_comp_inl (E : Region → ℤ) : H.handleSlideDomain a c E ∘ Sum.inl = E :=
  (rfl)

theorem handleSlideDomain_injective : Injective (H.handleSlideDomain a c) :=
  fun E F hEF => by simpa using congrArg (· ∘ Sum.inl) hEF

variable {H a c} (h : H.IsHandleSlideArc a c)
include h

/-- The region to the right of the `α₂`-arc starting at `q` after the slide, the strip along that
arc or, for `q = c`, the region `D`, carries the old multiplicity to the right of that arc minus
the coefficient of `∂E` on the `α`-arc starting at `a`. -/
theorem handleSlideDomain_handleSlideRightRegion (E : Region → ℤ) {q : Point}
    (hq : H.alpha q = H.alpha c) :
    H.handleSlideDomain a c E (H.handleSlideRightRegion a c q) =
      E (H.alphaRight q) - H.alphaBoundary E a := by
  by_cases hqc : q = c
  · subst hqc
    simp [h.alphaRight_eq_alphaLeft]
  · simp [H.handleSlideRightRegion_of_ne hq hqc, hqc]

/-- The region to the left of the copied arc ending at the copy of `q`, the bigon cut off from `R`
for `q = alphaNext c` and the old region to the right of the `α₂`-arc ending at `q` otherwise,
carries the old multiplicity to the right of the `α₂`-arc ending at `q`. -/
theorem handleSlideDomain_handleSlideAlphaLeft_inr (E : Region → ℤ)
    (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideDomain a c E (H.handleSlideAlphaLeft c (Sum.inr q)) =
      E (H.alphaRight (H.alphaNext.symm q)) := by
  by_cases hqσ : q.val = H.alphaNext c
  · obtain ⟨q, hq⟩ := q
    simp only at hqσ
    subst hqσ
    simp [h.alphaRight_eq_alphaLeft]
  · simp [H.handleSlideAlphaLeft_inr_of_ne hqσ]

/-- The `α`-part of the boundary of a transported domain: the old coefficients on the old arcs off
`α₂`, the old coefficients plus that of the `α`-arc starting at `a` on the arcs of `α₂`, and the
coefficient of the `α`-arc starting at `a` on every copied arc of `α₁'`. -/
theorem alphaBoundary_handleSlide_handleSlideDomain (E : Region → ℤ) :
    (H.handleSlide h).alphaBoundary (H.handleSlideDomain a c E) =
      Sum.elim (fun p => H.alphaBoundary E p +
        if H.alpha p = H.alpha c then H.alphaBoundary E a else 0) fun _ => H.alphaBoundary E a := by
  ext (p | q)
  · by_cases hp : H.alpha p = H.alpha c
    · rw [alphaBoundary_apply, handleSlide_alphaLeft, handleSlide_alphaRight,
        handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl, handleSlideDomain_inl,
        handleSlideDomain_handleSlideRightRegion h E hp]
      simp only [Sum.elim_inl, hp, ↓reduceIte, alphaBoundary_apply]
      ring
    · simp [hp]
  · have hq : H.alpha (H.alphaNext.symm q) = H.alpha c := by simp [q.property]
    rw [alphaBoundary_apply, handleSlide_alphaLeft, handleSlide_alphaRight,
      handleSlideAlphaRight_inr, handleSlideDomain_handleSlideRightRegion h E hq, Sum.elim_inr,
      handleSlideDomain_handleSlideAlphaLeft_inr h E q]
    ring

open scoped Classical in
/-- The `β`-part of the boundary of a transported domain is the old one, read along the
subdivided `β`-arcs: the copy of a point `q` of `α₂` cuts the old `β`-arc through `q` on the side
of the strips, the one ending at `q` when the crossing at `q` is positive and the one starting at
`q` otherwise, and both pieces carry its old coefficient. -/
theorem betaBoundary_handleSlide_handleSlideDomain (E : Region → ℤ) :
    (H.handleSlide h).betaBoundary (H.handleSlideDomain a c E) =
      Sum.elim (H.betaBoundary E) fun q : {q // H.alpha q = H.alpha c} =>
        if H.IsPositiveCrossing q then H.betaBoundary E (H.betaNext.symm q)
        else H.betaBoundary E q := by
  ext (p | q)
  · rw [betaBoundary_apply, handleSlide_betaLeft, handleSlide_betaRight, Sum.elim_inl,
      betaBoundary_apply]
    by_cases hA : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
    · -- At a negative crossing on `α₂` the new `β`-arc runs between the two strips at `p`.
      have hA' : H.alpha (H.alphaNext.symm p) = H.alpha c := by simp [hA.1]
      obtain ⟨-, h₂, -, h₄⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible p)).resolve_left
        fun h' => hA.2 (H.isPositiveCrossing_iff.2 h')
      rw [H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hA.1 hA.2,
        H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hA.1 hA.2,
        handleSlideDomain_handleSlideRightRegion h E hA.1,
        handleSlideDomain_handleSlideRightRegion h E hA', ← h₂, ← h₄]
      ring
    · by_cases hpa : p = H.alphaNext a
      · -- The `β`-arc starting at `alphaNext a` has the bigon cut off from `R` on its left.
        subst hpa
        obtain ⟨h₁, -⟩ := H.isPositiveCrossing_iff.1 h.isPositiveCrossing_start
        rw [Equiv.symm_apply_apply] at h₁
        rw [handleSlideBetaLeft_inl_alphaNext _ h.alpha_ne, H.handleSlideBetaRight_inl hA,
          handleSlideDomain_inr_self, handleSlideDomain_inl, h₁]
      · rw [H.handleSlideBetaLeft_inl hA hpa, H.handleSlideBetaRight_inl hA, handleSlideDomain_inl,
          handleSlideDomain_inl]
  · rw [betaBoundary_apply, handleSlide_betaLeft, handleSlide_betaRight, Sum.elim_inr]
    by_cases hpos : H.IsPositiveCrossing q
    · -- At a positive crossing on `α₂` the new `β`-arc from the copy runs between the strips.
      have hq : H.alpha (H.alphaNext.symm q) = H.alpha c := by simp [q.property]
      obtain ⟨-, h₂, -, h₄⟩ := H.isPositiveCrossing_iff.1 hpos
      rw [H.handleSlideBetaLeft_inr_of_isPositiveCrossing hpos,
        H.handleSlideBetaRight_inr_of_isPositiveCrossing hpos,
        handleSlideDomain_handleSlideRightRegion h E hq,
        handleSlideDomain_handleSlideRightRegion h E q.property, betaBoundary_apply, ← h₂, ← h₄]
      simp only [hpos, ↓reduceIte]
      ring
    · rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hpos,
        H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hpos, handleSlideDomain_inl,
        handleSlideDomain_inl]
      simp only [hpos, ↓reduceIte, betaBoundary_apply]

/-- The boundary of a `1`-chain on the `α`-arcs of the new diagram that adds the coefficient `f a`
of the old `α`-arc starting at `a` on the arcs of `α₂` and carries it on the copied arcs of `α₁'`
is the old boundary, with no coefficient at the copies. -/
theorem alphaArcBoundary_handleSlide_sumElim (f : Point → ℤ) :
    (H.handleSlide h).alphaArcBoundary
        (Sum.elim (fun p => f p + if H.alpha p = H.alpha c then f a else 0) fun _ => f a) =
      Sum.elim (H.alphaArcBoundary f) 0 := by
  ext (p | q)
  · by_cases hpa : p = H.alphaNext a
    · subst hpa
      simp [h.alpha_ne]
    · simp [H.handleSlideAlphaNext_symm_inl_of_ne hpa]
  · by_cases hqc : q.val = c
    · obtain ⟨q, hq⟩ := q
      simp only at hqc
      subst hqc
      simp [h.alpha_ne]
    · simp [H.handleSlideAlphaNext_symm_inr_of_ne hqc]

open scoped Classical in
/-- The boundary of a `1`-chain on the `β`-arcs of the new diagram that carries on each piece of a
subdivided `β`-arc the coefficient of that old arc is the old boundary, with no coefficient at the
copies. -/
theorem betaArcBoundary_handleSlide_sumElim (f : Point → ℤ) :
    (H.handleSlide h).betaArcBoundary
        (Sum.elim f fun q : {q // H.alpha q = H.alpha c} =>
          if H.IsPositiveCrossing q then f (H.betaNext.symm q) else f q) =
      Sum.elim (H.betaArcBoundary f) 0 := by
  ext (p | q)
  · rw [betaArcBoundary_apply, handleSlide_betaNext, Sum.elim_inl, Sum.elim_inl,
      betaArcBoundary_apply]
    by_cases hp : H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p
    · rw [H.handleSlideBetaNext_symm_inl_of_isPositiveCrossing hp.1 hp.2, Sum.elim_inr]
      simp only [hp.2, ↓reduceIte]
    · by_cases hτ : H.alpha (H.betaNext.symm p) = H.alpha c ∧
          ¬H.IsPositiveCrossing (H.betaNext.symm p)
      · rw [H.handleSlideBetaNext_symm_inl_eq_inr hp hτ.1 hτ.2, Sum.elim_inr]
        simp only [hτ.2, ↓reduceIte]
      · rw [H.handleSlideBetaNext_symm_inl_eq_inl hp hτ, Sum.elim_inl]
  · rw [betaArcBoundary_apply, handleSlide_betaNext, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply]
    by_cases hpos : H.IsPositiveCrossing q
    · simp only [hpos, ↓reduceIte]
      by_cases hτ : H.alpha (H.betaNext.symm q) = H.alpha c ∧
          ¬H.IsPositiveCrossing (H.betaNext.symm q)
      · rw [H.handleSlideBetaNext_symm_inr_eq_inr hpos hτ.1 hτ.2, Sum.elim_inr]
        simp only [hτ.2, ↓reduceIte, sub_self]
      · rw [H.handleSlideBetaNext_symm_inr_eq_inl hpos hτ, Sum.elim_inl, sub_self]
    · rw [H.handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing hpos, Sum.elim_inl]
      simp only [hpos, ↓reduceIte, sub_self]

/-- A domain of the new diagram whose boundary has no corner at the copies of the points of `α₂`,
as read along `α₁'`, is the transport of its restriction to the old regions: its `α`-part has the
same coefficient on all the copied arcs as on the `α`-arc starting at `a`, which fixes its
multiplicities on the bigon cut off from `R` and on the strips. -/
theorem eq_handleSlideDomain_of_alphaArcBoundary
    {E : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hα : ∀ q, (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary E)
      (Sum.inr q) = 0) :
    E = H.handleSlideDomain a c (E ∘ Sum.inl) := by
  set f := (H.handleSlide h).alphaBoundary E with hf
  -- The coefficient of `∂E` is the same on every copied arc as on the arc starting at `a`.
  have hfirst : f (Sum.inr ⟨c, rfl⟩) = f (Sum.inl a) := by
    have := hα ⟨c, rfl⟩
    rw [alphaArcBoundary_apply, handleSlide_alphaNext, handleSlideAlphaNext_symm_inr_self,
      sub_eq_zero] at this
    exact this.symm
  have hconst (q : {q // H.alpha q = H.alpha c}) : f (Sum.inr q) = f (Sum.inl a) := by
    rw [← hfirst]
    -- `α₂` is one cycle through `c`, and only the step from the copy of `c` can change the
    -- coefficient.
    have := H.pointFintype
    refine Equiv.Perm.SameCycle.apply_eq_of_forall_ne_apply_eq (f := fun q => f (Sum.inr q))
      (σ := H.alphaNext.subtypePerm fun p => by simp)
      (Equiv.Perm.sameCycle_subtypePerm.2
        ((H.alphaNext_isCycleOn (H.alpha c)).2 q.property rfl))
      ((Equiv.injective _).mem_periodicPts _) (fun q hq => ?_)
    replace hq : q.val ≠ c := fun e => hq (Subtype.ext e)
    have := hα q
    rw [alphaArcBoundary_apply, handleSlide_alphaNext, H.handleSlideAlphaNext_symm_inr_of_ne hq,
      sub_eq_zero] at this
    exact this
  have ha : f (Sum.inl a) = E (Sum.inl (H.alphaLeft a)) - E (Sum.inl (H.alphaRight a)) := by
    simp [hf, H.handleSlideRightRegion_of_alpha_ne h.alpha_ne]
  ext (r | ⟨q, hq⟩)
  · rfl
  -- Read `∂E` along the copied arc ending at the copy of `q`.
  have hσ := hconst ⟨H.alphaNext q, by simp [hq]⟩
  rw [ha] at hσ
  simp only [hf, alphaBoundary_apply, handleSlide_alphaLeft, handleSlide_alphaRight,
    handleSlideAlphaRight_inr, Equiv.symm_apply_apply] at hσ
  by_cases hqc : q = c
  · -- The bigon cut off from `R` lies to the left of that arc.
    subst hqc
    simp only [handleSlideAlphaLeft_inr_alphaNext, handleSlideRightRegion_self] at hσ
    rw [handleSlideDomain_inr_self]
    simp only [comp_apply]
    omega
  · -- The strip along the `α₂`-arc starting at `q` lies to the right of that arc.
    have hne : H.alphaNext q ≠ H.alphaNext c := fun e => hqc (H.alphaNext.injective e)
    simp only [H.handleSlideAlphaLeft_inr_of_ne (q := ⟨H.alphaNext q, by simp [hq]⟩) hne,
      Equiv.symm_apply_apply, H.handleSlideRightRegion_of_ne hq hqc] at hσ
    rw [handleSlideDomain_inr_of_ne _ _ (q := ⟨q, hq⟩) hqc, alphaBoundary_apply]
    simp only [comp_apply]
    omega

variable {x y : H.Generator}

/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_handleSlide_handleSlideDomain_iff {E : Region → ℤ} :
    (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x) (handleSlideGenerator h y)
        (H.handleSlideDomain a c E) ↔ H.IsDomainBetween x y E := by
  rw [isDomainBetween_iff, isDomainBetween_iff, alphaBoundary_handleSlide_handleSlideDomain h,
    betaBoundary_handleSlide_handleSlideDomain h, alphaArcBoundary_handleSlide_sumElim h,
    betaArcBoundary_handleSlide_sumElim h, generatorChain_handleSlideGenerator,
    generatorChain_handleSlideGenerator]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨funext fun q => ?_, funext fun q => ?_⟩ <;> rcases q with q | q <;> simp [h₁, h₂]

/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_handleSlide_iff {E : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ} :
    (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x) (handleSlideGenerator h y) E ↔
      E = H.handleSlideDomain a c (E ∘ Sum.inl) ∧ H.IsDomainBetween x y (E ∘ Sum.inl) := by
  constructor
  · intro hE
    have hEeq := eq_handleSlideDomain_of_alphaArcBoundary h fun q => by
      simpa using congrFun (isDomainBetween_iff.mp hE).1 (Sum.inr q)
    rw [hEeq] at hE
    exact ⟨hEeq, (isDomainBetween_handleSlide_handleSlideDomain_iff h).mp hE⟩
  · rintro ⟨hEeq, hE⟩
    rw [hEeq]
    exact (isDomainBetween_handleSlide_handleSlideDomain_iff h).mpr hE

/-- The `α`- and `β`-parts of the boundary of a transported domain are cycles in the new diagram
exactly when those of the original domain are cycles in the old one. -/
theorem arcBoundary_handleSlide_handleSlideDomain_eq_zero_iff {Q : Region → ℤ} :
    ((H.handleSlide h).alphaArcBoundary
          ((H.handleSlide h).alphaBoundary (H.handleSlideDomain a c Q)) = 0 ∧
        (H.handleSlide h).betaArcBoundary
          ((H.handleSlide h).betaBoundary (H.handleSlideDomain a c Q)) = 0) ↔
      H.alphaArcBoundary (H.alphaBoundary Q) = 0 ∧ H.betaArcBoundary (H.betaBoundary Q) = 0 := by
  rw [alphaBoundary_handleSlide_handleSlideDomain h, betaBoundary_handleSlide_handleSlideDomain h,
    alphaArcBoundary_handleSlide_sumElim h, betaArcBoundary_handleSlide_sumElim h]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simp [h₁], by simp [h₂]⟩

/-- The `α`- and `β`-parts of the boundary of a domain of the new diagram are cycles exactly when
the domain is the transport of its restriction to the old regions and the parts of that restriction
are cycles in the old diagram. -/
theorem arcBoundary_handleSlide_eq_zero_iff {Q : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ} :
    ((H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary Q) = 0 ∧
        (H.handleSlide h).betaArcBoundary ((H.handleSlide h).betaBoundary Q) = 0) ↔
      Q = H.handleSlideDomain a c (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  constructor
  · intro hQ
    have hQeq := eq_handleSlideDomain_of_alphaArcBoundary h fun q => by
      rw [hQ.1]
      rfl
    rw [hQeq] at hQ
    exact ⟨hQeq, (arcBoundary_handleSlide_handleSlideDomain_eq_zero_iff h).mp hQ⟩
  · rintro ⟨hQeq, hQ⟩
    rw [hQeq]
    exact (arcBoundary_handleSlide_handleSlideDomain_eq_zero_iff h).mpr hQ

/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem handleSlideDomain_mem_periodicDomains_handleSlide_iff {Q : Region → ℤ} :
    H.handleSlideDomain a c Q ∈ (H.handleSlide h).periodicDomains ↔ Q ∈ H.periodicDomains := by
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff,
    arcBoundary_handleSlide_handleSlideDomain_eq_zero_iff h, handleSlide_basepoint]
  simp only [comp_apply, handleSlideDomain_inl]

/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_handleSlide_iff {Q : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ} :
    Q ∈ (H.handleSlide h).periodicDomains ↔
      Q = H.handleSlideDomain a c (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff, arcBoundary_handleSlide_eq_zero_iff h,
    and_left_comm, handleSlide_basepoint]
  simp only [comp_apply]

/-- **The periodic domains are unchanged by a handle slide**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def handleSlidePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.handleSlide h).periodicDomains where
  toFun Q := ⟨H.handleSlideDomain a c Q,
    (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) ∘ Sum.inl,
    ((mem_periodicDomains_handleSlide_iff h).mp Q.property).2⟩
  left_inv _ := rfl
  right_inv Q := Subtype.ext ((mem_periodicDomains_handleSlide_iff h).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_handleSlidePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (handleSlidePeriodicDomainsEquiv h Q : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) =
      H.handleSlideDomain a c Q :=
  (rfl)

@[simp]
theorem coe_handleSlidePeriodicDomainsEquiv_symm_apply (Q : (H.handleSlide h).periodicDomains) :
    ((handleSlidePeriodicDomainsEquiv h).symm Q : Region → ℤ) =
      (Q : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) ∘ Sum.inl :=
  (rfl)

/-- A handle slide preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.handleSlide (hH : H.WeaklyAdmissible) :
    (H.handleSlide h).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff] at hH ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
  rw [hQeq, hH _ hQ' fun r => hQ₀ (Sum.inl r), map_zero]

end Domain

section Corners

variable [DecidableEq Point] {c : Point}

/-- A function vanishing on the old regions and on the bigon cut off from `R` vanishes on the region
to the left of every copied arc, which is one of these. -/
theorem apply_handleSlideAlphaLeft_inr_eq_zero {M : Type*} [Zero M]
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → M} (hD : D ∘ Sum.inl = 0)
    (hc : D (Sum.inr ⟨c, rfl⟩) = 0) (x : {q // H.alpha q = H.alpha c}) :
    D (H.handleSlideAlphaLeft c (Sum.inr x)) = 0 := by
  by_cases hx : x.val = H.alphaNext c
  · obtain ⟨x, hxC⟩ := x
    simp only at hx
    subst hx
    simpa using hc
  · rw [H.handleSlideAlphaLeft_inr_of_ne hx]
    exact congrFun hD _

variable {H} {a : Point} (h : H.IsHandleSlideArc a c)
include h

/-- The corner along the `α`-curves of a domain `D` of the new diagram at a point `x` of `α₂`, read
off from the old regions to the left of the two arcs of `α₂` at `x` and the regions to their
right. -/
theorem alphaArcBoundary_alphaBoundary_handleSlide_inl_of_alpha_eq
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) {x : Point} (hx : H.alpha x = H.alpha c) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inl x) =
      D (Sum.inl (H.alphaLeft (H.alphaNext.symm x))) -
          D (H.handleSlideRightRegion a c (H.alphaNext.symm x)) -
        (D (Sum.inl (H.alphaLeft x)) - D (H.handleSlideRightRegion a c x)) := by
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, handleSlide_alphaNext,
    handleSlide_alphaLeft, handleSlide_alphaRight,
    H.handleSlideAlphaNext_symm_inl_of_ne (h.ne_alphaNext hx), handleSlideAlphaLeft_inl,
    handleSlideAlphaRight_inl]

/-- The corner along the `α`-curves of a domain `D` of the new diagram at `alphaNext a`, where `α₁'`
comes back from the copies: the arc of `α₁'` from the copy of `alphaNext c` has the bigon cut off
from `R` to its left and the region `H.alphaRight a` to its right. -/
theorem alphaArcBoundary_alphaBoundary_handleSlide_inl_alphaNext
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D)
        (Sum.inl (H.alphaNext a)) =
      D (Sum.inr ⟨c, rfl⟩) - D (Sum.inl (H.alphaRight a)) -
        (D (Sum.inl (H.alphaLeft (H.alphaNext a))) -
          D (Sum.inl (H.alphaRight (H.alphaNext a)))) := by
  simp [alphaArcBoundary_apply, alphaBoundary_apply, h.alpha_ne]

/-- The corner along the `α`-curves of a domain `D` of the new diagram at the copy of a point `q`
of `α₂`, read off from the regions to the left and right of the two arcs of `α₁'` at the copy. -/
theorem alphaArcBoundary_alphaBoundary_handleSlide_inr
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) (q : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr q) =
      D (Sum.inl (H.alphaRight q)) - D (H.handleSlideRightRegion a c q) -
        (D (H.handleSlideAlphaLeft c (Sum.inr q)) -
          D (H.handleSlideRightRegion a c (H.alphaNext.symm q))) := by
  rw [alphaArcBoundary_apply, alphaBoundary_apply, alphaBoundary_apply, handleSlide_alphaNext,
    handleSlide_alphaLeft, handleSlide_alphaRight,
    h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]

/-- **The corners of a domain at the copies.** The corners along the `α`-curves of a domain `D` of
the new diagram, at the copies of the points of `α₂`, add up to the difference between its
multiplicities on what is left of the region `R = H.alphaLeft a` and on the bigon cut off from
it. -/
theorem sum_alphaArcBoundary_alphaBoundary_handleSlide_inr [Fintype Point]
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) :
    ∑ q : {q // H.alpha q = H.alpha c},
        (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr q) =
      D (Sum.inl (H.alphaLeft a)) - D (Sum.inr ⟨c, rfl⟩) := by
  simp only [alphaArcBoundary_alphaBoundary_handleSlide_inr h, Finset.sum_sub_distrib]
  rw [sum_handleSlideAlphaLeft_inr h, H.sum_alphaNext_symm fun q =>
    D (H.handleSlideRightRegion a c q)]
  ring

variable {h} in
/-- A generator of the new diagram using a copy uses exactly one: its `0`-chain sums to one over
the copies. -/
theorem sum_generatorChain_handleSlide_inr [Fintype Point] {g : (H.handleSlide h).Generator}
    {p : {q // H.alpha q = H.alpha c}}
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p) :
    ∑ q : {q // H.alpha q = H.alpha c}, (H.handleSlide h).generatorChain g (Sum.inr q) = 1 := by
  simp [HeegaardIntersectionSystem.generatorChain_apply, hp]

/-- An old generator uses no copy: its `0`-chain sums to zero over the copies. -/
theorem sum_generatorChain_handleSlideGenerator_inr [Fintype Point] (x : H.Generator) :
    ∑ q : {q // H.alpha q = H.alpha c},
        (H.handleSlide h).generatorChain (handleSlideGenerator h x) (Sum.inr q) = 0 := by
  simp

variable {h} in
/-- A domain from an old generator to a generator using a copy has multiplicity on the bigon cut
off from the region `R = H.alphaLeft a` one less than on what is left of `R`. -/
theorem IsDomainBetween.handleSlide_inr_self_add_one {g : (H.handleSlide h).Generator}
    {p : {q // H.alpha q = H.alpha c}} {x : H.Generator}
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x) g D)
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p) :
    D (Sum.inr ⟨c, rfl⟩) + 1 = D (Sum.inl (H.alphaLeft a)) := by
  have := H.pointFintype
  have hsum := sum_alphaArcBoundary_alphaBoundary_handleSlide_inr h D
  simp only [(isDomainBetween_iff.mp hD).1, Pi.sub_apply, Finset.sum_sub_distrib,
    sum_generatorChain_handleSlide_inr hp, sum_generatorChain_handleSlideGenerator_inr] at hsum
  omega

end Corners

section MaslovIndex

variable [DecidableEq Point] {H} {a c : Point} (h : H.IsHandleSlideArc a c)
include h

/-- At an old point the point measure of a transported domain is the old one, except at a point
of `α₂`, where the two corners on the side of the copy are now strips and it drops by half the
coefficient of `∂E` on the `α`-arc starting at `a`. -/
theorem pointMeasure_handleSlide_handleSlideDomain_inl (E : Region → ℤ) (p : Point) :
    (H.handleSlide h).pointMeasure (H.handleSlideDomain a c E) (Sum.inl p) =
      H.pointMeasure E p - if H.alpha p = H.alpha c then (H.alphaBoundary E a : ℚ) / 2 else 0 := by
  rw [pointMeasure_apply_eq_sum, pointMeasure_apply]
  by_cases hpC : H.alpha p = H.alpha c
  · have hpC' : H.alpha (H.alphaNext.symm p) = H.alpha c := by simp [hpC]
    rw [cornerRegion_handleSlide_inl_of_alpha_eq h hpC]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, handleSlideDomain_inl,
      handleSlideDomain_handleSlideRightRegion h E hpC,
      handleSlideDomain_handleSlideRightRegion h E hpC', hpC, ↓reduceIte, Int.cast_sub]
    ring
  · by_cases hpa : p = H.alphaNext a
    · -- The corner of `R` at `alphaNext a` passes to the bigon, which has the multiplicity of `R`.
      subst hpa
      rw [cornerRegion_handleSlide_inl_alphaNext h]
      simp [Fin.sum_univ_four, h.alpha_ne]
    · rw [cornerRegion_handleSlide_inl_of_alpha_ne h hpC hpa]
      simp [Fin.sum_univ_four, cornerRegion_eq, hpC]

/-- At the copy of a point `q` of `α₂` the point measure of a transported domain is half the sum of
the old multiplicities to the right of the two `α₂`-arcs at `q`, less half the coefficient of `∂E`
on the `α`-arc starting at `a`: the four corners there are those two old regions and the strips
along the two arcs. -/
theorem pointMeasure_handleSlide_handleSlideDomain_inr (E : Region → ℤ)
    (q : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).pointMeasure (H.handleSlideDomain a c E) (Sum.inr q) =
      ((E (H.alphaRight q) : ℚ) + E (H.alphaRight (H.alphaNext.symm q)) -
        H.alphaBoundary E a) / 2 := by
  have hq : H.alpha (H.alphaNext.symm q) = H.alpha c := by simp [q.property]
  rw [pointMeasure_apply_eq_sum, cornerRegion_handleSlide_inr h]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, handleSlideDomain_inl,
    handleSlideDomain_handleSlideAlphaLeft_inr h E q,
    handleSlideDomain_handleSlideRightRegion h E q.property,
    handleSlideDomain_handleSlideRightRegion h E hq, Int.cast_sub]
  ring

/-- The point measure of a transported domain at an old generator is the old one less half the
coefficient of `∂E` on the `α`-arc starting at `a`, lost at its point of `α₂`. -/
theorem generatorPointMeasure_handleSlide_handleSlideGenerator (x : H.Generator)
    (E : Region → ℤ) :
    (H.handleSlide h).generatorPointMeasure (handleSlideGenerator h x)
        (H.handleSlideDomain a c E) =
      H.generatorPointMeasure x E - H.alphaBoundary E a / 2 := by
  simp only [generatorPointMeasure_apply, HeegaardIntersectionSystem.point_apply,
    handleSlideGenerator_val, pointMeasure_handleSlide_handleSlideDomain_inl h,
    Finset.sum_sub_distrib, HeegaardIntersectionSystem.alpha_coe, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

variable [DecidableEq Region] [Fintype Point] [Fintype Region]

/-- The Euler measure of a transported domain, for Euler characteristic one on the bigon and the
strips, gains the coefficient of `∂E` on the `α`-arc starting at `a`: the strips and the bigon
bring in their multiplicities in the Euler characteristic term, and the copies and the points of
`α₂` take all of it away again in point measure but this coefficient. -/
theorem eulerMeasure_handleSlide_handleSlideDomain (χ : Region → ℤ) (E : Region → ℤ) :
    (H.handleSlide h).eulerMeasure (Sum.elim χ 1) (H.handleSlideDomain a c E) =
      H.eulerMeasure χ E + H.alphaBoundary E a := by
  set s : ℚ := (H.alphaBoundary E a : ℚ) with hs
  -- The multiplicity on every new region, uniformly: the bigon carries `E(R) = E(R_c)`.
  have hinr (q : {q // H.alpha q = H.alpha c}) : (H.handleSlideDomain a c E (Sum.inr q) : ℚ) =
      E (H.alphaRight q) - s + if q = ⟨c, rfl⟩ then s else 0 := by
    by_cases hqc : q = ⟨c, rfl⟩
    · subst hqc
      simp [hs, h.alphaRight_eq_alphaLeft]
    · have hqc' : q.val ≠ c := fun e => hqc (Subtype.ext e)
      simp [hqc, hqc', hs]
  -- The points of `α₂` lose `s / 2` each, so `#α₂ * s / 2` in all.
  have hsplit : ∑ p, (if H.alpha p = H.alpha c then s / 2 else 0) =
      ∑ _q : {q // H.alpha q = H.alpha c}, s / 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  -- The copies have point measure `∑ (E(R_q) + E(R_{q⁻}) - s) / 2 = ∑ (E(R_q) - s / 2)`.
  have hcopy : ∑ q : {q // H.alpha q = H.alpha c},
      ((E (H.alphaRight q) : ℚ) + E (H.alphaRight (H.alphaNext.symm q)) - s) / 2 =
      ∑ q : {q // H.alpha q = H.alpha c}, ((E (H.alphaRight q) : ℚ) - s / 2) := by
    calc ∑ q : {q // H.alpha q = H.alpha c},
          ((E (H.alphaRight q) : ℚ) + E (H.alphaRight (H.alphaNext.symm q)) - s) / 2
        = ∑ q : {q // H.alpha q = H.alpha c}, ((E (H.alphaRight q) : ℚ) / 2 - s / 2) +
            ∑ q : {q // H.alpha q = H.alpha c},
              (E (H.alphaRight (H.alphaNext.symm q)) : ℚ) / 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : {q // H.alpha q = H.alpha c}, ((E (H.alphaRight q) : ℚ) / 2 - s / 2) +
            ∑ q : {q // H.alpha q = H.alpha c}, (E (H.alphaRight q) : ℚ) / 2 := by
          rw [H.sum_alphaNext_symm (p := c) fun q => (E (H.alphaRight q) : ℚ) / 2]
      _ = ∑ q : {q // H.alpha q = H.alpha c}, ((E (H.alphaRight q) : ℚ) - s / 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Int.cast_one, one_mul,
    handleSlideDomain_inl, pointMeasure_handleSlide_handleSlideDomain_inl h,
    pointMeasure_handleSlide_handleSlideDomain_inr h, hinr, ← hs, Finset.sum_sub_distrib, hsplit,
    hcopy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The Maslov index is unchanged by a handle slide**: a transported domain between old
generators has the Maslov index of the original domain, for Euler characteristic one on the bigon
and the strips. -/
theorem maslovIndex_handleSlide_handleSlideDomain (χ : Region → ℤ) (x y : H.Generator)
    (E : Region → ℤ) :
    (H.handleSlide h).maslovIndex (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) (H.handleSlideDomain a c E) = H.maslovIndex χ x y E := by
  rw [maslovIndex_apply, maslovIndex_apply, eulerMeasure_handleSlide_handleSlideDomain h,
    generatorPointMeasure_handleSlide_handleSlideGenerator h,
    generatorPointMeasure_handleSlide_handleSlideGenerator h]
  ring

/-- The periodic Maslov indices at an old generator are unchanged by a handle slide. -/
theorem periodicMaslovIndices_handleSlide (χ : Region → ℤ) (x : H.Generator) :
    (H.handleSlide h).periodicMaslovIndices (Sum.elim χ 1) (handleSlideGenerator h x) =
      H.periodicMaslovIndices χ x := by
  ext q
  simp only [mem_periodicMaslovIndices_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
    exact ⟨_, hQ', by
      rw [hQeq, maslovIndex_handleSlide_handleSlideDomain h, handleSlideDomain_comp_inl]⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr hQ,
      maslovIndex_handleSlide_handleSlideDomain h ..⟩

variable {χ : Region → ℤ} {x : H.Generator}

/-- A handle slide preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.handleSlide (hH : H.WeaklyAdmissibleAt χ x) :
    (H.handleSlide h).WeaklyAdmissibleAt (Sum.elim χ 1) (handleSlideGenerator h x) := by
  rw [weaklyAdmissibleAt_iff] at hH ⊢
  intro Q hQ hμ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
  rw [hQeq, maslovIndex_handleSlide_handleSlideDomain h] at hμ
  rw [hQeq, hH _ hQ' hμ fun r => hQ₀ (Sum.inl r), map_zero]

/-- A handle slide preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.handleSlide (hH : H.StronglyAdmissible χ x) :
    (H.handleSlide h).StronglyAdmissible (Sum.elim χ 1) (handleSlideGenerator h x) := by
  rw [stronglyAdmissible_iff] at hH ⊢
  intro Q hQ hQ₀ hμ
  obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
  rw [hQeq, maslovIndex_handleSlide_handleSlideDomain h] at hμ ⊢
  obtain ⟨r, hr⟩ := hH _ hQ' (fun h0 => hQ₀ (by rw [hQeq, h0, map_zero])) hμ
  exact ⟨Sum.inl r, hr⟩

end MaslovIndex

section RelativeGrading

variable [DecidableEq Point] [DecidableEq Region] [Fintype Point] [Fintype Region]
  [Fintype Basepoint] {H} {a c : Point} (h : H.IsHandleSlideArc a c) {χ : Region → ℤ}
include h

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a handle
slide does not change the relative grading of two old generators, modulo the periodic Maslov
indices at the source. -/
theorem coe_relativeGrading_handleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.handleSlide h).relativeGrading (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) : ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y :=
  -- Every domain of the new diagram between old generators is a transport.
  coe_relativeGrading_eq_of_forall_isDomainBetween hself
    (fun ⟨_, hE⟩ => ⟨_, (isDomainBetween_handleSlide_handleSlideDomain_iff h).mpr hE⟩)
    fun E' hE' => by
      obtain ⟨hE'eq, hE'old⟩ := (isDomainBetween_handleSlide_iff h).mp hE'
      refine ⟨_, hE'old, ?_⟩
      rw [hE'eq, maslovIndex_handleSlide_handleSlideDomain h]
      simp

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a handle
slide does not change the relative grading of two old generators. -/
theorem relativeGrading_handleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.handleSlide h).relativeGrading (Sum.elim χ 1) (handleSlideGenerator h x)
      (handleSlideGenerator h y) = H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper (coe_relativeGrading_handleSlide h hself x y)

end RelativeGrading

end HeegaardRegionSystem

end TauCeti
