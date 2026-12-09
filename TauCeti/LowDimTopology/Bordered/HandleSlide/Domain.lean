/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.Domain
public import TauCeti.LowDimTopology.Bordered.HandleSlide
import TauCeti.GroupTheory.Perm.Cycle.Invariant
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.Logic.Equiv.Sum

/-!
# Domains, periodic domains and admissibility after a bordered handle slide

Slide the `α`-curve through the node `a`, an `α`-arc or an `α`-circle, over the `α`-circle `C`
through the point `c`, along an arc through the region `R` to the left of the `α`-segment starting
at `a`, as described by `TauCeti.BorderedHeegaardRegionSystem.IsHandleSlideArc`, and write `D` for
the region to the right of that segment. This file compares the domains of the bordered diagram
`TauCeti.BorderedHeegaardRegionSystem.handleSlide` with those of the original diagram. It shows
that the slide preserves the border classes of domains, the periodic and the provincial periodic
domains, admissibility and provincial admissibility, and the grading of domains between old
generators. Handle slides are among the moves relating two bordered Heegaard diagrams of the same
bordered three-manifold, and these statements keep track of the domains, of the two finiteness
conditions behind the type `D` structure and the type `A` module, and of their gradings along
such a move.

**Transport of domains.** A domain `E` of the old diagram is transported
(`TauCeti.BorderedHeegaardRegionSystem.handleSlideDomain`) to the domain with the same
multiplicities on the old region labels, the multiplicity `E(R)` on the bigon `Sum.inr c` cut off
from `R`, and `E(R_q) - ∂E(a)` on the strip `Sum.inr q` along the segment of `C` starting at
`q ≠ c`, where `R_q` is the old region to the right of that segment and `∂E(a) = E(R) - E(D)` is
the coefficient of the `α`-part of `∂E` on the segment starting at `a`. The strip along the
segment starting at `c` belongs to `D`, whose multiplicity `E(D) = E(R) - ∂E(a)` follows the same
rule, since `R` is to the right of that segment.

The boundary of a transported domain is computed from the old one. Its `α`-part has the old
coefficients off `C`, the old coefficients plus `∂E(a)` on the segments of `C`, and `∂E(a)` on
every segment of the copy of `C` on the slid curve
(`TauCeti.BorderedHeegaardRegionSystem.alphaBoundary_handleSlide_handleSlideDomain`). Its `β`-part
is the old `β`-part on the subdivided `β`-arcs
(`TauCeti.BorderedHeegaardRegionSystem.betaBoundary_handleSlide_handleSlideDomain`), and its
border class is the old one, since the regions beside the boundary are unchanged
(`TauCeti.BorderedHeegaardRegionSystem.borderClass_handleSlide_handleSlideDomain`). So:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them in the old diagram
  (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_handleSlide_iff`): a domain without
  corners at the copies has the same `α`-coefficient on all the segments of the copy and on the
  segment starting at `a`, which fixes its multiplicities on the bigon and on the strips
  (`TauCeti.BorderedHeegaardRegionSystem.eq_handleSlideDomain_of_alphaArcBoundary`);
* the periodic domains, and the provincial periodic domains, of the two diagrams correspond under
  transport (`TauCeti.BorderedHeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideProvincialPeriodicDomainsEquiv`);
* with Euler characteristic one for the bigon and the strips, the Euler measure of a transported
  domain gains `∂E(a)`, while the point measure at each old generator loses `∂E(a) / 2` at its
  point of `C`. So a transported domain between old generators has the grading of the original
  one (`TauCeti.BorderedHeegaardRegionSystem.domainGrading_handleSlide_handleSlideDomain`), and
  the gradings of the periodic domains at an old generator are unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.periodicGradings_handleSlide`).

Every (provincial) periodic domain of the new diagram restricts to one of the old diagram, with
the same coefficients on the old region labels, so admissibility and provincial admissibility pass
to the new diagram (`TauCeti.BorderedHeegaardRegionSystem.Admissible.handleSlide`,
`TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.handleSlide`). As for closed diagrams
(`TauCeti.LowDimTopology.Heegaard.HandleSlide.Domain`), the argument does not run backwards: the
coefficient `P(R_q) - ∂P(a)` of a transported periodic domain on a strip can be negative while its
old coefficients are not.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.handleSlideDomain`: the transport of domains.
* `TauCeti.BorderedHeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`,
  `TauCeti.BorderedHeegaardRegionSystem.handleSlideProvincialPeriodicDomainsEquiv`: the
  (provincial) periodic domains of the two diagrams are identified by transport.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_handleSlide_iff`: domains between old
  generators.
* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_handleSlide_iff` and
  `TauCeti.BorderedHeegaardRegionSystem.mem_provincialPeriodicDomains_handleSlide_iff`: periodic
  and provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.Admissible.handleSlide` and
  `TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.handleSlide`: admissibility and
  provincial admissibility are preserved.
* `TauCeti.BorderedHeegaardRegionSystem.domainGrading_handleSlide_handleSlideDomain` and
  `TauCeti.BorderedHeegaardRegionSystem.periodicGradings_handleSlide`: gradings are unchanged.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4
  (bordered Heegaard diagrams, their domains, periodic and provincial periodic domains,
  admissibility and the moves relating diagrams) and Chapter 10 (the grading of domains).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (handle slide invariance).
-/

public section

open Function

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-! ### The transport of domains -/

section Domain

variable {C : AlphaCircle} [DecidableEq Point] (a : Point ⊕ Arc)
  (c : {q : Point // H.alpha q = .inr C})

/-- **The transport of domains along the handle slide.** A domain `E` of the original diagram
becomes the domain with the same multiplicities on the old region labels, the multiplicity `E(R)`
of the region `R = H.alphaLeft a` on the bigon `Sum.inr c` cut off from it, and `E(R_q) - ∂E(a)`
on the strip `Sum.inr q` along the segment of `C` starting at `q ≠ c`, where
`R_q = H.alphaRight (.inl q)` is the old region to the right of that segment and
`∂E(a) = H.alphaBoundary E a` is the coefficient of the `α`-part of `∂E` on the segment starting at
`a`. These are the multiplicities for which the boundary of the transported domain has no corners
at the copies: its `α`-part has the coefficient `∂E(a)` on every segment of the copy of `C`. -/
def handleSlideDomain : (Region → ℤ) →+ (Region ⊕ {q // H.alpha q = .inr C} → ℤ) where
  toFun E := Sum.elim E fun q =>
    if q = c then E (H.alphaLeft a) else E (H.alphaRight (.inl q)) - H.alphaBoundary E a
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
    H.handleSlideDomain a c E (.inl r) = E r :=
  (rfl)

/-- The bigon cut off from `R` carries the multiplicity of `R`. -/
@[simp]
theorem handleSlideDomain_inr_self (E : Region → ℤ) :
    H.handleSlideDomain a c E (.inr c) = E (H.alphaLeft a) := by
  simp [handleSlideDomain]

variable {a c} in
/-- The strip along the segment of `C` starting at `q ≠ c` carries the old multiplicity to the
right of that segment minus the coefficient of `∂E` on the segment starting at `a`. -/
@[simp]
theorem handleSlideDomain_inr_of_ne (E : Region → ℤ) {q : {q // H.alpha q = .inr C}}
    (hq : q ≠ c) :
    H.handleSlideDomain a c E (.inr q) = E (H.alphaRight (.inl q)) - H.alphaBoundary E a := by
  simp [handleSlideDomain, hq]

/-- Restricting a transported domain to the old regions recovers it. -/
@[simp]
theorem handleSlideDomain_comp_inl (E : Region → ℤ) : H.handleSlideDomain a c E ∘ Sum.inl = E :=
  (rfl)

theorem handleSlideDomain_injective : Injective (H.handleSlideDomain a c) :=
  fun E F hEF => by simpa using congrArg (· ∘ Sum.inl) hEF

variable [DecidableEq Arc] {H a c} (h : H.IsHandleSlideArc a c)
include h

/-- The region to the left of a segment of the new diagram, read with the nodes in the old
order. -/
private theorem handleSlide_alphaLeft_sumRightComm [Finite Point]
    (x : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :
    (H.handleSlide h).alphaLeft (Equiv.sumRightComm _ _ _ x) = H.handleSlideAlphaLeft c x := by
  rw [handleSlide_alphaLeft, comp_apply, Equiv.symm_apply_apply]

/-- The region to the right of a segment of the new diagram, read with the nodes in the old
order. -/
private theorem handleSlide_alphaRight_sumRightComm [Finite Point]
    (x : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :
    (H.handleSlide h).alphaRight (Equiv.sumRightComm _ _ _ x) = H.handleSlideAlphaRight a c x := by
  rw [handleSlide_alphaRight, comp_apply, Equiv.symm_apply_apply]

/-- The predecessor of a node of the new diagram, read with the nodes in the old order. -/
private theorem handleSlide_alphaNext_symm_sumRightComm [Finite Point]
    (x : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :
    (H.handleSlide h).alphaNext.symm (Equiv.sumRightComm _ _ _ x) =
      Equiv.sumRightComm _ _ _ ((H.handleSlideAlphaNext a c).symm x) := by
  rw [handleSlide_alphaNext, Equiv.symm_permCongr_apply, Equiv.symm_apply_apply]

/-- The region to the right of the segment of `C` starting at `p` after the slide, the strip along
that segment or, for `p = c`, the region `D`, carries the old multiplicity to the right of that
segment minus the coefficient of `∂E` on the segment starting at `a`. -/
theorem handleSlideDomain_handleSlideRightRegion (E : Region → ℤ) {p : Point}
    (hp : H.alpha p = .inr C) :
    H.handleSlideDomain a c E (H.handleSlideRightRegion a c p) =
      E (H.alphaRight (.inl p)) - H.alphaBoundary E a := by
  by_cases hpc : p = c
  · subst hpc
    rw [handleSlideRightRegion_self, handleSlideDomain_inl, alphaBoundary_apply,
      h.alphaRight_eq_alphaLeft]
    ring
  · have hpc' : (⟨p, hp⟩ : {q // H.alpha q = .inr C}) ≠ c := fun e => hpc (congrArg Subtype.val e)
    rw [H.handleSlideRightRegion_of_ne hp hpc, handleSlideDomain_inr_of_ne _ _ hpc']

omit [DecidableEq Arc] in
/-- The region to the left of the segment of the copy of `C` starting at the copy of `q`, the
bigon cut off from `R` for `q` the successor of `c` and the old region to the right of the segment
of `C` ending at `q` otherwise, carries the old multiplicity to the right of the segment of `C`
ending at `q`. -/
theorem handleSlideDomain_handleSlideAlphaLeft_inr (E : Region → ℤ)
    (q : {q // H.alpha q = .inr C}) :
    H.handleSlideDomain a c E (H.handleSlideAlphaLeft c (.inr q)) =
      E (H.alphaRight (.inl ((H.circleNext C).symm q))) := by
  by_cases hqσ : q = H.circleNext C c
  · subst hqσ
    rw [handleSlideAlphaLeft_inr_circleNext, handleSlideDomain_inr_self, Equiv.symm_apply_apply,
      h.alphaRight_eq_alphaLeft]
  · rw [H.handleSlideAlphaLeft_inr_of_ne hqσ, handleSlideDomain_inl]

open scoped Classical in
/-- The `α`-part of the boundary of a transported domain: the old coefficients on the old segments
off `C`, the old coefficients plus that of the segment starting at `a` on the segments of `C`, and
the coefficient of the segment starting at `a` on every segment of the copy of `C`. The nodes of
the new diagram are reordered by `Equiv.sumRightComm`, as in
`TauCeti.BorderedHeegaardRegionSystem.handleSlide`. -/
theorem alphaBoundary_handleSlide_handleSlideDomain [Finite Point]
    (E : Region → ℤ) :
    (H.handleSlide h).alphaBoundary (H.handleSlideDomain a c E) =
      Sum.elim (fun v => H.alphaBoundary E v +
          if H.alphaCurve v = .inr C then H.alphaBoundary E a else 0)
        (fun _ => H.alphaBoundary E a) ∘ (Equiv.sumRightComm _ _ _).symm := by
  ext w
  obtain ⟨x, rfl⟩ := (Equiv.sumRightComm _ _ _).surjective w
  simp only [alphaBoundary_apply, handleSlide_alphaLeft, handleSlide_alphaRight, comp_apply,
    Equiv.symm_apply_apply]
  rcases x with (p | e) | q
  · by_cases hp : H.alpha p = .inr C
    · rw [handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl_inl, handleSlideDomain_inl,
        handleSlideDomain_handleSlideRightRegion h E hp]
      simp only [Sum.elim_inl, alphaCurve_inl, hp, ↓reduceIte, alphaBoundary_apply]
      ring
    · simp [hp]
  · simp
  · have hq := ((H.circleNext C).symm q).property
    rw [handleSlideAlphaRight_inr, handleSlideDomain_handleSlideRightRegion h E hq,
      handleSlideDomain_handleSlideAlphaLeft_inr h E q, Sum.elim_inr, alphaBoundary_apply]
    ring

open scoped Classical in
/-- The `β`-part of the boundary of a transported domain is the old one, read along the
subdivided `β`-arcs: the copy of a point `q` of `C` cuts the old `β`-arc through `q` on the side of
the strips, the one ending at `q` when the crossing at `q` is positive and the one starting at `q`
otherwise, and both pieces carry its old coefficient. -/
theorem betaBoundary_handleSlide_handleSlideDomain [Finite Point]
    (E : Region → ℤ) :
    (H.handleSlide h).betaBoundary (H.handleSlideDomain a c E) =
      Sum.elim (H.betaBoundary E) fun q : {q // H.alpha q = .inr C} =>
        if H.IsPositiveCrossing q then H.betaBoundary E (H.betaNext.symm q)
        else H.betaBoundary E q := by
  ext (p | q)
  · rw [betaBoundary_apply, handleSlide_betaLeft, handleSlide_betaRight, Sum.elim_inl,
      betaBoundary_apply]
    by_cases hA : H.alpha p = .inr C ∧ ¬H.IsPositiveCrossing p
    · -- At a negative crossing on `C` the new `β`-arc runs between the two strips at `p`.
      have hA' := ((H.circleNext C).symm ⟨p, hA.1⟩).property
      obtain ⟨-, h₂, -, h₄⟩ :=
        (HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible p)).resolve_left
          fun h' => hA.2 (H.isPositiveCrossing_iff.2 h')
      rw [H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hA.1 hA.2,
        H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hA.1 hA.2,
        handleSlideDomain_handleSlideRightRegion h E hA.1,
        handleSlideDomain_handleSlideRightRegion h E hA', ← h₄, ← h₂]
      have hσ := H.inl_circleNext_symm C ⟨p, hA.1⟩
      simp only at hσ
      rw [hσ]
      ring
    · by_cases hpa : (.inl p : Point ⊕ Arc) = H.alphaNext a
      · -- The `β`-arc starting at the end of the segment starting at `a` has the bigon cut off
        -- from `R` on its left.
        have hpC : H.alpha p ≠ .inr C := fun hp => h.inl_ne_alphaNext hp hpa
        have hp : p = H.betaNext.symm (H.circleNext C c) :=
          Sum.inl_injective (hpa.trans h.alphaNext_eq)
        obtain ⟨h₁, -⟩ := H.isPositiveCrossing_iff.1 (hp ▸ h.isPositiveCrossing_start)
        rw [hpa, Equiv.symm_apply_apply] at h₁
        rw [H.handleSlideBetaLeft_inl_of_inl_eq hpC hpa, H.handleSlideBetaRight_inl hA,
          handleSlideDomain_inr_self, handleSlideDomain_inl, h₁]
      · rw [H.handleSlideBetaLeft_inl hA hpa, H.handleSlideBetaRight_inl hA,
          handleSlideDomain_inl, handleSlideDomain_inl]
  · rw [betaBoundary_apply, handleSlide_betaLeft, handleSlide_betaRight, Sum.elim_inr]
    by_cases hpos : H.IsPositiveCrossing q
    · -- At a positive crossing on `C` the new `β`-arc from the copy runs between the strips.
      have hq := ((H.circleNext C).symm q).property
      obtain ⟨-, h₂, -, h₄⟩ := H.isPositiveCrossing_iff.1 hpos
      rw [H.handleSlideBetaLeft_inr_of_isPositiveCrossing hpos,
        H.handleSlideBetaRight_inr_of_isPositiveCrossing hpos,
        handleSlideDomain_handleSlideRightRegion h E hq,
        handleSlideDomain_handleSlideRightRegion h E q.property, betaBoundary_apply, ← h₂, ← h₄,
        ← H.inl_circleNext_symm C q]
      simp only [hpos, ↓reduceIte]
      ring
    · rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hpos,
        H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hpos, handleSlideDomain_inl,
        handleSlideDomain_inl]
      simp only [hpos, ↓reduceIte, betaBoundary_apply]

/-- The border class of a transported domain is the old one: the regions beside the boundary are
unchanged. -/
@[simp]
theorem borderClass_handleSlide_handleSlideDomain [Finite Point]
    (E : Region → ℤ) :
    (H.handleSlide h).borderClass (H.handleSlideDomain a c E) = H.borderClass E := by
  ext i
  simp

open scoped Classical in
/-- The boundary of a `1`-chain on the `α`-segments of the new diagram that adds the coefficient
`f a` of the old segment starting at `a` on the segments of `C` and carries it on the segments of
the copy of `C` is the old boundary, with no coefficient at the copies. -/
theorem alphaArcBoundary_handleSlide_sumElim [Finite Point] (f : Point ⊕ Arc → ℤ) :
    (H.handleSlide h).alphaArcBoundary
        (Sum.elim (fun v => f v + if H.alphaCurve v = .inr C then f a else 0) (fun _ => f a) ∘
          (Equiv.sumRightComm _ _ _).symm) =
      Sum.elim (H.alphaArcBoundary f) 0 ∘ (Equiv.sumRightComm _ _ _).symm := by
  ext w
  obtain ⟨x, rfl⟩ := (Equiv.sumRightComm _ _ _).surjective w
  simp only [alphaArcBoundary_apply, handleSlide_alphaNext, Equiv.symm_permCongr_apply,
    comp_apply, Equiv.symm_apply_apply]
  rcases x with v | q
  · by_cases hva : v = H.alphaNext a
    · subst hva
      simp [h.alphaCurve_ne]
    · simp [H.handleSlideAlphaNext_symm_inl_of_ne hva]
  · by_cases hqc : q = c
    · subst hqc
      simp [h.alphaCurve_ne]
    · simp [H.handleSlideAlphaNext_symm_inr_of_ne hqc]

open scoped Classical in
/-- The boundary of a `1`-chain on the `β`-arcs of the new diagram that carries on each piece of a
subdivided `β`-arc the coefficient of that old arc is the old boundary, with no coefficient at the
copies. -/
theorem betaArcBoundary_handleSlide_sumElim [Finite Point] (f : Point → ℤ) :
    (H.handleSlide h).betaArcBoundary
        (Sum.elim f fun q : {q // H.alpha q = .inr C} =>
          if H.IsPositiveCrossing q then f (H.betaNext.symm q) else f q) =
      Sum.elim (H.betaArcBoundary f) 0 := by
  ext (p | q)
  · rw [betaArcBoundary_apply, handleSlide_betaNext, Sum.elim_inl, Sum.elim_inl,
      betaArcBoundary_apply]
    by_cases hp : H.alpha p = .inr C ∧ H.IsPositiveCrossing p
    · rw [H.handleSlideBetaNext_symm_inl_of_isPositiveCrossing hp.1 hp.2, Sum.elim_inr]
      simp only [hp.2, ↓reduceIte]
    · by_cases hτ : H.alpha (H.betaNext.symm p) = .inr C ∧
          ¬H.IsPositiveCrossing (H.betaNext.symm p)
      · rw [H.handleSlideBetaNext_symm_inl_eq_inr hp hτ.1 hτ.2, Sum.elim_inr]
        simp only [hτ.2, ↓reduceIte]
      · rw [H.handleSlideBetaNext_symm_inl_eq_inl hp hτ, Sum.elim_inl]
  · rw [betaArcBoundary_apply, handleSlide_betaNext, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply]
    by_cases hpos : H.IsPositiveCrossing q
    · simp only [hpos, ↓reduceIte]
      by_cases hτ : H.alpha (H.betaNext.symm q) = .inr C ∧
          ¬H.IsPositiveCrossing (H.betaNext.symm q)
      · rw [H.handleSlideBetaNext_symm_inr_eq_inr hpos hτ.1 hτ.2, Sum.elim_inr]
        simp only [hτ.2, ↓reduceIte, sub_self]
      · rw [H.handleSlideBetaNext_symm_inr_eq_inl hpos hτ, Sum.elim_inl, sub_self]
    · rw [H.handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing hpos, Sum.elim_inl]
      simp only [hpos, ↓reduceIte, sub_self]

/-- The `α`-part of the boundary of a transported domain is a cycle at the old nodes exactly where
the old one is, and always at the copies. -/
private theorem alphaArcBoundary_handleSlide_alphaBoundary_handleSlideDomain [Finite Point]
    (E : Region → ℤ) :
    (H.handleSlide h).alphaArcBoundary
        ((H.handleSlide h).alphaBoundary (H.handleSlideDomain a c E)) =
      Sum.elim (H.alphaArcBoundary (H.alphaBoundary E)) 0 ∘ (Equiv.sumRightComm _ _ _).symm := by
  rw [alphaBoundary_handleSlide_handleSlideDomain, alphaArcBoundary_handleSlide_sumElim]

/-- A domain of the new diagram whose boundary has no corner at the copies of the points of `C`,
as read along the slid curve, is the transport of its restriction to the old regions: its `α`-part
has the same coefficient on all the segments of the copy of `C` as on the segment starting at `a`,
which fixes its multiplicities on the bigon cut off from `R` and on the strips. -/
theorem eq_handleSlideDomain_of_alphaArcBoundary [Finite Point]
    {E : Region ⊕ {q // H.alpha q = .inr C} → ℤ}
    (hα : ∀ q, (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary E)
      (.inl (.inr q)) = 0) :
    E = H.handleSlideDomain a c (E ∘ Sum.inl) := by
  -- The coefficient of `∂E` on a segment of the new diagram, with its nodes in the old order.
  set G : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C} → ℤ :=
    fun x => E (H.handleSlideAlphaLeft c x) - E (H.handleSlideAlphaRight a c x) with hG
  have hG' (x : (Point ⊕ Arc) ⊕ {q // H.alpha q = .inr C}) :
      (H.handleSlide h).alphaBoundary E (Equiv.sumRightComm _ _ _ x) = G x := by
    rw [alphaBoundary_apply, handleSlide_alphaLeft_sumRightComm h,
      handleSlide_alphaRight_sumRightComm h]
  have hcorner (q : {q // H.alpha q = .inr C}) :
      G ((H.handleSlideAlphaNext a c).symm (.inr q)) = G (.inr q) := by
    have := hα q
    rwa [alphaArcBoundary_apply, ← Equiv.sumRightComm_apply_inr Point Arc,
      handleSlide_alphaNext_symm_sumRightComm h, sub_eq_zero, hG', hG'] at this
  -- It is the same on every segment of the copy of `C` as on the segment starting at `a`.
  have hconst (q : {q // H.alpha q = .inr C}) : G (.inr q) = G (.inl a) := by
    rw [← H.handleSlideAlphaNext_symm_inr_self a c, hcorner]
    refine Equiv.Perm.SameCycle.apply_eq_of_forall_ne_apply_eq (f := fun q => G (.inr q))
      (H.sameCycle_circleNext C q c) fun q hq => ?_
    simpa [H.handleSlideAlphaNext_symm_inr_of_ne hq] using hcorner q
  have ha : G (.inl a) = E (.inl (H.alphaLeft a)) - E (.inl (H.alphaRight a)) := by
    simp [hG, H.handleSlideAlphaRight_inl_of_alphaCurve_ne h.alphaCurve_ne]
  ext (r | q)
  · rfl
  -- Read `∂E` along the segment of the copy of `C` starting at the copy of the successor of `q`.
  have hσ := hconst (H.circleNext C q)
  rw [ha] at hσ
  simp only [hG, handleSlideAlphaRight_inr, Equiv.symm_apply_apply] at hσ
  by_cases hqc : q = c
  · -- The bigon cut off from `R` lies to the left of that segment.
    subst hqc
    simp only [handleSlideAlphaLeft_inr_circleNext, handleSlideRightRegion_self] at hσ
    rw [handleSlideDomain_inr_self]
    simp only [comp_apply]
    omega
  · -- The strip along the segment of `C` starting at `q` lies to the right of that segment.
    have hne : H.circleNext C q ≠ H.circleNext C c := fun e => hqc ((H.circleNext C).injective e)
    have hqc' : q.val ≠ c.val := fun e => hqc (Subtype.ext e)
    simp only [H.handleSlideAlphaLeft_inr_of_ne hne, Equiv.symm_apply_apply,
      H.handleSlideRightRegion_of_ne q.property hqc', Subtype.coe_eta] at hσ
    rw [handleSlideDomain_inr_of_ne _ _ hqc, alphaBoundary_apply]
    simp only [comp_apply]
    omega

variable [Finite Point] {x y : H.Generator}

/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_handleSlide_handleSlideDomain_iff {E : Region → ℤ} :
    (H.handleSlide h).IsDomainBetween (H.handleSlideGenerator h x) (H.handleSlideGenerator h y)
        (H.handleSlideDomain a c E) ↔ H.IsDomainBetween x y E := by
  simp only [isDomainBetween_iff, alphaArcBoundary_handleSlide_alphaBoundary_handleSlideDomain h,
    betaBoundary_handleSlide_handleSlideDomain h, betaArcBoundary_handleSlide_sumElim h,
    generatorChain_handleSlideGenerator]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun q => by simpa using h₁ (.inl q),
      funext fun q => by simpa using congrFun h₂ (.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun q => ?_, funext fun q => ?_⟩ <;> rcases q with q | q <;> simp [h₁, h₂]

/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_handleSlide_iff {E : Region ⊕ {q // H.alpha q = .inr C} → ℤ} :
    (H.handleSlide h).IsDomainBetween (H.handleSlideGenerator h x) (H.handleSlideGenerator h y)
        E ↔
      E = H.handleSlideDomain a c (E ∘ Sum.inl) ∧ H.IsDomainBetween x y (E ∘ Sum.inl) := by
  constructor
  · intro hE
    have hEeq := eq_handleSlideDomain_of_alphaArcBoundary h fun q => by
      simpa using (isDomainBetween_iff.mp hE).1 (.inr q)
    rw [hEeq] at hE
    exact ⟨hEeq, (isDomainBetween_handleSlide_handleSlideDomain_iff h).mp hE⟩
  · rintro ⟨hEeq, hE⟩
    rw [hEeq]
    exact (isDomainBetween_handleSlide_handleSlideDomain_iff h).mpr hE

/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem handleSlideDomain_mem_periodicDomains_handleSlide_iff {Q : Region → ℤ} :
    H.handleSlideDomain a c Q ∈ (H.handleSlide h).periodicDomains ↔ Q ∈ H.periodicDomains := by
  simp only [mem_periodicDomains_iff, handleSlide_borderRegion, comp_apply, handleSlideDomain_inl,
    alphaArcBoundary_handleSlide_alphaBoundary_handleSlideDomain h,
    betaBoundary_handleSlide_handleSlideDomain h, betaArcBoundary_handleSlide_sumElim h]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨h₀, funext fun v => ?_, funext fun q => by simpa using congrFun h₂ (.inl q)⟩
    have hv := congrFun h₁ (Equiv.sumRightComm _ _ _ (.inl v))
    rw [comp_apply, Equiv.symm_apply_apply] at hv
    simpa using hv
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, by simp [h₁], by simp [h₂]⟩

/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_handleSlide_iff {Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ} :
    Q ∈ (H.handleSlide h).periodicDomains ↔
      Q = H.handleSlideDomain a c (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  constructor
  · intro hQ
    have hQeq := eq_handleSlideDomain_of_alphaArcBoundary h fun q => by
      rw [((H.handleSlide h).mem_periodicDomains_iff.mp hQ).2.1]
      rfl
    rw [hQeq] at hQ
    exact ⟨hQeq, (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mp hQ⟩
  · rintro ⟨hQeq, hQ⟩
    rw [hQeq]
    exact (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr hQ

/-- A transported domain is a provincial periodic domain in the new diagram exactly when it is one
in the old diagram. -/
theorem handleSlideDomain_mem_provincialPeriodicDomains_handleSlide_iff {Q : Region → ℤ} :
    H.handleSlideDomain a c Q ∈ (H.handleSlide h).provincialPeriodicDomains ↔
      Q ∈ H.provincialPeriodicDomains := by
  rw [mem_provincialPeriodicDomains_iff, mem_provincialPeriodicDomains_iff,
    handleSlideDomain_mem_periodicDomains_handleSlide_iff h,
    borderClass_handleSlide_handleSlideDomain h]

/-- A domain of the new diagram is a provincial periodic domain exactly when it is the transport of
its restriction to the old regions and that restriction is a provincial periodic domain. -/
theorem mem_provincialPeriodicDomains_handleSlide_iff
    {Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ} :
    Q ∈ (H.handleSlide h).provincialPeriodicDomains ↔
      Q = H.handleSlideDomain a c (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.provincialPeriodicDomains := by
  constructor
  · intro hQ
    have hQeq := ((mem_periodicDomains_handleSlide_iff h).mp
      (provincialPeriodicDomains_le_periodicDomains _ hQ)).1
    refine ⟨hQeq, ?_⟩
    rw [hQeq] at hQ
    exact (handleSlideDomain_mem_provincialPeriodicDomains_handleSlide_iff h).mp hQ
  · rintro ⟨hQeq, hQ⟩
    rw [hQeq]
    exact (handleSlideDomain_mem_provincialPeriodicDomains_handleSlide_iff h).mpr hQ

/-- **The periodic domains are unchanged by a handle slide**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def handleSlidePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.handleSlide h).periodicDomains where
  toFun Q := ⟨H.handleSlideDomain a c Q,
    (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) ∘ Sum.inl,
    ((mem_periodicDomains_handleSlide_iff h).mp Q.property).2⟩
  left_inv _ := rfl
  right_inv Q := Subtype.ext ((mem_periodicDomains_handleSlide_iff h).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_handleSlidePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (handleSlidePeriodicDomainsEquiv h Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) =
      H.handleSlideDomain a c Q :=
  (rfl)

@[simp]
theorem coe_handleSlidePeriodicDomainsEquiv_symm_apply (Q : (H.handleSlide h).periodicDomains) :
    ((handleSlidePeriodicDomainsEquiv h).symm Q : Region → ℤ) =
      (Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) ∘ Sum.inl :=
  (rfl)

/-- **The provincial periodic domains are unchanged by a handle slide**: transporting domains
identifies the provincial periodic domains of the original diagram with those of the new one. -/
def handleSlideProvincialPeriodicDomainsEquiv :
    H.provincialPeriodicDomains ≃+ (H.handleSlide h).provincialPeriodicDomains where
  toFun Q := ⟨H.handleSlideDomain a c Q,
    (handleSlideDomain_mem_provincialPeriodicDomains_handleSlide_iff h).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) ∘ Sum.inl,
    ((mem_provincialPeriodicDomains_handleSlide_iff h).mp Q.property).2⟩
  left_inv _ := rfl
  right_inv Q :=
    Subtype.ext ((mem_provincialPeriodicDomains_handleSlide_iff h).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_handleSlideProvincialPeriodicDomainsEquiv_apply (Q : H.provincialPeriodicDomains) :
    (handleSlideProvincialPeriodicDomainsEquiv h Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) =
      H.handleSlideDomain a c Q :=
  (rfl)

@[simp]
theorem coe_handleSlideProvincialPeriodicDomainsEquiv_symm_apply
    (Q : (H.handleSlide h).provincialPeriodicDomains) :
    ((handleSlideProvincialPeriodicDomainsEquiv h).symm Q : Region → ℤ) =
      (Q : Region ⊕ {q // H.alpha q = .inr C} → ℤ) ∘ Sum.inl :=
  (rfl)

/-- A handle slide preserves admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem Admissible.handleSlide (hH : H.Admissible) : (H.handleSlide h).Admissible := by
  rw [admissible_iff] at hH ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
  rw [hQeq, hH _ hQ' fun r => hQ₀ (.inl r), map_zero]

/-- A handle slide preserves provincial admissibility: a nonnegative provincial periodic domain of
the new diagram restricts to a nonnegative provincial periodic domain of the old one. -/
theorem ProvinciallyAdmissible.handleSlide (hH : H.ProvinciallyAdmissible) :
    (H.handleSlide h).ProvinciallyAdmissible := by
  rw [provinciallyAdmissible_iff] at hH ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (mem_provincialPeriodicDomains_handleSlide_iff h).mp hQ
  rw [hQeq, hH _ hQ' fun r => hQ₀ (.inl r), map_zero]

end Domain

/-! ### Gradings -/

section Grading

variable {H} [DecidableEq Point] [DecidableEq Arc] {C : AlphaCircle} {a : Point ⊕ Arc}
  {c : {q : Point // H.alpha q = .inr C}} (h : H.IsHandleSlideArc a c)
include h

section PointMeasure

variable [Finite Point]

open scoped Classical in
/-- At an old point the point measure of a transported domain is the old one, except at a point of
`C`, where the two corners on the side of the copy are now strips and it drops by half the
coefficient of `∂E` on the segment starting at `a`. -/
theorem pointMeasure_handleSlide_handleSlideDomain_inl (E : Region → ℤ) (p : Point) :
    (H.handleSlide h).pointMeasure (H.handleSlideDomain a c E) (.inl p) =
      H.pointMeasure E p - if H.alpha p = .inr C then (H.alphaBoundary E a : ℚ) / 2 else 0 := by
  rw [pointMeasure_apply, pointMeasure_apply, ← Equiv.sumRightComm_apply_inl_inl Point Arc,
    handleSlide_alphaNext_symm_sumRightComm h, handleSlide_alphaLeft_sumRightComm h,
    handleSlide_alphaLeft_sumRightComm h, handleSlide_alphaRight_sumRightComm h,
    handleSlide_alphaRight_sumRightComm h]
  by_cases hpC : H.alpha p = .inr C
  · have hσ := H.inl_circleNext_symm C ⟨p, hpC⟩
    simp only at hσ
    rw [H.handleSlideAlphaNext_symm_inl_of_ne (h.inl_ne_alphaNext hpC), handleSlideAlphaLeft_inl,
      handleSlideAlphaLeft_inl, H.handleSlideAlphaRight_inl_alphaNext_symm_inl hpC,
      handleSlideAlphaRight_inl_inl, handleSlideDomain_inl, handleSlideDomain_inl,
      handleSlideDomain_handleSlideRightRegion h E hpC,
      handleSlideDomain_handleSlideRightRegion h E ((H.circleNext C).symm ⟨p, hpC⟩).property, hσ]
    simp only [hpC, ↓reduceIte]
    push_cast
    ring
  · have hcurve : H.alphaCurve (.inl p) ≠ .inr C := by simpa using hpC
    by_cases hpa : (.inl p : Point ⊕ Arc) = H.alphaNext a
    · -- The corner of `R` at the end of the segment starting at `a` passes to the bigon, which has
      -- the multiplicity of `R`.
      rw [hpa, handleSlideAlphaNext_symm_inl_alphaNext, handleSlideAlphaLeft_inr_circleNext,
        handleSlideAlphaRight_inr, Equiv.symm_apply_apply, handleSlideRightRegion_self,
        handleSlideAlphaLeft_inl, H.handleSlideAlphaRight_inl_of_alphaCurve_ne (hpa ▸ hcurve),
        Equiv.symm_apply_apply]
      simp [hpC]
    · rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
        handleSlideAlphaLeft_inl,
        H.handleSlideAlphaRight_inl_of_alphaCurve_ne (v := H.alphaNext.symm (.inl p))
          (by simpa using hcurve),
        H.handleSlideAlphaRight_inl_of_alphaCurve_ne hcurve]
      simp [hpC]

/-- At the copy of a point `q` of `C` the point measure of a transported domain is half the sum of
the old multiplicities to the right of the two segments of `C` at `q`, less half the coefficient of
`∂E` on the segment starting at `a`: the four corners there are those two old regions and the
strips along the two segments. -/
theorem pointMeasure_handleSlide_handleSlideDomain_inr (E : Region → ℤ)
    (q : {q // H.alpha q = .inr C}) :
    (H.handleSlide h).pointMeasure (H.handleSlideDomain a c E) (.inr q) =
      ((E (H.alphaRight (.inl q)) : ℚ) + E (H.alphaRight (.inl ((H.circleNext C).symm q))) -
        H.alphaBoundary E a) / 2 := by
  rw [pointMeasure_apply, ← Equiv.sumRightComm_apply_inr Point Arc,
    handleSlide_alphaNext_symm_sumRightComm h, handleSlide_alphaLeft_sumRightComm h,
    handleSlide_alphaLeft_sumRightComm h, handleSlide_alphaRight_sumRightComm h,
    handleSlide_alphaRight_sumRightComm h, h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr,
    handleSlideDomain_inl, handleSlideDomain_handleSlideAlphaLeft_inr h,
    handleSlideDomain_handleSlideRightRegion h E q.property,
    handleSlideDomain_handleSlideRightRegion h E ((H.circleNext C).symm q).property]
  push_cast
  ring

/-- The point measure of a transported domain at an old generator is the old one less half the
coefficient of `∂E` on the segment starting at `a`, lost at its point of `C`. -/
theorem generatorPointMeasure_handleSlide_handleSlideGenerator (x : H.Generator)
    (E : Region → ℤ) :
    (H.handleSlide h).generatorPointMeasure (H.handleSlideGenerator h x)
        (H.handleSlideDomain a c E) =
      H.generatorPointMeasure x E - H.alphaBoundary E a / 2 := by
  classical
  obtain ⟨j₀, hj₀⟩ := x.exists_alpha_point_eq_inr C
  simp only [generatorPointMeasure_apply, handleSlideGenerator_point,
    pointMeasure_handleSlide_handleSlideDomain_inl h, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right_iff.2 fun hj' =>
    absurd (x.alpha_comp_point_injective (hj'.trans hj₀.symm)) hj) (by simp)]
  simp only [hj₀, ↓reduceIte]

/-- The multiplicities of a transported domain at the points of the boundary are the old ones. -/
@[simp]
theorem borderPointMultiplicity_handleSlide_handleSlideDomain (E : Region → ℤ) :
    (H.handleSlide h).borderPointMultiplicity (H.handleSlideDomain a c E) =
      H.borderPointMultiplicity E := by
  ext i
  simp

end PointMeasure

variable [DecidableEq AlphaCircle] [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The Euler measure of a transported domain, for Euler characteristic one on the bigon and the
strips, gains the coefficient of `∂E` on the segment starting at `a`: the strips and the bigon
bring in their multiplicities in the Euler characteristic term, and the copies and the points of
`C` take all of it away again in point measure but this coefficient. -/
theorem eulerMeasure_handleSlide_handleSlideDomain (χ : Region → ℤ) (E : Region → ℤ) :
    (H.handleSlide h).eulerMeasure (Sum.elim χ 1) (H.handleSlideDomain a c E) =
      H.eulerMeasure χ E + H.alphaBoundary E a := by
  set s : ℚ := (H.alphaBoundary E a : ℚ) with hs
  -- The multiplicity on every new region, uniformly: the bigon carries `E(R) = E(R_c)`.
  have hinr (q : {q // H.alpha q = .inr C}) : (H.handleSlideDomain a c E (.inr q) : ℚ) =
      E (H.alphaRight (.inl q)) - s + if q = c then s else 0 := by
    by_cases hqc : q = c
    · subst hqc
      simp [hs, h.alphaRight_eq_alphaLeft]
    · simp [hqc, hs]
  -- The points of `C` lose `s / 2` each, so `#C * s / 2` in all.
  have hsplit : ∑ p, (if H.alpha p = .inr C then s / 2 else 0) =
      ∑ _q : {q // H.alpha q = .inr C}, s / 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  -- The copies have point measure `∑ (E(R_q) + E(R_{q⁻}) - s) / 2 = ∑ (E(R_q) - s / 2)`.
  have hcopy : ∑ q : {q // H.alpha q = .inr C},
      ((E (H.alphaRight (.inl q)) : ℚ) + E (H.alphaRight (.inl ((H.circleNext C).symm q))) - s) /
        2 = ∑ q : {q // H.alpha q = .inr C}, ((E (H.alphaRight (.inl q)) : ℚ) - s / 2) := by
    have hshift := Equiv.sum_comp (H.circleNext C).symm
      fun q : {q // H.alpha q = .inr C} => (E (H.alphaRight (.inl q)) : ℚ) / 2
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc ∑ q : {q // H.alpha q = .inr C},
          (((E (H.alphaRight (.inl q)) : ℚ) +
            E (H.alphaRight (.inl ((H.circleNext C).symm q))) - s) / 2 -
            ((E (H.alphaRight (.inl q)) : ℚ) - s / 2))
        = ∑ q : {q // H.alpha q = .inr C},
            ((E (H.alphaRight (.inl ((H.circleNext C).symm q))) : ℚ) / 2 -
              (E (H.alphaRight (.inl q)) : ℚ) / 2) :=
          Finset.sum_congr rfl fun q _ => by ring
      _ = 0 := by rw [Finset.sum_sub_distrib, hshift, sub_self]
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Int.cast_one, one_mul,
    handleSlideDomain_inl, pointMeasure_handleSlide_handleSlideDomain_inl h,
    pointMeasure_handleSlide_handleSlideDomain_inr h, hinr, ← hs, Finset.sum_sub_distrib, hsplit,
    hcopy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, nsmul_eq_mul, borderPointMultiplicity_handleSlide_handleSlideDomain h]
  ring

/-- **The grading of domains is unchanged by a handle slide**: a transported domain between old
generators has the grading of the original domain, for Euler characteristic one on the bigon and
the strips. -/
@[simp]
theorem domainGrading_handleSlide_handleSlideDomain (χ : Region → ℤ) (x y : H.Generator)
    (E : Region → ℤ) :
    (H.handleSlide h).domainGrading (Sum.elim χ 1) (H.handleSlideGenerator h x)
        (H.handleSlideGenerator h y) (H.handleSlideDomain a c E) = H.domainGrading χ x y E := by
  ext
  · simp only [domainGrading_maslov, eulerMeasure_handleSlide_handleSlideDomain h,
      generatorPointMeasure_handleSlide_handleSlideGenerator h]
    ring
  · simp only [domainGrading_boundary, borderClass_handleSlide_handleSlideDomain h]

/-- The gradings of the periodic domains at an old generator are unchanged by a handle slide. -/
@[simp]
theorem periodicGradings_handleSlide (χ : Region → ℤ) (x : H.Generator) :
    (H.handleSlide h).periodicGradings (Sum.elim χ 1) (H.handleSlideGenerator h x) =
      H.periodicGradings χ x := by
  ext b
  simp only [mem_periodicGradings_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨hQeq, hQ'⟩ := (mem_periodicDomains_handleSlide_iff h).mp hQ
    exact ⟨_, hQ', by
      rw [hQeq, domainGrading_handleSlide_handleSlideDomain h, handleSlideDomain_comp_inl]⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr hQ,
      domainGrading_handleSlide_handleSlideDomain h ..⟩

end Grading

end BorderedHeegaardRegionSystem

end TauCeti
