/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite
public import TauCeti.LowDimTopology.Heegaard.Periodic.Transport

/-!
# Transporting periodic domains along handle slides

A periodic transport (`TauCeti.HeegaardRegionSystem.PeriodicTransport`) records what a sequence of
moves does to the periodic domains of a pointed Heegaard diagram: an identification of the periodic
domains, a map of generators, and the law that transported periodic domains keep their Maslov
indices at transported generators. This file extends periodic transports along handle slides of
their target diagram, in both orientations of the curve slid over.

A handle slide of `H'` transports every domain `E` of `H'` to the domain
`TauCeti.HeegaardRegionSystem.handleSlideDomain` of the new diagram with the same multiplicities on
the old region labels, and identifies the periodic domains of the two diagrams
(`TauCeti.HeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`); with Euler characteristic one on
the bigon and the strips of the slide, the transport of a domain between old generators keeps its
Maslov index (`TauCeti.HeegaardRegionSystem.maslovIndex_handleSlide_handleSlideDomain`). So a
periodic transport into `H'` extends along the slide
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.handleSlide`), and the extension keeps the old
regions (`TauCeti.HeegaardRegionSystem.PeriodicTransport.extendedBy_handleSlide`): a winding region,
on which the transported periodic domains have the multiplicities required by the admissibility
criteria of `TauCeti.LowDimTopology.Heegaard.Periodic.Transport`, is still a winding region after
the slide. The same holds for a slide over a curve oriented oppositely along the region of the
slide (`TauCeti.HeegaardRegionSystem.PeriodicTransport.oppositeHandleSlide`).

Together with the finger moves, reversals and exchanges of
`TauCeti.LowDimTopology.Heegaard.Periodic.Transport` and the stabilizations and destabilizations of
`TauCeti.LowDimTopology.Heegaard.Periodic.Transport.Stabilization`, this lets given winding regions,
present before a sequence of these moves, serve every diagram of the sequence, with the single
winding amount provided by those criteria. Placing the winding regions in a diagram is not done
here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.handleSlide`: the extension of a periodic
  transport along a handle slide of its target.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.oppositeHandleSlide`: the extension along a
  handle slide over a curve oriented oppositely along the region of the slide.

## Main results

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.extendedBy_handleSlide` and
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.extendedBy_oppositeHandleSlide`: the extensions
  keep the old regions.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (admissible diagrams by winding,
  Lemmas 5.2 and 5.4) and §7 (handle slide invariance and Proposition 7.2).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

namespace PeriodicTransport

universe u v w u' v' w'

variable {n n' : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
  [Fintype Point] [Fintype Region] [DecidableEq Region]
  [Fintype Point'] [Fintype Region'] [DecidableEq Region'] [DecidableEq Point']
  {H : HeegaardRegionSystem n Point Region Basepoint} {χ : Region → ℤ}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
  (T : PeriodicTransport H χ H' χ') {a c : Point'}

section HandleSlide

variable (h : H'.IsHandleSlideArc a c)

/-- The extension of a periodic transport into `H'` along a handle slide of `H'`, for Euler
characteristic one on the bigon and the strips of the slide. -/
noncomputable def handleSlide : PeriodicTransport H χ (H'.handleSlide h) (Sum.elim χ' 1) where
  equiv := T.equiv.trans (handleSlidePeriodicDomainsEquiv h)
  generator := handleSlideGenerator h ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, coe_handleSlidePeriodicDomainsEquiv_apply]
    exact (maslovIndex_handleSlide_handleSlideDomain h χ' _ _ _).trans (T.maslovIndex_equiv x P)

@[simp]
theorem coe_handleSlide_equiv_apply (P : H.periodicDomains) :
    ((T.handleSlide h).equiv P : Region' ⊕ {q // H'.alpha q = H'.alpha c} → ℤ) =
      H'.handleSlideDomain a c (T.equiv P) := by
  simp [handleSlide]

@[simp]
theorem handleSlide_generator :
    (T.handleSlide h).generator = handleSlideGenerator h ∘ T.generator :=
  (rfl)

/-- A handle slide keeps the old regions, as the regions `Sum.inl r` of the new diagram. -/
theorem extendedBy_handleSlide : T.ExtendedBy (T.handleSlide h) :=
  extendedBy_iff.2 ⟨Sum.inl, fun P r => by simp⟩

end HandleSlide

section OppositeHandleSlide

variable (h : (H'.reverseAlpha {H'.alpha c}).IsHandleSlideArc a c)

/-- The extension of a periodic transport into `H'` along a handle slide of `H'` over a curve
oriented oppositely along the region of the slide, for Euler characteristic one on the bigon and the
strips of the slide. -/
noncomputable def oppositeHandleSlide :
    PeriodicTransport H χ (H'.oppositeHandleSlide h) (Sum.elim χ' 1) where
  equiv := T.equiv.trans (H'.oppositeHandleSlidePeriodicDomainsEquiv h)
  generator := H'.oppositeHandleSlideGenerator h ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, coe_oppositeHandleSlidePeriodicDomainsEquiv_apply]
    exact (H'.maslovIndex_oppositeHandleSlide_handleSlideDomain h χ' _ _ _).trans
      (T.maslovIndex_equiv x P)

@[simp]
theorem coe_oppositeHandleSlide_equiv_apply (P : H.periodicDomains) :
    ((T.oppositeHandleSlide h).equiv P : Region' ⊕
        {q // (H'.reverseAlpha {H'.alpha c}).alpha q = (H'.reverseAlpha {H'.alpha c}).alpha c} →
          ℤ) =
      (H'.reverseAlpha {H'.alpha c}).handleSlideDomain a c (T.equiv P) := by
  simp [oppositeHandleSlide]

@[simp]
theorem oppositeHandleSlide_generator :
    (T.oppositeHandleSlide h).generator = H'.oppositeHandleSlideGenerator h ∘ T.generator :=
  (rfl)

/-- A handle slide over a curve oriented oppositely along the region of the slide keeps the old
regions, as the regions `Sum.inl r` of the new diagram. -/
theorem extendedBy_oppositeHandleSlide : T.ExtendedBy (T.oppositeHandleSlide h) :=
  extendedBy_iff.2 ⟨Sum.inl, fun P r => by simp⟩

end OppositeHandleSlide

end PeriodicTransport

end HeegaardRegionSystem

end TauCeti
