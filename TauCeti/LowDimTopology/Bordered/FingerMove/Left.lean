/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove
public import TauCeti.LowDimTopology.Bordered.Reverse.Beta

/-!
# Finger moves of a bordered diagram across a `β`-arc having the finger on its left

The finger move `TauCeti.BorderedHeegaardRegionSystem.fingerMove` pushes a finger of an
`α`-segment through the region `R` to its left and across a `β`-arc having `R` to its *right*.
Winding an `α`-curve along a curve dual to it, as in the construction of admissible and
provincially admissible bordered diagrams, pushes such a finger across the `β`-arcs of consecutive
regions, and these arcs may have the region of the finger on either side, depending on the
orientations of their `β`-circles. This file constructs the move across a `β`-arc having `R` to its
*left* (`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`), as
`TauCeti.LowDimTopology.Heegaard.FingerMove.Left` does for closed diagrams.

**Construction.** Reversing the orientations of the `β`-circles
(`TauCeti.BorderedHeegaardRegionSystem.reverseBeta`) exchanges the two sides of every `β`-arc. So
the move is the finger move of the reversed diagram, with the orientations of the `β`-circles
reversed back afterwards. Its data are a finger path `P` of the reversed diagram
(`H.reverseBeta.IsFingerPath P`). Read in the original diagram, the finger crosses the `β`-arc
ending at `P.betaStart`, which starts at `H.betaNext.symm P.betaStart`, and the condition that the
region of the finger lies to its left is the first condition of a finger path in the reversed
diagram, which reads `H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart)`.
The `β`-sides recorded by the cut sets of `P` are those of the reversed arcs: the left (right) side
of the reversed arc starting at `q` is the right (left) side of the original arc ending at `q`.

**The new diagram.** As for `fingerMove`, the finger crosses the `β`-arc in the new points
`Sum.inr 0` and then `Sum.inr 1` along the `α`-curve, the cut-off piece of `R` is the new region
`Sum.inr 0` and the tip of the finger is the bigon `Sum.inr 1`; the arcs, their ends and the
pointed matched circle are unchanged. Along the `β`-circle, however, the new points follow each
other in the *opposite* order: the `β`-arc from `H.betaNext.symm P.betaStart` to `P.betaStart` is
cut into arcs through `Sum.inr 1` and then `Sum.inr 0`.

**Corners.** Every crossing is positive in the diagram or in the reversed diagram
(`TauCeti.BorderedHeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`), so at every crossing
`p` the corner on the left of the outgoing `α`-segment has a finger move through it along
`TauCeti.BorderedHeegaardRegionSystem.FingerPath.corner p`: `fingerMove` at a positive crossing,
and `leftFingerMove` otherwise
(`TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`).

**Domains.** Since reversing the `β`-circles changes neither the domains between generators, nor
their border classes, nor the periodic and provincial periodic domains, the transport of domains
of the finger move of the reversed diagram, `H.reverseBeta.fingerMoveDomain P`, has all the
properties of the transport of `fingerMove`:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them
  (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`), and transported
  domains keep their border classes
  (`TauCeti.BorderedHeegaardRegionSystem.borderClass_leftFingerMove_fingerMoveDomain`);
* the periodic and the provincial periodic domains of the two diagrams correspond under transport
  (`TauCeti.BorderedHeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`,
  `TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveProvincialPeriodicDomainsEquiv`);
* admissibility and provincial admissibility pass to the new diagram
  (`TauCeti.BorderedHeegaardRegionSystem.Admissible.leftFingerMove`,
  `TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.leftFingerMove`).

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`: the finger move across a `β`-arc having
  the region of the finger to its left.
* `TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveGenerator`: an old generator in the new
  diagram.
* `TauCeti.BorderedHeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv` and
  `TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveProvincialPeriodicDomainsEquiv`: the
  identifications of the periodic and of the provincial periodic domains.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`: at every crossing a
  corner finger move, `fingerMove` or `leftFingerMove`, applies.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`: domains between old
  generators.
* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_leftFingerMove_iff` and
  `TauCeti.BorderedHeegaardRegionSystem.mem_provincialPeriodicDomains_leftFingerMove_iff`: periodic
  and provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.Admissible.leftFingerMove` and
  `TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.leftFingerMove`: admissibility and
  provincial admissibility are preserved.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, achieved by isotopies
  of the `α`-curves.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (winding a curve to make a diagram
  admissible).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-! ### Corners -/

/-- A crossing is positive in the reversed diagram exactly when it has the second of the two local
orientations allowed by `TauCeti.HeegaardRegionSystem.IsCrossingCompatible` in the original
diagram. -/
theorem isPositiveCrossing_reverseBeta_iff {p : Point} :
    H.reverseBeta.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm (.inl p)) = H.betaRight (H.betaNext.symm p) ∧
        H.alphaRight (H.alphaNext.symm (.inl p)) = H.betaRight p ∧
          H.alphaLeft (.inl p) = H.betaLeft (H.betaNext.symm p) ∧
            H.alphaRight (.inl p) = H.betaLeft p := by
  simp [isPositiveCrossing_iff]

/-- Every crossing is positive either in the diagram or in the diagram with the orientations of the
`β`-circles reversed. -/
theorem isPositiveCrossing_or_reverseBeta (p : Point) :
    H.IsPositiveCrossing p ∨ H.reverseBeta.IsPositiveCrossing p := by
  rw [isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
  exact HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-- The regions beside the boundary intervals after a finger move do not see the orientations of
the `β`-circles. -/
@[simp]
theorem fingerMoveBorderRegion_reverseBeta (P : FingerPath Point Arc n) :
    H.reverseBeta.fingerMoveBorderRegion P = H.fingerMoveBorderRegion P := by
  ext i
  rw [fingerMoveBorderRegion_apply, fingerMoveBorderRegion_apply, reverseBeta_borderRegion]

variable [DecidableEq Point] [DecidableEq Arc]

/-- At every crossing `p` a corner finger move of the `α`-segment starting at `p` applies: across
the `β`-arc starting at `p` when the crossing is positive
(`TauCeti.BorderedHeegaardRegionSystem.fingerMove`), and otherwise across the `β`-arc ending at
`p`, which then has the region of the finger to its left
(`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`). -/
theorem isFingerPath_corner_or_reverseBeta (p : Point) :
    H.IsFingerPath (.corner p) ∨ H.reverseBeta.IsFingerPath (.corner p) :=
  (H.isPositiveCrossing_or_reverseBeta p).imp H.isFingerPath_corner
    H.reverseBeta.isFingerPath_corner

/-! ### The construction -/

variable {P : FingerPath Point Arc n} (hP : H.reverseBeta.IsFingerPath P)

variable {H} in
/-- The region of the finger of a finger path of the reversed diagram, to the left of the
`α`-segment starting at `P.alphaStart`, is the region to the left of the `β`-arc ending at
`P.betaStart`. -/
theorem IsFingerPath.alphaLeft_alphaStart_eq_betaLeft_betaNext_symm_betaStart
    (hP : H.reverseBeta.IsFingerPath P) :
    H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart) := by
  simpa using hP.alphaLeft_alphaStart_eq_betaRight_betaStart

/-- **The finger move across a `β`-arc having the region of the finger to its left.** Push a finger
of the `α`-segment starting at `P.alphaStart` through the region `R` to its left and across the
`β`-arc ending at `P.betaStart`, which has `R` to its left. This is the finger move of the diagram
with reversed `β`-circles, in which that arc starts at `P.betaStart` and has `R` to its right, with
the `β`-circles reversed back. The finger crosses the `β`-arc in the new points `Sum.inr 0` and
then `Sum.inr 1` along the `α`-curve, and `Sum.inr 1` and then `Sum.inr 0` along the `β`-circle. It
cuts `R` into the piece `Sum.inr 0` recorded by `P` and the rest, and its tip is the bigon
`Sum.inr 1`. -/
def leftFingerMove :
    BorderedHeegaardRegionSystem g n Arc AlphaCircle (Point ⊕ Fin 2) (Region ⊕ Fin 2) :=
  (H.reverseBeta.fingerMove hP).reverseBeta

theorem leftFingerMove_def : H.leftFingerMove hP = (H.reverseBeta.fingerMove hP).reverseBeta :=
  (rfl)

/-- Reversing the `β`-circles of the new diagram gives the finger move of the reversed diagram. -/
@[simp]
theorem reverseBeta_leftFingerMove :
    (H.leftFingerMove hP).reverseBeta = H.reverseBeta.fingerMove hP :=
  reverseBeta_reverseBeta _

/-! ### The curves and regions of the new diagram -/

/-- The new points lie on the `α`-curve of the start of the `α`-segment of the finger. -/
@[simp]
theorem leftFingerMove_alpha :
    (H.leftFingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alphaCurve P.alphaStart := by
  rw [leftFingerMove_def, reverseBeta_alpha, fingerMove_alpha, reverseBeta_alpha,
    reverseBeta_alphaCurve]

/-- The new points lie on the `β`-circle of `P.betaStart`, the end of the `β`-arc of the finger. -/
@[simp]
theorem leftFingerMove_beta :
    (H.leftFingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart := by
  rw [leftFingerMove_def, reverseBeta_beta, fingerMove_beta, reverseBeta_beta]

/-- The ends of the arcs on the boundary are unchanged. -/
@[simp]
theorem leftFingerMove_arcEnd : (H.leftFingerMove hP).arcEnd = H.arcEnd := by
  rw [leftFingerMove_def, reverseBeta_arcEnd, fingerMove_arcEnd, reverseBeta_arcEnd]

/-- The matching of the boundary points is unchanged. -/
@[simp]
theorem leftFingerMove_matching : (H.leftFingerMove hP).matching = H.matching := by
  rw [leftFingerMove_def, reverseBeta_matching, fingerMove_matching, reverseBeta_matching]

/-- The successor along the `α`-curves after a finger move does not see the orientations of the
`β`-circles. -/
@[simp]
theorem fingerMoveAlphaNext_reverseBeta (P : FingerPath Point Arc n) :
    H.reverseBeta.fingerMoveAlphaNext P = H.fingerMoveAlphaNext P := by
  rw [fingerMoveAlphaNext_def, fingerMoveAlphaNext_def, reverseBeta_alphaNext]

/-- Along the `α`-curves the left finger move splices in the new points as the finger move does:
`Sum.inr 0` and then `Sum.inr 1` follow the start of the `α`-segment of the finger. -/
@[simp]
theorem leftFingerMove_alphaNext :
    (H.leftFingerMove hP).alphaNext = H.fingerMoveAlphaNext P := by
  rw [leftFingerMove_def, reverseBeta_alphaNext, fingerMove_alphaNext,
    fingerMoveAlphaNext_reverseBeta]

/-- The regions to the left of the `α`-segments are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaLeft :
    (H.leftFingerMove hP).alphaLeft = H.reverseBeta.fingerMoveAlphaLeft P := by
  rw [leftFingerMove_def, reverseBeta_alphaLeft, fingerMove_alphaLeft]

/-- The regions to the right of the `α`-segments are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaRight :
    (H.leftFingerMove hP).alphaRight = H.reverseBeta.fingerMoveAlphaRight P := by
  rw [leftFingerMove_def, reverseBeta_alphaRight, fingerMove_alphaRight]

/-- The successor along the `β`-circles after the move is the predecessor in the finger move of
the reversed diagram. -/
theorem leftFingerMove_betaNext :
    (H.leftFingerMove hP).betaNext = (H.reverseBeta.fingerMoveBetaNext P).symm := by
  rw [leftFingerMove_def, reverseBeta_betaNext, fingerMove_betaNext]

/-- The region to the left of the `β`-arc starting at `q` is the region to the right of the arc of
the finger move of the reversed diagram ending at `q`. -/
@[simp]
theorem leftFingerMove_betaLeft (q : Point ⊕ Fin 2) :
    (H.leftFingerMove hP).betaLeft q =
      H.reverseBeta.fingerMoveBetaRight P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [leftFingerMove_def, reverseBeta_betaLeft, fingerMove_betaRight, fingerMove_betaNext]

/-- The region to the right of the `β`-arc starting at `q` is the region to the left of the arc of
the finger move of the reversed diagram ending at `q`. -/
@[simp]
theorem leftFingerMove_betaRight (q : Point ⊕ Fin 2) :
    (H.leftFingerMove hP).betaRight q =
      H.reverseBeta.fingerMoveBetaLeft P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [leftFingerMove_def, reverseBeta_betaRight, fingerMove_betaLeft, fingerMove_betaNext]

/-- The regions beside the boundary intervals are those of the finger move: the cut-off piece for
the intervals recorded by `P`, and the old regions for the others. -/
@[simp]
theorem leftFingerMove_borderRegion :
    (H.leftFingerMove hP).borderRegion = H.fingerMoveBorderRegion P := by
  rw [leftFingerMove_def, reverseBeta_borderRegion, fingerMove_borderRegion,
    fingerMoveBorderRegion_reverseBeta]

/-- The `β`-arc of the finger, from `H.betaNext.symm P.betaStart` to `P.betaStart`, first meets the
new point `Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inl_betaNext_symm_betaStart :
    (H.leftFingerMove hP).betaNext (.inl (H.betaNext.symm P.betaStart)) = .inr 1 := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_betaNext_betaStart P

/-- Along the `β`-circle the new point `Sum.inr 0` follows `Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_one : (H.leftFingerMove hP).betaNext (.inr 1) = .inr 0 := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_one]

/-- After `Sum.inr 0` the `β`-arc of the finger reaches `P.betaStart`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_zero :
    (H.leftFingerMove hP).betaNext (.inr 0) = .inl P.betaStart := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero]

/-- Away from the `β`-arc of the finger, the successor along the `β`-circles is unchanged. -/
@[simp]
theorem leftFingerMove_betaNext_inl_of_ne {q : Point} (hq : q ≠ H.betaNext.symm P.betaStart) :
    (H.leftFingerMove hP).betaNext (.inl q) = .inl (H.betaNext q) := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_of_ne (P := P) (by simpa using hq)

/-! ### Generators -/

/-- A generator of the original diagram is a generator of the diagram after the move, using neither
of the new points. -/
def leftFingerMoveGenerator (x : H.Generator) : (H.leftFingerMove hP).Generator :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv
    (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))

/-- The point of `H.leftFingerMoveGenerator hP x` on the `β`-circle `j` is that of `x`. -/
@[simp]
theorem leftFingerMoveGenerator_point (x : H.Generator) (j : Fin g) :
    (H.leftFingerMoveGenerator hP x).point j = .inl (x.point j) := by
  simp [leftFingerMoveGenerator]

theorem leftFingerMoveGenerator_injective : Function.Injective (H.leftFingerMoveGenerator hP) :=
  ((H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv.injective.comp
    (H.reverseBeta.fingerMoveGenerator_injective hP)).comp H.reverseBetaGeneratorEquiv.injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem leftFingerMoveGenerator_inj {x y : H.Generator} :
    H.leftFingerMoveGenerator hP x = H.leftFingerMoveGenerator hP y ↔ x = y :=
  (H.leftFingerMoveGenerator_injective hP).eq_iff

/-- An old generator occupies the same `α`-arcs in the new diagram. -/
@[simp]
theorem occupied_leftFingerMoveGenerator (x : H.Generator) :
    (H.leftFingerMove hP).occupied (H.leftFingerMoveGenerator hP x) = H.occupied x :=
  ((H.reverseBeta.fingerMove hP).occupied_reverseBetaGeneratorEquiv _).trans <|
    (H.reverseBeta.occupied_fingerMoveGenerator hP _).trans (H.occupied_reverseBetaGeneratorEquiv x)

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_leftFingerMoveGenerator (x : H.Generator) :
    (H.leftFingerMove hP).generatorChain (H.leftFingerMoveGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 :=
  ((H.reverseBeta.fingerMove hP).generatorChain_reverseBetaGeneratorEquiv _).trans <|
    (H.reverseBeta.generatorChain_fingerMoveGenerator hP _).trans <| by
      rw [generatorChain_reverseBetaGeneratorEquiv]

/-! ### Domains and periodic domains -/

variable {hP} {x y : H.Generator} in
/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_leftFingerMove_fingerMoveDomain_iff {D : Region → ℤ} :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) (H.reverseBeta.fingerMoveDomain P D) ↔
      H.IsDomainBetween x y D :=
  (isDomainBetween_reverseBeta _).trans <|
    (H.reverseBeta.isDomainBetween_fingerMove_fingerMoveDomain_iff).trans <|
      isDomainBetween_reverseBeta _

variable {hP} {x y : H.Generator} in
/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_leftFingerMove_iff {D : Region ⊕ Fin 2 → ℤ} :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) D ↔
      D = H.reverseBeta.fingerMoveDomain P (D ∘ Sum.inl) ∧ H.IsDomainBetween x y (D ∘ Sum.inl) :=
  (isDomainBetween_reverseBeta _).trans <|
    (H.reverseBeta.isDomainBetween_fingerMove_iff).trans <| and_congr_right' <|
      isDomainBetween_reverseBeta _

/-- **The border class is unchanged by the move**: a transported domain has the old multiplicities
beside the intervals of the boundary. -/
@[simp]
theorem borderClass_leftFingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.leftFingerMove hP).borderClass (H.reverseBeta.fingerMoveDomain P D) = H.borderClass D := by
  rw [leftFingerMove_def, borderClass_reverseBeta, borderClass_fingerMove_fingerMoveDomain,
    borderClass_reverseBeta]

/-- The new diagram has the periodic domains of the finger move of the reversed diagram. -/
@[simp]
theorem periodicDomains_leftFingerMove :
    (H.leftFingerMove hP).periodicDomains = (H.reverseBeta.fingerMove hP).periodicDomains :=
  periodicDomains_reverseBeta _

/-- The new diagram has the provincial periodic domains of the finger move of the reversed
diagram. -/
@[simp]
theorem provincialPeriodicDomains_leftFingerMove :
    (H.leftFingerMove hP).provincialPeriodicDomains =
      (H.reverseBeta.fingerMove hP).provincialPeriodicDomains :=
  provincialPeriodicDomains_reverseBeta _

variable {hP} in
/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem fingerMoveDomain_mem_periodicDomains_leftFingerMove_iff {Q : Region → ℤ} :
    H.reverseBeta.fingerMoveDomain P Q ∈ (H.leftFingerMove hP).periodicDomains ↔
      Q ∈ H.periodicDomains := by
  rw [periodicDomains_leftFingerMove,
    H.reverseBeta.fingerMoveDomain_mem_periodicDomains_fingerMove_iff, periodicDomains_reverseBeta]

variable {hP} in
/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_leftFingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.leftFingerMove hP).periodicDomains ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [periodicDomains_leftFingerMove, H.reverseBeta.mem_periodicDomains_fingerMove_iff,
    periodicDomains_reverseBeta]

variable {hP} in
/-- A transported domain is a provincial periodic domain in the new diagram exactly when it is one
in the old diagram. -/
theorem fingerMoveDomain_mem_provincialPeriodicDomains_leftFingerMove_iff {Q : Region → ℤ} :
    H.reverseBeta.fingerMoveDomain P Q ∈ (H.leftFingerMove hP).provincialPeriodicDomains ↔
      Q ∈ H.provincialPeriodicDomains := by
  rw [provincialPeriodicDomains_leftFingerMove,
    H.reverseBeta.fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff,
    provincialPeriodicDomains_reverseBeta]

variable {hP} in
/-- A domain of the new diagram is a provincial periodic domain exactly when it is the transport of
its restriction to the old regions and that restriction is a provincial periodic domain. -/
theorem mem_provincialPeriodicDomains_leftFingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.leftFingerMove hP).provincialPeriodicDomains ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧
        Q ∘ Sum.inl ∈ H.provincialPeriodicDomains := by
  rw [provincialPeriodicDomains_leftFingerMove,
    H.reverseBeta.mem_provincialPeriodicDomains_fingerMove_iff,
    provincialPeriodicDomains_reverseBeta]

/-- **The periodic domains are unchanged by the move**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def leftFingerMovePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.leftFingerMove hP).periodicDomains :=
  (AddEquiv.addSubgroupCongr H.periodicDomains_reverseBeta.symm).trans <|
    (H.reverseBeta.fingerMovePeriodicDomainsEquiv hP).trans <|
      AddEquiv.addSubgroupCongr (H.periodicDomains_leftFingerMove hP).symm

@[simp]
theorem coe_leftFingerMovePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.leftFingerMovePeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.reverseBeta.fingerMoveDomain P Q := by
  simp [leftFingerMovePeriodicDomainsEquiv]

@[simp]
theorem coe_leftFingerMovePeriodicDomainsEquiv_symm_apply
    (Q : (H.leftFingerMove hP).periodicDomains) :
    ((H.leftFingerMovePeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl := by
  simp [leftFingerMovePeriodicDomainsEquiv]

/-- **The provincial periodic domains are unchanged by the move**: transporting domains identifies
the provincial periodic domains of the original diagram with those of the new one. -/
def leftFingerMoveProvincialPeriodicDomainsEquiv :
    H.provincialPeriodicDomains ≃+ (H.leftFingerMove hP).provincialPeriodicDomains :=
  (AddEquiv.addSubgroupCongr H.provincialPeriodicDomains_reverseBeta.symm).trans <|
    (H.reverseBeta.fingerMoveProvincialPeriodicDomainsEquiv hP).trans <|
      AddEquiv.addSubgroupCongr (H.provincialPeriodicDomains_leftFingerMove hP).symm

@[simp]
theorem coe_leftFingerMoveProvincialPeriodicDomainsEquiv_apply (Q : H.provincialPeriodicDomains) :
    (H.leftFingerMoveProvincialPeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.reverseBeta.fingerMoveDomain P Q := by
  simp [leftFingerMoveProvincialPeriodicDomainsEquiv]

@[simp]
theorem coe_leftFingerMoveProvincialPeriodicDomainsEquiv_symm_apply
    (Q : (H.leftFingerMove hP).provincialPeriodicDomains) :
    ((H.leftFingerMoveProvincialPeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl := by
  simp [leftFingerMoveProvincialPeriodicDomainsEquiv]

/-- The move preserves admissibility: a nonnegative periodic domain of the new diagram restricts to
a nonnegative periodic domain of the old one. -/
theorem Admissible.leftFingerMove (h : H.Admissible) : (H.leftFingerMove hP).Admissible :=
  (admissible_reverseBeta _).2 <|
    Admissible.fingerMove (H := H.reverseBeta) hP ((admissible_reverseBeta H).2 h)

/-- The move preserves provincial admissibility: a nonnegative provincial periodic domain of the
new diagram restricts to a nonnegative provincial periodic domain of the old one. -/
theorem ProvinciallyAdmissible.leftFingerMove (h : H.ProvinciallyAdmissible) :
    (H.leftFingerMove hP).ProvinciallyAdmissible :=
  (provinciallyAdmissible_reverseBeta _).2 <|
    ProvinciallyAdmissible.fingerMove (H := H.reverseBeta) hP
      ((provinciallyAdmissible_reverseBeta H).2 h)

end BorderedHeegaardRegionSystem

end TauCeti
