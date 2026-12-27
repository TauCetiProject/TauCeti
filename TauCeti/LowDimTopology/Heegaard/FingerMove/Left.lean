/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Summand
public import TauCeti.LowDimTopology.Heegaard.Reverse.Summand

/-!
# Finger moves across a `β`-arc having the finger on its left

The finger move `TauCeti.HeegaardRegionSystem.fingerMove` pushes a finger of an `α`-arc through the
region `R` to its left and across a `β`-arc having `R` to its *right*. Winding an `α`-curve along
a curve on the surface, as in the construction of admissible diagrams, pushes such a finger across
the `β`-arcs of consecutive regions, and these arcs may have the region of the finger on either
side, depending on the orientations of their `β`-curves. This file constructs the move across a
`β`-arc having `R` to its *left* (`TauCeti.HeegaardRegionSystem.leftFingerMove`).

**Construction.** Reversing the orientations of the `β`-curves
(`TauCeti.HeegaardRegionSystem.reverseBeta`) exchanges the two sides of every `β`-arc. So the move
is the finger move of the reversed diagram, with the orientations of the `β`-curves reversed back
afterwards. Its data are a finger path `P` of the reversed diagram
(`H.reverseBeta.IsFingerPath P`). Read in the original diagram, the finger crosses the `β`-arc
ending at `P.betaStart`, which starts at `H.betaNext.symm P.betaStart`, and the condition that the
region of the finger lies to its left is the first condition of a finger path in the reversed
diagram, `H.reverseBeta.alphaLeft P.alphaStart = H.reverseBeta.betaRight P.betaStart`, which reads
`H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart)`. The `β`-sides recorded by
the cut sets of `P` are those of the reversed arcs: the left (right) side of the reversed arc
starting at `q` is the right (left) side of the original arc ending at `q`.

**The new diagram.** As for `fingerMove`, the finger crosses the `β`-arc in the new points
`Sum.inr 0` and then `Sum.inr 1` along the `α`-curve, the cut-off piece of `R` is the new region
`Sum.inr 0` and the tip of the finger is the bigon `Sum.inr 1`. Along the `β`-curve, however, the
new points follow each other in the *opposite* order: the `β`-arc from `H.betaNext.symm P.betaStart`
to `P.betaStart` is cut into arcs through `Sum.inr 1` and then `Sum.inr 0`
(`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inl_betaNext_symm_betaStart`,
`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inr_one`,
`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inr_zero`).

**Generators.** Reversing the `β`-curves back does not change the curve labels of the intersection
points, so the generators of the new diagram are those of the finger move of the reversed diagram
(`TauCeti.HeegaardRegionSystem.leftFingerMoveGeneratorEquiv`), joined by the same domains
(`TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_leftFingerMoveGeneratorEquiv`) with
the same Maslov indices
(`TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_leftFingerMoveGeneratorEquiv`). This is
how results about the finger move of the reversed diagram are read in the new diagram.

**Domains.** Since reversing the `β`-curves changes neither the domains between generators, nor the
periodic domains, nor the Maslov indices, the transport of domains of the finger move of the
reversed diagram, `H.reverseBeta.fingerMoveDomain P`, has all the properties of the transport of
`fingerMove`: a domain of the new diagram connects two old generators exactly when it is the
transport of its restriction to the old regions and that restriction connects them
(`TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`); the periodic domains of the two
diagrams correspond (`TauCeti.HeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`); transported
domains keep their Maslov indices
(`TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_fingerMoveDomain`); weak
admissibility, and weak and strong admissibility at an old generator, pass to the new diagram; and
the relative grading of old generators is unchanged
(`TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove`,
`TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`, from
`TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove` for the reversed diagram and
`TauCeti.HeegaardRegionSystem.relativeGrading_reverseBeta`).
Along the `α`-curves and for the Euler characteristics of the new regions, the two moves agree:
`TauCeti.HeegaardRegionSystem.fingerMoveAlphaNext` and
`TauCeti.HeegaardRegionSystem.fingerMoveEuler` do not see the orientations of the `β`-curves
(`TauCeti.HeegaardRegionSystem.fingerMoveAlphaNext_reverseBeta`,
`TauCeti.HeegaardRegionSystem.fingerMoveEuler_reverseBeta`).

**Corners.** Every crossing is positive in the diagram or in the reversed diagram
(`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`), so at every crossing `p` the
corner on the left of the outgoing `α`-arc has a finger move through it along
`TauCeti.HeegaardRegionSystem.FingerPath.corner p`. At a positive crossing this corner lies between
the outgoing `α`-arc and the outgoing `β`-arc, and the move is `fingerMove`. At a crossing positive
in the reversed diagram it lies between the outgoing `α`-arc and the `β`-arc ending at `p`, and the
move is `leftFingerMove`, with the finger path given by
`TauCeti.HeegaardRegionSystem.isFingerPath_corner` of the reversed diagram
(`TauCeti.HeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`).

**`ε`-classes.** Reversing the `β`-curves identifies the groups in which the classes `ε(x, y)`
live and carries `ε(x, y)` to `ε(x, y)`
(`TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`).
Composing these identifications with the subdivision of chains along the finger move of the
reversed diagram (`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`) gives an injective
homomorphism of curve homology groups
(`TauCeti.HeegaardRegionSystem.leftFingerMoveCurveHomology`) carrying `ε(x, y)` to the class of
the same old generators in the new diagram
(`TauCeti.HeegaardRegionSystem.epsilon_leftFingerMoveGenerator`). So the move preserves and
reflects lying in the same `ε`-class
(`TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`), and embeds the
`ε`-classes of the old diagram into those of the new one, compatibly with their differences
(`TauCeti.HeegaardRegionSystem.leftFingerMoveEpsilonClassEmbedding`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.leftFingerMove`: the finger move across a `β`-arc having the
  region of the finger to its left.
* `TauCeti.HeegaardRegionSystem.leftFingerMoveGeneratorEquiv`: the generators of the new diagram
  are those of the finger move of the reversed diagram.
* `TauCeti.HeegaardRegionSystem.leftFingerMoveGenerator`: an old generator in the new diagram.
* `TauCeti.HeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`: the periodic domains of the
  two diagrams are identified by transport.
* `TauCeti.HeegaardRegionSystem.leftFingerMoveCurveHomology`: the homomorphism of curve homology
  groups.
* `TauCeti.HeegaardRegionSystem.leftFingerMoveEpsilonClassEmbedding`: the embedding of
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`: every crossing is positive in
  the diagram or in the reversed diagram.
* `TauCeti.HeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`: at every crossing a corner
  finger move, `fingerMove` or `leftFingerMove`, applies.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`: domains between old
  generators.
* `TauCeti.HeegaardRegionSystem.mem_periodicDomains_leftFingerMove_iff`: periodic domains.
* `TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_fingerMoveDomain`,
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_leftFingerMove`: Maslov indices are unchanged.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.leftFingerMove`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.leftFingerMove` and
  `TauCeti.HeegaardRegionSystem.StronglyAdmissible.leftFingerMove`: admissibility is preserved.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove` and
  `TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`: the relative grading of old
  generators is unchanged.
* `TauCeti.HeegaardRegionSystem.epsilon_leftFingerMoveGenerator` and
  `TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`: the move transports
  the classes `ε(x, y)`, and preserves and reflects lying in the same `ε`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`) and §5
  (winding a curve to make a diagram admissible).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- A crossing is positive in the reversed diagram exactly when it has the second of the two local
orientations allowed by `TauCeti.HeegaardRegionSystem.IsCrossingCompatible` in the original
diagram. -/
theorem isPositiveCrossing_reverseBeta_iff {p : Point} :
    H.reverseBeta.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm p) = H.betaRight (H.betaNext.symm p) ∧
        H.alphaRight (H.alphaNext.symm p) = H.betaRight p ∧
          H.alphaLeft p = H.betaLeft (H.betaNext.symm p) ∧ H.alphaRight p = H.betaLeft p := by
  simp [isPositiveCrossing_iff]

/-- Every crossing is positive either in the diagram or in the diagram with the orientations of the
`β`-curves reversed. -/
theorem isPositiveCrossing_or_reverseBeta (p : Point) :
    H.IsPositiveCrossing p ∨ H.reverseBeta.IsPositiveCrossing p := by
  rw [isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
  exact isCrossingCompatible_iff.1 (H.crossingCompatible p)

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

/-- At every crossing `p` a corner finger move of the `α`-arc starting at `p` applies: across the
`β`-arc starting at `p` when the crossing is positive (`TauCeti.HeegaardRegionSystem.fingerMove`),
and otherwise across the `β`-arc ending at `p`, which then has the region of the finger to its left
(`TauCeti.HeegaardRegionSystem.leftFingerMove`). -/
theorem isFingerPath_corner_or_reverseBeta (p : Point) :
    H.IsFingerPath (.corner p) ∨ H.reverseBeta.IsFingerPath (.corner p) :=
  (H.isPositiveCrossing_or_reverseBeta p).imp H.isFingerPath_corner
    H.reverseBeta.isFingerPath_corner

variable {H} in
/-- The region of the finger of a finger path of the reversed diagram, to the left of the `α`-arc
starting at `P.alphaStart`, is the region to the left of the `β`-arc ending at `P.betaStart`. -/
theorem IsFingerPath.alphaLeft_alphaStart_eq_betaLeft_betaNext_symm_betaStart
    (hP : H.reverseBeta.IsFingerPath P) :
    H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart) := by
  simpa using hP.alphaLeft_alphaStart_eq_betaRight_betaStart

/-- **The finger move across a `β`-arc having the region of the finger to its left.** Push a finger
of the `α`-arc starting at `P.alphaStart` through the region `R` to its left and across the
`β`-arc ending at `P.betaStart`, which has `R` to its left. This is the finger move of the diagram
with reversed `β`-curves, in which that arc starts at `P.betaStart` and has `R` to its right, with
the `β`-curves reversed back. The finger crosses the `β`-arc in the new points `Sum.inr 0` and then
`Sum.inr 1` along the `α`-curve, and `Sum.inr 1` and then `Sum.inr 0` along the `β`-curve. It
cuts `R` into the piece `Sum.inr 0` recorded by `P` and the rest, and its tip is the bigon
`Sum.inr 1`. -/
def leftFingerMove : HeegaardRegionSystem n (Point ⊕ Fin 2) (Region ⊕ Fin 2) Basepoint :=
  (H.reverseBeta.fingerMove hP).reverseBeta

theorem leftFingerMove_def : H.leftFingerMove hP = (H.reverseBeta.fingerMove hP).reverseBeta :=
  (rfl)

/-- Reversing the `β`-curves of the new diagram gives the finger move of the reversed diagram. -/
@[simp]
theorem reverseBeta_leftFingerMove :
    (H.leftFingerMove hP).reverseBeta = H.reverseBeta.fingerMove hP :=
  reverseBeta_reverseBeta _

/-! ### The curves and regions of the new diagram -/

/-- The new points lie on the `α`-curve of the start of the `α`-arc of the finger. -/
@[simp]
theorem leftFingerMove_alpha :
    (H.leftFingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alpha P.alphaStart := by
  rw [leftFingerMove_def, reverseBeta_alpha, fingerMove_alpha, reverseBeta_alpha]

/-- The new points lie on the `β`-curve of `P.betaStart`, the end of the `β`-arc of the finger. -/
@[simp]
theorem leftFingerMove_beta :
    (H.leftFingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart := by
  rw [leftFingerMove_def, reverseBeta_beta, fingerMove_beta, reverseBeta_beta]

/-- The regions to the left of the `α`-arcs are those of the finger move of the reversed diagram. -/
@[simp]
theorem leftFingerMove_alphaLeft :
    (H.leftFingerMove hP).alphaLeft = H.reverseBeta.fingerMoveAlphaLeft P := by
  rw [leftFingerMove_def, reverseBeta_alphaLeft, fingerMove_alphaLeft]

/-- The regions to the right of the `α`-arcs are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaRight :
    (H.leftFingerMove hP).alphaRight = H.reverseBeta.fingerMoveAlphaRight P := by
  rw [leftFingerMove_def, reverseBeta_alphaRight, fingerMove_alphaRight]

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

/-- The basepoints lie in the old regions containing them. -/
@[simp]
theorem leftFingerMove_basepoint : (H.leftFingerMove hP).basepoint = Sum.inl ∘ H.basepoint := by
  rw [leftFingerMove_def, reverseBeta_basepoint, fingerMove_basepoint, reverseBeta_basepoint]

/-! ### The order of the new points along the curves -/

/-- The successor along the `α`-curves after a finger move does not see the orientations of the
`β`-curves. -/
@[simp]
theorem fingerMoveAlphaNext_reverseBeta (P : FingerPath Point) :
    H.reverseBeta.fingerMoveAlphaNext P = H.fingerMoveAlphaNext P := by
  rw [fingerMoveAlphaNext_def, fingerMoveAlphaNext_def, reverseBeta_alphaNext]

/-- Along the `α`-curves the left finger move splices in the new points as the finger move does:
`Sum.inr 0` and then `Sum.inr 1` follow the start of the `α`-arc of the finger. -/
@[simp]
theorem leftFingerMove_alphaNext :
    (H.leftFingerMove hP).alphaNext = H.fingerMoveAlphaNext P := by
  rw [leftFingerMove_def, reverseBeta_alphaNext, fingerMove_alphaNext,
    fingerMoveAlphaNext_reverseBeta]

/-- The successor along the `β`-curves after the move is the predecessor in the finger move of the
reversed diagram. -/
theorem leftFingerMove_betaNext :
    (H.leftFingerMove hP).betaNext = (H.reverseBeta.fingerMoveBetaNext P).symm := by
  rw [leftFingerMove_def, reverseBeta_betaNext, fingerMove_betaNext]

/-- The `β`-arc of the finger, from `H.betaNext.symm P.betaStart` to `P.betaStart`, first meets the
new point `Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inl_betaNext_symm_betaStart :
    (H.leftFingerMove hP).betaNext (Sum.inl (H.betaNext.symm P.betaStart)) = Sum.inr 1 := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_betaNext_betaStart P

/-- Along the `β`-curve the new point `Sum.inr 0` follows `Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_one :
    (H.leftFingerMove hP).betaNext (Sum.inr 1) = Sum.inr 0 := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_one]

/-- After `Sum.inr 0` the `β`-arc of the finger reaches `P.betaStart`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_zero :
    (H.leftFingerMove hP).betaNext (Sum.inr 0) = Sum.inl P.betaStart := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero]

/-- Away from the `β`-arc of the finger, the successor along the `β`-curves is unchanged. -/
@[simp]
theorem leftFingerMove_betaNext_inl_of_ne {q : Point} (hq : q ≠ H.betaNext.symm P.betaStart) :
    (H.leftFingerMove hP).betaNext (Sum.inl q) = Sum.inl (H.betaNext q) := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_of_ne (P := P) (by simpa using hq)

/-! ### Generators -/

/-- **The generators of the new diagram** are those of the finger move of the reversed diagram:
reversing the `β`-curves back does not change the curve labels of the intersection points. -/
def leftFingerMoveGeneratorEquiv :
    (H.reverseBeta.fingerMove hP).Generator ≃ (H.leftFingerMove hP).Generator :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv

@[simp]
theorem leftFingerMoveGeneratorEquiv_fst (y : (H.reverseBeta.fingerMove hP).Generator) :
    (H.leftFingerMoveGeneratorEquiv hP y).1 = y.1 :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv_fst y

@[simp]
theorem coe_leftFingerMoveGeneratorEquiv_snd_apply (y : (H.reverseBeta.fingerMove hP).Generator)
    (i : Fin n) : ((H.leftFingerMoveGeneratorEquiv hP y).2 i : Point ⊕ Fin 2) = y.2 i :=
  (H.reverseBeta.fingerMove hP).coe_reverseBetaGeneratorEquiv_snd_apply y i

@[simp]
theorem leftFingerMoveGeneratorEquiv_symm_fst (y : (H.leftFingerMove hP).Generator) :
    ((H.leftFingerMoveGeneratorEquiv hP).symm y).1 = y.1 :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv_symm_fst y

@[simp]
theorem coe_leftFingerMoveGeneratorEquiv_symm_snd_apply (y : (H.leftFingerMove hP).Generator)
    (i : Fin n) : (((H.leftFingerMoveGeneratorEquiv hP).symm y).2 i : Point ⊕ Fin 2) = y.2 i :=
  (H.reverseBeta.fingerMove hP).coe_reverseBetaGeneratorEquiv_symm_snd_apply y i

/-- A generator of the original diagram is a generator of the diagram after the move, using neither
of the new points. -/
def leftFingerMoveGenerator (x : H.Generator) : (H.leftFingerMove hP).Generator :=
  H.leftFingerMoveGeneratorEquiv hP
    (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))

/-- An old generator of the finger move of the reversed diagram is an old generator of the new
diagram. -/
theorem leftFingerMoveGeneratorEquiv_fingerMoveGenerator (x : H.reverseBeta.Generator) :
    H.leftFingerMoveGeneratorEquiv hP (H.reverseBeta.fingerMoveGenerator hP x) =
      H.leftFingerMoveGenerator hP (H.reverseBetaGeneratorEquiv.symm x) := by
  rw [leftFingerMoveGenerator, Equiv.apply_symm_apply]

@[simp]
theorem leftFingerMoveGenerator_fst (x : H.Generator) :
    (H.leftFingerMoveGenerator hP x).1 = x.1 := by
  simp [leftFingerMoveGenerator]

/-- The intersection point of `H.leftFingerMoveGenerator hP x` on the `α`-curve `i` is that of
`x`. -/
@[simp]
theorem leftFingerMoveGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.leftFingerMoveGenerator hP x).2 i : Point ⊕ Fin 2) = Sum.inl (x.2 i : Point) := by
  simp [leftFingerMoveGenerator]

theorem leftFingerMoveGenerator_injective : Function.Injective (H.leftFingerMoveGenerator hP) :=
  ((H.leftFingerMoveGeneratorEquiv hP).injective.comp
    (H.reverseBeta.fingerMoveGenerator_injective hP)).comp H.reverseBetaGeneratorEquiv.injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem leftFingerMoveGenerator_inj {x y : H.Generator} :
    H.leftFingerMoveGenerator hP x = H.leftFingerMoveGenerator hP y ↔ x = y :=
  (H.leftFingerMoveGenerator_injective hP).eq_iff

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

variable {hP} {x y : (H.reverseBeta.fingerMove hP).Generator} in
/-- A domain connects two generators in the new diagram exactly when it connects them in the finger
move of the reversed diagram. -/
theorem isDomainBetween_leftFingerMove_leftFingerMoveGeneratorEquiv {D : Region ⊕ Fin 2 → ℤ} :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGeneratorEquiv hP x)
        (H.leftFingerMoveGeneratorEquiv hP y) D ↔
      (H.reverseBeta.fingerMove hP).IsDomainBetween x y D :=
  isDomainBetween_reverseBeta _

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

variable {hP} in
/-- The `α`- and `β`-parts of the boundary of a domain of the new diagram are cycles exactly when
the domain is the transport of its restriction to the old regions and the parts of that restriction
are cycles in the old diagram. -/
theorem arcBoundary_leftFingerMove_eq_zero_iff {Q : Region ⊕ Fin 2 → ℤ} :
    ((H.leftFingerMove hP).alphaArcBoundary ((H.leftFingerMove hP).alphaBoundary Q) = 0 ∧
        (H.leftFingerMove hP).betaArcBoundary ((H.leftFingerMove hP).betaBoundary Q) = 0) ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  rw [leftFingerMove_def, alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary, H.reverseBeta.arcBoundary_fingerMove_eq_zero_iff,
    alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary]

/-- The new diagram has the periodic domains of the finger move of the reversed diagram. -/
@[simp]
theorem periodicDomains_leftFingerMove :
    (H.leftFingerMove hP).periodicDomains = (H.reverseBeta.fingerMove hP).periodicDomains :=
  periodicDomains_reverseBeta _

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

/-- The new diagram is weakly admissible exactly when the finger move of the reversed diagram
is. -/
theorem weaklyAdmissible_leftFingerMove_iff :
    (H.leftFingerMove hP).WeaklyAdmissible ↔ (H.reverseBeta.fingerMove hP).WeaklyAdmissible :=
  weaklyAdmissible_reverseBeta _

/-- The move preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.leftFingerMove (h : H.WeaklyAdmissible) :
    (H.leftFingerMove hP).WeaklyAdmissible :=
  (weaklyAdmissible_reverseBeta _).2 <|
    WeaklyAdmissible.fingerMove (H := H.reverseBeta) hP ((weaklyAdmissible_reverseBeta H).2 h)

/-! ### The classes `ε(x, y)` -/

/-- **Curve homology under the move.** The new diagram is the finger move of the diagram with the
`β`-curves reversed, with the `β`-curves reversed back, so the groups in which the classes `ε` live
are related by reversing the `β`-curves
(`TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`), the subdivision of chains along
the finger move (`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`), and reversing the
`β`-curves back. -/
noncomputable def leftFingerMoveCurveHomology :
    H.CurveHomology →+ (H.leftFingerMove hP).CurveHomology :=
  ((H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv.toAddMonoidHom.comp
      (H.reverseBeta.fingerMoveCurveHomology hP)).comp
    H.reverseBetaCurveHomologyEquiv.toAddMonoidHom

/-- The homomorphism sends the class of a cycle to the class of its reading in the new diagram:
reversed along the `β`-curves, subdivided along the finger, and reversed back. -/
@[simp]
theorem leftFingerMoveCurveHomology_mk (e : H.arcCycles) :
    H.leftFingerMoveCurveHomology hP (CurveHomology.mk H e) =
      CurveHomology.mk (H.leftFingerMove hP)
        ⟨(H.reverseBeta.fingerMove hP).reverseBetaChain (P.subdivideChain (H.reverseBetaChain e)),
          by
            rw [leftFingerMove_def, reverseBetaChain_mem_arcCycles_reverseBeta_iff,
              subdivideChain_mem_arcCycles_fingerMove_iff,
              reverseBetaChain_mem_arcCycles_reverseBeta_iff]
            exact e.property⟩ :=
  -- By definition, the new diagram is the finger move of the reversed diagram with the `β`-curves
  -- reversed back.
  (congrArg (H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv
      ((congrArg (H.reverseBeta.fingerMoveCurveHomology hP)
          (H.reverseBetaCurveHomologyEquiv_mk e)).trans
        (H.reverseBeta.fingerMoveCurveHomology_mk hP _))).trans
    ((H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv_mk _)

/-- **The homomorphism of curve homology groups is injective**, as a composite of two
identifications and the injective subdivision along the finger move of the reversed diagram. -/
theorem leftFingerMoveCurveHomology_injective :
    Function.Injective (H.leftFingerMoveCurveHomology hP) :=
  (AddEquiv.injective _).comp
    ((H.reverseBeta.fingerMoveCurveHomology_injective hP).comp (AddEquiv.injective _))

/-- **The move transports the classes `ε`**: the class `ε(x, y)` of two old generators in the new
diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_leftFingerMoveGenerator (x y : H.Generator) :
    (H.leftFingerMove hP).epsilon (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) =
      H.leftFingerMoveCurveHomology hP (H.epsilon x y) :=
  -- The new diagram and its old generators are, by definition, those of the finger move of the
  -- reversed diagram, read with the `β`-curves reversed back.
  ((H.reverseBeta.fingerMove hP).epsilon_reverseBetaGeneratorEquiv _ _).trans <|
    by rw [epsilon_fingerMoveGenerator, epsilon_reverseBetaGeneratorEquiv]; rfl

/-- The finger move across a `β`-arc having the finger on its left does not change the
`ε`-classes of the old generators: two of them lie in the same class of the new diagram exactly
when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_leftFingerMoveGenerator_eq_iff {x y : H.Generator} :
    (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP x) =
        (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H.leftFingerMoveCurveHomology_injective hP)
    (H.epsilon_leftFingerMoveGenerator hP)

/-- The embedding of the `ε`-classes of a diagram into those of the diagram after a finger move
across a `β`-arc having the finger on its left. -/
def leftFingerMoveEpsilonClassEmbedding : H.EpsilonClass ↪ (H.leftFingerMove hP).EpsilonClass :=
  EpsilonClass.embedding (H.leftFingerMoveGenerator hP) fun _ _ =>
    H.epsilonClass_leftFingerMoveGenerator_eq_iff hP

/-- The embedding sends the class of `x` to the class of `x` in the new diagram. -/
@[simp]
theorem leftFingerMoveEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.leftFingerMoveEpsilonClassEmbedding hP (H.epsilonClass x) =
      (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

/-- **The move transports the differences of `ε`-classes**: the difference of the images of two
`ε`-classes is the image of their difference in curve homology. -/
@[simp]
theorem EpsilonClass.epsilon_leftFingerMoveEpsilonClassEmbedding (d e : H.EpsilonClass) :
    EpsilonClass.epsilon (H.leftFingerMove hP) (H.leftFingerMoveEpsilonClassEmbedding hP d)
        (H.leftFingerMoveEpsilonClassEmbedding hP e) =
      H.leftFingerMoveCurveHomology hP (EpsilonClass.epsilon H d e) :=
  EpsilonClass.epsilon_embedding _ (H.epsilon_leftFingerMoveGenerator hP) d e

/-! ### Maslov indices and admissibility at a generator -/

variable [DecidableEq Region]

omit [DecidableEq Point] in
/-- The Euler characteristics after a finger move only depend on the region of the finger, which
does not see the orientations of the `β`-curves. -/
@[simp]
theorem fingerMoveEuler_reverseBeta (P : FingerPath Point) :
    H.reverseBeta.fingerMoveEuler P = H.fingerMoveEuler P := by
  funext χ e r
  rcases r with r | k
  · simp
  · fin_cases k <;> simp

variable [Fintype Point] [Fintype Region]

/-- The Maslov indices of the new diagram are those of the finger move of the reversed diagram. -/
@[simp]
theorem maslovIndex_leftFingerMove_leftFingerMoveGeneratorEquiv (χ' : Region ⊕ Fin 2 → ℤ)
    (x y : (H.reverseBeta.fingerMove hP).Generator) :
    (H.leftFingerMove hP).maslovIndex χ' (H.leftFingerMoveGeneratorEquiv hP x)
        (H.leftFingerMoveGeneratorEquiv hP y) =
      (H.reverseBeta.fingerMove hP).maslovIndex χ' x y :=
  (H.reverseBeta.fingerMove hP).maslovIndex_reverseBeta χ' x y

/-- **The Maslov index is unchanged by the move**: a transported domain between old generators has
the Maslov index of the original domain, for the Euler characteristics of the new regions given by
`TauCeti.HeegaardRegionSystem.fingerMoveEuler`. -/
theorem maslovIndex_leftFingerMove_fingerMoveDomain (χ : Region → ℤ) (e : ℤ) (x y : H.Generator)
    (D : Region → ℤ) :
    (H.leftFingerMove hP).maslovIndex (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y)
        (H.reverseBeta.fingerMoveDomain P D) = H.maslovIndex χ x y D := by
  -- Reverse the `β`-curves back, apply the finger move of the reversed diagram, and reverse them.
  rw [← fingerMoveEuler_reverseBeta]
  exact
    (DFunLike.congr_fun ((H.reverseBeta.fingerMove hP).maslovIndex_reverseBeta _ _ _) _).trans <|
      (H.reverseBeta.maslovIndex_fingerMove_fingerMoveDomain hP χ e _ _ D).trans <|
        DFunLike.congr_fun (H.maslovIndex_reverseBeta χ x y) D

/-- The periodic Maslov indices at an old generator are unchanged by the move. -/
theorem periodicMaslovIndices_leftFingerMove (χ : Region → ℤ) (e : ℤ) (x : H.Generator) :
    (H.leftFingerMove hP).periodicMaslovIndices (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) = H.periodicMaslovIndices χ x := by
  rw [← fingerMoveEuler_reverseBeta]
  exact ((H.reverseBeta.fingerMove hP).periodicMaslovIndices_reverseBeta _ _).trans <|
    (H.reverseBeta.periodicMaslovIndices_fingerMove hP χ e _).trans <|
      H.periodicMaslovIndices_reverseBeta χ x

variable {χ : Region → ℤ} {e : ℤ} {x : H.Generator}

/-- The move preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.leftFingerMove (h : H.WeaklyAdmissibleAt χ x) :
    (H.leftFingerMove hP).WeaklyAdmissibleAt (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (weaklyAdmissibleAt_reverseBeta (H.reverseBeta.fingerMove hP)).2 <|
    WeaklyAdmissibleAt.fingerMove (H := H.reverseBeta) hP ((weaklyAdmissibleAt_reverseBeta H).2 h)

/-- The move preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.leftFingerMove (h : H.StronglyAdmissible χ x) :
    (H.leftFingerMove hP).StronglyAdmissible (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (stronglyAdmissible_reverseBeta (H.reverseBeta.fingerMove hP)).2 <|
    StronglyAdmissible.fingerMove (H := H.reverseBeta) hP ((stronglyAdmissible_reverseBeta H).2 h)

/-! ### The relative grading -/

variable [Fintype Basepoint]

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a finger
move across a `β`-arc having the finger on its left does not change the relative grading of two
old generators, modulo the periodic Maslov indices at the source. -/
theorem coe_relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) :
          ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  -- Reverse the `β`-curves back, apply the finger move of the reversed diagram, and reverse them.
  have hself' (x' : H.reverseBeta.Generator) (E : Region → ℤ)
      (hE : H.reverseBeta.IsDomainBetween x' x' E) :
      H.reverseBeta.maslovIndex χ x' x' E - 2 * ∑ z, (E (H.reverseBeta.basepoint z) : ℚ) ∈
        H.reverseBeta.periodicMaslovIndices χ x' := by
    obtain ⟨x₁, rfl⟩ := H.reverseBetaGeneratorEquiv.surjective x'
    rw [maslovIndex_reverseBeta, periodicMaslovIndices_reverseBeta, reverseBeta_basepoint]
    exact hself x₁ E (H.isDomainBetween_reverseBeta.mp hE)
  have h := H.reverseBeta.coe_relativeGrading_fingerMove hP (e := e) hself'
    (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y)
  rw [fingerMoveEuler_reverseBeta, relativeGrading_reverseBeta,
    periodicMaslovIndices_reverseBeta] at h
  -- By definition, `H.leftFingerMove hP` is `(H.reverseBeta.fingerMove hP).reverseBeta`
  -- (`leftFingerMove_def`) and `H.leftFingerMoveGenerator hP x` is the image under
  -- `reverseBetaGeneratorEquiv` of the finger-move generator of the reversed diagram, so the new
  -- grading is that of the finger move of the reversed diagram.
  have hrev : (H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
        (H.reverseBeta.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
          (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))
          (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv y)) :=
    (H.reverseBeta.fingerMove hP).relativeGrading_reverseBeta _ _ _
  rwa [hrev]

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a finger
move across a `β`-arc having the finger on its left does not change the relative grading of two
old generators. -/
theorem relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
        H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper
    (H.coe_relativeGrading_leftFingerMove hP (e := e) hself x y)

end HeegaardRegionSystem

end TauCeti
