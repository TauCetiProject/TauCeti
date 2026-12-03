/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove

/-!
# Reversing the orientations of the `β`-curves

The incidence data `TauCeti.HeegaardRegionSystem` of a pointed Heegaard diagram depend on chosen
orientations of the attaching curves: the arcs of a `β`-curve are labelled by their starting
points along the orientation, and each has a region on its left and one on its right. This file
reverses the orientations of all the `β`-curves (`TauCeti.HeegaardRegionSystem.reverseBeta`). The
successor along a `β`-curve becomes the predecessor, the arc starting at `p` in the reversed
orientation is the old arc ending at `p`, the one starting at `betaNext.symm p`, and its two
sides are exchanged:

`betaLeft' p = betaRight (betaNext.symm p)`, `betaRight' p = betaLeft (betaNext.symm p)`.

The intersection points, the `α`-curves, the regions and the basepoints are unchanged. The four
region labels at each crossing stay compatible, with the two local orientations of the crossing
exchanged (`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.reverse`), and the reversal is an
involution (`TauCeti.HeegaardRegionSystem.reverseBeta_reverseBeta`).

Orientations of the curves are auxiliary choices, and the theory of domains does not see them. The
`β`-part of the boundary of a domain changes sign on each arc, and so does the boundary of each arc,
so the boundary of the `β`-part is unchanged
(`TauCeti.HeegaardRegionSystem.betaArcBoundary_reverseBeta_betaBoundary`). Hence the generators,
the domains connecting two generators, the periodic domains and weak admissibility are unchanged
(`TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`,
`TauCeti.HeegaardRegionSystem.periodicDomains_reverseBeta`,
`TauCeti.HeegaardRegionSystem.weaklyAdmissible_reverseBeta`). The point measures are read on the
`α`-arcs, so they, the Euler measures and the Maslov indices are unchanged too
(`TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`), and with them weak and strong
admissibility at a generator.

**Finger moves across either side of a `β`-arc.** The finger move of
`TauCeti.HeegaardRegionSystem.fingerMove` pushes a finger of an `α`-arc through the region `R` to
its left and across a `β`-arc having `R` to its *right*. Reversing the `β`-curves turns a `β`-arc
having `R` to its left into one having `R` to its right, so the finger move across a `β`-arc
having `R` to its *left* is the finger move in the reversed diagram, read back in the original
orientations (`TauCeti.HeegaardRegionSystem.fingerMoveLeft`). Along the `β`-curve its two new
points now follow each other in the opposite order. Both moves are needed to wind an `α`-curve
along a curve on the surface, which crosses the `β`-curves in both directions. At every crossing one
of the two corner finger moves of an `α`-arc applies: every crossing is positive in the diagram or
in its reversal (`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`), whereas
`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_swap` exchanges the roles of the two curves and
so moves a finger of a `β`-arc instead.

The left finger move keeps the old generators as generators
(`TauCeti.HeegaardRegionSystem.fingerMoveLeftGenerator`). It identifies the periodic domains of the
two diagrams (`TauCeti.HeegaardRegionSystem.fingerMoveLeftPeriodicDomainsEquiv`), preserves the
Maslov indices of transported domains
(`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMoveLeft_fingerMoveDomain`), and so preserves weak
admissibility and weak and strong admissibility at an old generator
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveLeft`,
`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.fingerMoveLeft`,
`TauCeti.HeegaardRegionSystem.StronglyAdmissible.fingerMoveLeft`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.reverseBeta`: the diagram with the orientations of all the
  `β`-curves reversed.
* `TauCeti.HeegaardRegionSystem.reverseBetaGeneratorEquiv`: the generators of the two diagrams.
* `TauCeti.HeegaardRegionSystem.fingerMoveLeft`: the finger move across a `β`-arc having the region
  of the finger to its left.
* `TauCeti.HeegaardRegionSystem.fingerMoveLeftGenerator`: an old generator after that move.

## Main results

* `TauCeti.HeegaardRegionSystem.reverseBeta_reverseBeta`: the reversal is an involution.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.periodicDomains_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`: domains, periodic domains and Maslov
  indices do not depend on the orientations of the `β`-curves.
* `TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseBeta_iff`,
  `TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`: the reversal exchanges the two
  local orientations of a crossing.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMoveLeft_iff`,
  `TauCeti.HeegaardRegionSystem.mem_periodicDomains_fingerMoveLeft_iff`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_fingerMoveLeft_fingerMoveDomain`: domains, periodic
  domains and Maslov indices after the left finger move.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains)
  and §5 (winding a curve to make a diagram admissible).
-/

public section

namespace TauCeti

universe u v w

namespace HeegaardRegionSystem

section Crossing

variable {A B R : Type*} {aNext : Equiv.Perm A} {aLeft aRight : A → R} {bNext : Equiv.Perm B}
  {bLeft bRight : B → R} {a₀ : A} {b₀ : B}

/-- Crossing compatibility survives reversing the second curve: the arc of the reversed curve
starting at the crossing is the old arc ending there, with its two sides exchanged. The two local
orientations of the crossing are exchanged. -/
theorem IsCrossingCompatible.reverse
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) :
    IsCrossingCompatible aNext aLeft aRight bNext.symm (bRight ∘ bNext.symm) (bLeft ∘ bNext.symm)
      a₀ b₀ := by
  rw [isCrossingCompatible_iff]
  rcases isCrossingCompatible_iff.1 h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact Or.inr ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩
  · exact Or.inl ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩

end Crossing

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- **Reversing the `β`-curves.** The region incidence data with the orientations of all the
`β`-curves reversed: the successor along a `β`-curve becomes the predecessor, and the arc starting
at `p`, which is the old arc ending at `p`, has the old right side of that arc on its left and the
old left side on its right. The intersection points, the `α`-curves, the regions and the
basepoints are unchanged. -/
def reverseBeta : HeegaardRegionSystem n Point Region Basepoint where
  toHeegaardIntersectionSystem := H.toHeegaardIntersectionSystem
  alphaNext := H.alphaNext
  alphaNext_isCycleOn := H.alphaNext_isCycleOn
  betaNext := H.betaNext.symm
  betaNext_isCycleOn j := Equiv.Perm.isCycleOn_inv.2 (H.betaNext_isCycleOn j)
  alphaLeft := H.alphaLeft
  alphaRight := H.alphaRight
  betaLeft := H.betaRight ∘ H.betaNext.symm
  betaRight := H.betaLeft ∘ H.betaNext.symm
  regionNonempty := H.regionNonempty
  crossingCompatible p := (H.crossingCompatible p).reverse
  regionCovered r := by
    rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | h
    · exact Or.inl ⟨p, Or.inl hp⟩
    · exact Or.inl ⟨p, Or.inr (Or.inl hp)⟩
    -- The old arc starting at `p` is the reversed arc starting at `betaNext p`.
    · exact Or.inl ⟨H.betaNext p, Or.inr (Or.inr (Or.inr (by simpa using hp)))⟩
    · exact Or.inl ⟨H.betaNext p, Or.inr (Or.inr (Or.inl (by simpa using hp)))⟩
    · exact Or.inr h
  basepoint := H.basepoint

@[simp]
theorem reverseBeta_toHeegaardIntersectionSystem :
    H.reverseBeta.toHeegaardIntersectionSystem = H.toHeegaardIntersectionSystem :=
  (rfl)

theorem reverseBeta_alpha : H.reverseBeta.alpha = H.alpha :=
  (rfl)

theorem reverseBeta_beta : H.reverseBeta.beta = H.beta :=
  (rfl)

@[simp]
theorem reverseBeta_alphaNext : H.reverseBeta.alphaNext = H.alphaNext :=
  (rfl)

@[simp]
theorem reverseBeta_betaNext : H.reverseBeta.betaNext = H.betaNext.symm :=
  (rfl)

@[simp]
theorem reverseBeta_alphaLeft : H.reverseBeta.alphaLeft = H.alphaLeft :=
  (rfl)

@[simp]
theorem reverseBeta_alphaRight : H.reverseBeta.alphaRight = H.alphaRight :=
  (rfl)

/-- The region to the left of the reversed `β`-arc starting at `p` is the region to the right of
the old arc ending at `p`. -/
@[simp]
theorem reverseBeta_betaLeft (p : Point) :
    H.reverseBeta.betaLeft p = H.betaRight (H.betaNext.symm p) :=
  (rfl)

/-- The region to the right of the reversed `β`-arc starting at `p` is the region to the left of
the old arc ending at `p`. -/
@[simp]
theorem reverseBeta_betaRight (p : Point) :
    H.reverseBeta.betaRight p = H.betaLeft (H.betaNext.symm p) :=
  (rfl)

@[simp]
theorem reverseBeta_basepoint : H.reverseBeta.basepoint = H.basepoint :=
  (rfl)

/-- Reversing the `β`-curves twice gives back the original diagram. -/
@[simp]
theorem reverseBeta_reverseBeta : H.reverseBeta.reverseBeta = H := by
  ext p <;> simp

/-! ### Crossings -/

/-- A crossing is positive in the reversed diagram exactly when the four regions around it are
placed in the other local orientation of `TauCeti.HeegaardRegionSystem.IsCrossingCompatible` in
the original one: the `β`-curve crosses the `α`-curve from left to right. -/
theorem isPositiveCrossing_reverseBeta_iff {p : Point} :
    H.reverseBeta.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm p) = H.betaRight (H.betaNext.symm p) ∧
        H.alphaRight (H.alphaNext.symm p) = H.betaRight p ∧
          H.alphaLeft p = H.betaLeft (H.betaNext.symm p) ∧ H.alphaRight p = H.betaLeft p := by
  simp [isPositiveCrossing_iff]

/-- Every crossing is positive either in the diagram or in the diagram with the `β`-curves
reversed. So at every crossing a finger of the `α`-arc starting there can be pushed across one of
the two `β`-arcs at the crossing, by `TauCeti.HeegaardRegionSystem.isFingerPath_corner` in the
diagram or in its reversal. -/
theorem isPositiveCrossing_or_reverseBeta (p : Point) :
    H.IsPositiveCrossing p ∨ H.reverseBeta.IsPositiveCrossing p := by
  rw [isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
  exact isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-! ### Generators -/

/-- **The generators of the reversed diagram** are those of the original one: the intersection
points and their curves are unchanged. -/
def reverseBetaGeneratorEquiv : H.Generator ≃ H.reverseBeta.Generator :=
  Equiv.refl _

@[simp]
theorem reverseBetaGeneratorEquiv_fst (x : H.Generator) :
    (H.reverseBetaGeneratorEquiv x).1 = x.1 :=
  (rfl)

/-- The point of the generator of the reversed diagram on the `α`-curve `i` is that of `x`. -/
@[simp]
theorem coe_reverseBetaGeneratorEquiv_snd_apply (x : H.Generator) (i : Fin n) :
    ((H.reverseBetaGeneratorEquiv x).2 i : Point) = x.2 i :=
  (rfl)

@[simp]
theorem reverseBetaGeneratorEquiv_symm_fst (y : H.reverseBeta.Generator) :
    (H.reverseBetaGeneratorEquiv.symm y).1 = y.1 :=
  (rfl)

@[simp]
theorem coe_reverseBetaGeneratorEquiv_symm_snd_apply (y : H.reverseBeta.Generator) (i : Fin n) :
    ((H.reverseBetaGeneratorEquiv.symm y).2 i : Point) = y.2 i :=
  (rfl)

/-- A generator has the same `0`-chain in the reversed diagram. -/
@[simp]
theorem generatorChain_reverseBetaGeneratorEquiv (x : H.Generator) :
    H.reverseBeta.generatorChain (H.reverseBetaGeneratorEquiv x) = H.generatorChain x := by
  classical
  ext q
  simp [HeegaardIntersectionSystem.generatorChain_apply]

/-! ### Boundaries and domains -/

/-- The `α`-part of the boundary of a domain does not see the orientations of the `β`-curves. -/
@[simp]
theorem alphaBoundary_reverseBeta : H.reverseBeta.alphaBoundary = H.alphaBoundary :=
  AddMonoidHom.ext fun D => funext fun p => by simp

@[simp]
theorem alphaArcBoundary_reverseBeta : H.reverseBeta.alphaArcBoundary = H.alphaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun q => by simp

/-- The coefficient of the `β`-part of the boundary of a domain on the reversed arc starting at `p`
is minus its coefficient on the old arc ending at `p`. -/
theorem betaBoundary_reverseBeta_apply (D : Region → ℤ) (p : Point) :
    H.reverseBeta.betaBoundary D p = -H.betaBoundary D (H.betaNext.symm p) := by
  simp

/-- The reversed arc starting at `q` ends at the old predecessor of `q`, so the boundary of a
`1`-chain on the reversed arcs has at `q` the coefficient of the reversed arc ending at `q`, which
starts at the old successor of `q`, minus that of the reversed arc starting at `q`. -/
theorem betaArcBoundary_reverseBeta_apply (c : Point → ℤ) (q : Point) :
    H.reverseBeta.betaArcBoundary c q = c (H.betaNext q) - c q := by
  simp

/-- **The boundary of the `β`-part of the boundary of a domain does not depend on the orientations
of the `β`-curves**: both the coefficients and the arc boundaries change sign. -/
@[simp]
theorem betaArcBoundary_reverseBeta_betaBoundary (D : Region → ℤ) :
    H.reverseBeta.betaArcBoundary (H.reverseBeta.betaBoundary D) =
      H.betaArcBoundary (H.betaBoundary D) := by
  funext q
  rw [betaArcBoundary_reverseBeta_apply, betaBoundary_reverseBeta_apply,
    betaBoundary_reverseBeta_apply, Equiv.symm_apply_apply, betaArcBoundary_apply]
  ring

/-- **Domains of the reversed diagram.** A domain connects the generators `x` to `y` in the
reversed diagram exactly when it connects them in the original one. -/
theorem isDomainBetween_reverseBeta {x y : H.Generator} {D : Region → ℤ} :
    H.reverseBeta.IsDomainBetween (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y)
      D ↔ H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary, generatorChain_reverseBetaGeneratorEquiv]

/-- The reversed diagram has the same periodic domains. -/
@[simp]
theorem periodicDomains_reverseBeta : H.reverseBeta.periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, reverseBeta_basepoint, alphaBoundary_reverseBeta,
    alphaArcBoundary_reverseBeta, betaArcBoundary_reverseBeta_betaBoundary]

/-- The reversed diagram is weakly admissible exactly when the original one is. -/
@[simp]
theorem weaklyAdmissible_reverseBeta : H.reverseBeta.WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff, periodicDomains_reverseBeta]

/-! ### Point measures and Maslov indices -/

section MaslovIndex

/-- The point measures are read on the `α`-arcs, so they do not see the orientations of the
`β`-curves. -/
@[simp]
theorem pointMeasure_reverseBeta : H.reverseBeta.pointMeasure = H.pointMeasure :=
  AddMonoidHom.ext fun D => funext fun p => by simp

/-- A generator has the same point measures in the reversed diagram. -/
@[simp]
theorem generatorPointMeasure_reverseBeta (x : H.Generator) :
    H.reverseBeta.generatorPointMeasure (H.reverseBetaGeneratorEquiv x) =
      H.generatorPointMeasure x :=
  AddMonoidHom.ext fun D => by simp [HeegaardIntersectionSystem.point_apply]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The reversed diagram has the same Euler measures. -/
@[simp]
theorem eulerMeasure_reverseBeta (χ : Region → ℤ) :
    H.reverseBeta.eulerMeasure χ = H.eulerMeasure χ :=
  AddMonoidHom.ext fun D => by
    rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
      pointMeasure_reverseBeta]

/-- **The Maslov indices of the reversed diagram.** A domain has the same Maslov index in the two
diagrams. -/
@[simp]
theorem maslovIndex_reverseBeta (χ : Region → ℤ) (x y : H.Generator) :
    H.reverseBeta.maslovIndex χ (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y) =
      H.maslovIndex χ x y :=
  AddMonoidHom.ext fun D => by
    simp only [maslovIndex_apply, eulerMeasure_reverseBeta, generatorPointMeasure_reverseBeta]

/-- The periodic Maslov indices at a generator do not depend on the orientations of the
`β`-curves. -/
@[simp]
theorem periodicMaslovIndices_reverseBeta (χ : Region → ℤ) (x : H.Generator) :
    H.reverseBeta.periodicMaslovIndices χ (H.reverseBetaGeneratorEquiv x) =
      H.periodicMaslovIndices χ x := by
  simp only [periodicMaslovIndices_def, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

/-- The reversed diagram is weakly admissible at a generator exactly when the original one is. -/
@[simp]
theorem weaklyAdmissibleAt_reverseBeta {χ : Region → ℤ} {x : H.Generator} :
    H.reverseBeta.WeaklyAdmissibleAt χ (H.reverseBetaGeneratorEquiv x) ↔
      H.WeaklyAdmissibleAt χ x := by
  simp only [weaklyAdmissibleAt_iff, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

/-- The reversed diagram is strongly admissible at a generator exactly when the original one is. -/
@[simp]
theorem stronglyAdmissible_reverseBeta {χ : Region → ℤ} {x : H.Generator} :
    H.reverseBeta.StronglyAdmissible χ (H.reverseBetaGeneratorEquiv x) ↔
      H.StronglyAdmissible χ x := by
  simp only [stronglyAdmissible_iff, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

end MaslovIndex

/-! ### Finger moves across a `β`-arc having the region of the finger to its left -/

section FingerMoveLeft

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

/-- **The finger move across a `β`-arc having the region of the finger to its left.** Push a finger
of the `α`-arc starting at `P.alphaStart` through the region `R` to its left and across the
`β`-arc ending at `P.betaStart`, which has `R` to its left. In the diagram with the `β`-curves
reversed that arc starts at `P.betaStart` and has `R` to its right, and the move is the finger move
along `P` there (`TauCeti.HeegaardRegionSystem.fingerMove`), read back in the original orientations.
The new points `Sum.inr 0` and then `Sum.inr 1` follow the start of the `α`-arc of the finger; along
the `β`-curve they come in the opposite order, `Sum.inr 1` and then `Sum.inr 0`, just before
`P.betaStart`. The new regions are those of the finger move in the reversed diagram: the piece cut
off from `R`, which is recorded by `P` in the reversed orientations, and the tip of the finger. -/
def fingerMoveLeft : HeegaardRegionSystem n (Point ⊕ Fin 2) (Region ⊕ Fin 2) Basepoint :=
  (H.reverseBeta.fingerMove hP).reverseBeta

theorem fingerMoveLeft_def : H.fingerMoveLeft hP = (H.reverseBeta.fingerMove hP).reverseBeta :=
  (rfl)

variable {H} in
/-- The finger of the left finger move leaves the `α`-arc starting at `P.alphaStart` into the
region to its left, which is the region to the left of the `β`-arc ending at `P.betaStart`. -/
theorem IsFingerPath.alphaLeft_alphaStart_eq_betaLeft_betaNext_symm_betaStart
    (hP : H.reverseBeta.IsFingerPath P) :
    H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart) := by
  simpa using hP.alphaLeft_alphaStart_eq_betaRight_betaStart

/-- At every crossing `p` a corner finger move of the `α`-arc starting at `p` applies: across the
`β`-arc starting at `p` when the crossing is positive, and otherwise across the `β`-arc ending at
`p`, which then has the region of the finger to its left. -/
theorem isFingerPath_corner_or_reverseBeta (p : Point) :
    H.IsFingerPath (.corner p) ∨ H.reverseBeta.IsFingerPath (.corner p) :=
  (H.isPositiveCrossing_or_reverseBeta p).imp (fun hp => H.isFingerPath_corner hp)
    fun hp => H.reverseBeta.isFingerPath_corner hp

/-- Along the `β`-curves, the new points `Sum.inr 1` and then `Sum.inr 0` follow the start
`H.betaNext.symm P.betaStart` of the `β`-arc of the finger, and are followed by `P.betaStart`. -/
@[simp]
theorem fingerMoveLeft_betaNext :
    (H.fingerMoveLeft hP).betaNext = (H.reverseBeta.fingerMoveBetaNext P).symm := by
  rw [fingerMoveLeft_def, reverseBeta_betaNext, fingerMove_betaNext]

/-- The new points lie on the `α`-curve of the start of the `α`-arc of the finger. -/
@[simp]
theorem fingerMoveLeft_alpha :
    (H.fingerMoveLeft hP).alpha = Sum.elim H.alpha fun _ => H.alpha P.alphaStart := by
  rw [fingerMoveLeft_def, reverseBeta_alpha, fingerMove_alpha, reverseBeta_alpha]

/-- The new points lie on the `β`-curve of `P.betaStart`. -/
@[simp]
theorem fingerMoveLeft_beta :
    (H.fingerMoveLeft hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart := by
  rw [fingerMoveLeft_def, reverseBeta_beta, fingerMove_beta, reverseBeta_beta]

/-- Along the `α`-curves the left finger move splices in the new points as the finger move does:
`Sum.inr 0` and then `Sum.inr 1` follow `P.alphaStart`. -/
@[simp]
theorem fingerMoveLeft_alphaNext :
    (H.fingerMoveLeft hP).alphaNext = H.fingerMoveAlphaNext P := by
  rw [fingerMoveLeft_def, reverseBeta_alphaNext, fingerMove_alphaNext, fingerMoveAlphaNext_def,
    fingerMoveAlphaNext_def, reverseBeta_alphaNext]

/-- The regions on the two sides of the `α`-arcs after the left finger move are those of the finger
move in the reversed diagram. -/
@[simp]
theorem fingerMoveLeft_alphaLeft :
    (H.fingerMoveLeft hP).alphaLeft = H.reverseBeta.fingerMoveAlphaLeft P := by
  rw [fingerMoveLeft_def, reverseBeta_alphaLeft, fingerMove_alphaLeft]

@[simp]
theorem fingerMoveLeft_alphaRight :
    (H.fingerMoveLeft hP).alphaRight = H.reverseBeta.fingerMoveAlphaRight P := by
  rw [fingerMoveLeft_def, reverseBeta_alphaRight, fingerMove_alphaRight]

/-- The region to the left of the `β`-arc starting at `q` after the left finger move is the region
to the right of the arc ending at `q` after the finger move in the reversed diagram. -/
@[simp]
theorem fingerMoveLeft_betaLeft (q : Point ⊕ Fin 2) :
    (H.fingerMoveLeft hP).betaLeft q =
      H.reverseBeta.fingerMoveBetaRight P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [fingerMoveLeft_def, reverseBeta_betaLeft, fingerMove_betaNext, fingerMove_betaRight]

/-- The region to the right of the `β`-arc starting at `q` after the left finger move is the region
to the left of the arc ending at `q` after the finger move in the reversed diagram. -/
@[simp]
theorem fingerMoveLeft_betaRight (q : Point ⊕ Fin 2) :
    (H.fingerMoveLeft hP).betaRight q =
      H.reverseBeta.fingerMoveBetaLeft P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [fingerMoveLeft_def, reverseBeta_betaRight, fingerMove_betaNext, fingerMove_betaLeft]

@[simp]
theorem fingerMoveLeft_basepoint : (H.fingerMoveLeft hP).basepoint = Sum.inl ∘ H.basepoint := by
  rw [fingerMoveLeft_def, reverseBeta_basepoint, fingerMove_basepoint, reverseBeta_basepoint]

/-! #### Generators -/

/-- A generator of the original diagram is a generator of the diagram after the left finger move,
using neither of the new points. -/
def fingerMoveLeftGenerator (x : H.Generator) : (H.fingerMoveLeft hP).Generator :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv
    (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))

@[simp]
theorem fingerMoveLeftGenerator_fst (x : H.Generator) :
    (H.fingerMoveLeftGenerator hP x).1 = x.1 := by
  simp only [fingerMoveLeftGenerator, reverseBetaGeneratorEquiv_fst, fingerMoveGenerator_fst]

/-- The intersection point of `H.fingerMoveLeftGenerator hP x` on the `α`-curve `i` is that of
`x`. -/
@[simp]
theorem fingerMoveLeftGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.fingerMoveLeftGenerator hP x).2 i : Point ⊕ Fin 2) = Sum.inl (x.2 i : Point) := by
  simp only [fingerMoveLeftGenerator, coe_reverseBetaGeneratorEquiv_snd_apply,
    fingerMoveGenerator_val]

theorem fingerMoveLeftGenerator_injective : Function.Injective (H.fingerMoveLeftGenerator hP) :=
  ((H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv.injective.comp
    (H.reverseBeta.fingerMoveGenerator_injective hP)).comp H.reverseBetaGeneratorEquiv.injective

/-- Two old generators agree after the left finger move exactly when they agree. -/
@[simp]
theorem fingerMoveLeftGenerator_inj {x y : H.Generator} :
    H.fingerMoveLeftGenerator hP x = H.fingerMoveLeftGenerator hP y ↔ x = y :=
  (H.fingerMoveLeftGenerator_injective hP).eq_iff

/-- The `0`-chain of an old generator after the left finger move is its old `0`-chain, vanishing
at the new points. -/
@[simp]
theorem generatorChain_fingerMoveLeftGenerator (x : H.Generator) :
    (H.fingerMoveLeft hP).generatorChain (H.fingerMoveLeftGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 := by
  dsimp only [fingerMoveLeft, fingerMoveLeftGenerator]
  rw [generatorChain_reverseBetaGeneratorEquiv, generatorChain_fingerMoveGenerator,
    generatorChain_reverseBetaGeneratorEquiv]

/-! #### Domains -/

variable {hP} {x y : H.Generator} in
/-- A domain transported along the left finger move connects the old generators `x` and `y` in the
new diagram exactly when it connects them in the old one. The transport is that of the finger move
in the reversed diagram: the multiplicity on the tip is that of the region beyond the `β`-arc plus
that of the region inside the finger, minus that of the region of the finger. -/
theorem isDomainBetween_fingerMoveLeft_fingerMoveDomain_iff {D : Region → ℤ} :
    (H.fingerMoveLeft hP).IsDomainBetween (H.fingerMoveLeftGenerator hP x)
        (H.fingerMoveLeftGenerator hP y) (H.reverseBeta.fingerMoveDomain P D) ↔
      H.IsDomainBetween x y D := by
  dsimp only [fingerMoveLeft, fingerMoveLeftGenerator]
  rw [isDomainBetween_reverseBeta, isDomainBetween_fingerMove_fingerMoveDomain_iff,
    isDomainBetween_reverseBeta]

variable {hP} {x y : H.Generator} in
/-- A domain of the diagram after the left finger move connects two old generators exactly when it
is the transport of its restriction to the old regions and that restriction connects them in the
old diagram. -/
theorem isDomainBetween_fingerMoveLeft_iff {D : Region ⊕ Fin 2 → ℤ} :
    (H.fingerMoveLeft hP).IsDomainBetween (H.fingerMoveLeftGenerator hP x)
        (H.fingerMoveLeftGenerator hP y) D ↔
      D = H.reverseBeta.fingerMoveDomain P (D ∘ Sum.inl) ∧ H.IsDomainBetween x y (D ∘ Sum.inl) := by
  dsimp only [fingerMoveLeft, fingerMoveLeftGenerator]
  rw [isDomainBetween_reverseBeta, isDomainBetween_fingerMove_iff, isDomainBetween_reverseBeta]

variable {hP} in
/-- A transported domain is periodic after the left finger move exactly when it is periodic in the
old diagram. -/
theorem fingerMoveDomain_mem_periodicDomains_fingerMoveLeft_iff {Q : Region → ℤ} :
    H.reverseBeta.fingerMoveDomain P Q ∈ (H.fingerMoveLeft hP).periodicDomains ↔
      Q ∈ H.periodicDomains := by
  rw [fingerMoveLeft_def, periodicDomains_reverseBeta,
    fingerMoveDomain_mem_periodicDomains_fingerMove_iff, periodicDomains_reverseBeta]

variable {hP} in
/-- A domain of the diagram after the left finger move is periodic exactly when it is the
transport of its restriction to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_fingerMoveLeft_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.fingerMoveLeft hP).periodicDomains ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [fingerMoveLeft_def, periodicDomains_reverseBeta, mem_periodicDomains_fingerMove_iff,
    periodicDomains_reverseBeta]

/-- **The periodic domains are unchanged by the left finger move**: transporting domains identifies
the periodic domains of the original diagram with those of the new one. -/
def fingerMoveLeftPeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.fingerMoveLeft hP).periodicDomains where
  toFun Q := ⟨H.reverseBeta.fingerMoveDomain P Q,
    (H.fingerMoveDomain_mem_periodicDomains_fingerMoveLeft_iff).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl,
    ((H.mem_periodicDomains_fingerMoveLeft_iff).mp Q.property).2⟩
  left_inv _ := Subtype.ext (H.reverseBeta.fingerMoveDomain_comp_inl P _)
  right_inv Q := Subtype.ext ((H.mem_periodicDomains_fingerMoveLeft_iff).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_fingerMoveLeftPeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.fingerMoveLeftPeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.reverseBeta.fingerMoveDomain P Q :=
  (rfl)

@[simp]
theorem coe_fingerMoveLeftPeriodicDomainsEquiv_symm_apply
    (Q : (H.fingerMoveLeft hP).periodicDomains) :
    ((H.fingerMoveLeftPeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl :=
  (rfl)

/-- The left finger move preserves weak admissibility. -/
theorem WeaklyAdmissible.fingerMoveLeft (h : H.WeaklyAdmissible) :
    (H.fingerMoveLeft hP).WeaklyAdmissible := by
  rw [fingerMoveLeft_def, weaklyAdmissible_reverseBeta]
  exact WeaklyAdmissible.fingerMove _ hP (H.weaklyAdmissible_reverseBeta.mpr h)

/-! #### Euler characteristics and Maslov indices -/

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

/-- **The Maslov index is unchanged by the left finger move**: a transported domain between old
generators has the Maslov index of the original domain, for the Euler characteristics
`TauCeti.HeegaardRegionSystem.fingerMoveEuler` of the new regions. -/
theorem maslovIndex_fingerMoveLeft_fingerMoveDomain (χ : Region → ℤ) (e : ℤ) (x y : H.Generator)
    (D : Region → ℤ) :
    (H.fingerMoveLeft hP).maslovIndex (H.fingerMoveEuler P χ e) (H.fingerMoveLeftGenerator hP x)
        (H.fingerMoveLeftGenerator hP y) (H.reverseBeta.fingerMoveDomain P D) =
      H.maslovIndex χ x y D := by
  dsimp only [fingerMoveLeft, fingerMoveLeftGenerator]
  rw [maslovIndex_reverseBeta, ← fingerMoveEuler_reverseBeta,
    maslovIndex_fingerMove_fingerMoveDomain, maslovIndex_reverseBeta]

/-- The periodic Maslov indices at an old generator are unchanged by the left finger move. -/
theorem periodicMaslovIndices_fingerMoveLeft (χ : Region → ℤ) (e : ℤ) (x : H.Generator) :
    (H.fingerMoveLeft hP).periodicMaslovIndices (H.fingerMoveEuler P χ e)
        (H.fingerMoveLeftGenerator hP x) = H.periodicMaslovIndices χ x := by
  dsimp only [fingerMoveLeft, fingerMoveLeftGenerator]
  rw [periodicMaslovIndices_reverseBeta, ← fingerMoveEuler_reverseBeta,
    periodicMaslovIndices_fingerMove, periodicMaslovIndices_reverseBeta]

variable {χ : Region → ℤ} {e : ℤ} {x : H.Generator}

/-- The left finger move preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.fingerMoveLeft (h : H.WeaklyAdmissibleAt χ x) :
    (H.fingerMoveLeft hP).WeaklyAdmissibleAt (H.fingerMoveEuler P χ e)
      (H.fingerMoveLeftGenerator hP x) := by
  rw [weaklyAdmissibleAt_iff] at h ⊢
  intro Q hQ hμ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMoveLeft_iff).mp hQ
  rw [hQeq, H.maslovIndex_fingerMoveLeft_fingerMoveDomain hP] at hμ
  rw [hQeq, h _ hQ' hμ fun r => hQ₀ (Sum.inl r), map_zero]

/-- The left finger move preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.fingerMoveLeft (h : H.StronglyAdmissible χ x) :
    (H.fingerMoveLeft hP).StronglyAdmissible (H.fingerMoveEuler P χ e)
      (H.fingerMoveLeftGenerator hP x) := by
  rw [stronglyAdmissible_iff] at h ⊢
  intro Q hQ hQ₀ hμ
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMoveLeft_iff).mp hQ
  rw [hQeq, H.maslovIndex_fingerMoveLeft_fingerMoveDomain hP] at hμ ⊢
  obtain ⟨r, hr⟩ := h _ hQ' (fun h0 => hQ₀ (by rw [hQeq, h0, map_zero])) hμ
  exact ⟨Sum.inl r, by rwa [fingerMoveDomain_inl]⟩

end FingerMoveLeft

end HeegaardRegionSystem

end TauCeti
