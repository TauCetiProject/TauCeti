/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility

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

The finger moves across a `β`-arc having the region of the finger to its left, which are finger
moves in the reversed diagram, are in `TauCeti.LowDimTopology.Heegaard.FingerMoveLeft`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.reverseBeta`: the diagram with the orientations of all the
  `β`-curves reversed.
* `TauCeti.HeegaardRegionSystem.reverseBetaGeneratorEquiv`: the generators of the two diagrams.

## Main results

* `TauCeti.HeegaardRegionSystem.reverseBeta_reverseBeta`: the reversal is an involution.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.periodicDomains_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`: domains, periodic domains and Maslov
  indices do not depend on the orientations of the `β`-curves.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains).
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

end HeegaardRegionSystem

end TauCeti
