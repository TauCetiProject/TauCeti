/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Periodic
public import TauCeti.LowDimTopology.Heegaard.Reverse.Beta

/-!
# Reversing the orientations of the `β`-circles of a bordered diagram

The incidence data `TauCeti.BorderedHeegaardRegionSystem` of a bordered Heegaard diagram records an
orientation of every curve: the intersection points along a `β`-circle follow each other in the
order of `betaNext`, and the arcs between them have a region on their left and one on their right.
These orientations are auxiliary choices, not part of the diagram. This file reverses the
orientations of all the `β`-circles (`TauCeti.BorderedHeegaardRegionSystem.reverseBeta`), as
`TauCeti.LowDimTopology.Heegaard.Reverse.Beta` does for closed diagrams: the successor along a
`β`-circle becomes the predecessor, `betaNext.symm`. The `β`-arc starting at `p` in the reversed
diagram is the arc of the original diagram ending at `p`, the one starting at `betaNext.symm p`,
traversed backwards, so its left and right sides are exchanged:

* the region to the left of the `β`-arc starting at `p` is `betaRight (betaNext.symm p)`;
* the region to the right of the `β`-arc starting at `p` is `betaLeft (betaNext.symm p)`.

The `α`-arcs and `α`-circles, their ends on the boundary, the regions and the regions beside the
boundary intervals are unchanged. The four region labels at each crossing stay compatible, with the
two local orientations of the crossing exchanged
(`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.reverse_right`), and reversing twice gives back
the original diagram (`TauCeti.BorderedHeegaardRegionSystem.reverseBeta_reverseBeta`).

Nothing of the theory of domains depends on these orientations:

* the generators are the same, with the same occupied arcs, as the labels of the intersection
  points by their curves are unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.reverseBetaGeneratorEquiv`);
* the `α`-part of the boundary of a domain and its border class are unchanged; the `β`-part
  changes sign and moves to the reversed arcs, and the boundary of a `1`-chain is taken along the
  reversed arcs, so the corner condition `∂(∂D ∩ β) = x - y` is unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.betaArcBoundary_reverseBeta_betaBoundary`); hence so are
  the domains connecting two generators
  (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_reverseBeta`), the periodic and the
  provincial periodic domains, and admissibility and provincial admissibility;
* the components of `Σ - β` are read along the `α`-curves, so they are unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.sameBetaComponent_reverseBeta`).

So a construction made for one orientation of the `β`-circles applies to the other through the
reversed diagram. The finger move of `TauCeti.LowDimTopology.Bordered.FingerMove` crosses a
`β`-arc having the region of the finger to its right; the reversal gives the move across a `β`-arc
having it to its left, in `TauCeti.LowDimTopology.Bordered.FingerMove.Left`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.reverseBeta`: the bordered diagram with the orientations of
  the `β`-circles reversed.
* `TauCeti.BorderedHeegaardRegionSystem.reverseBetaGeneratorEquiv`: the generators of the two
  diagrams.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.reverseBeta_reverseBeta`: the reversal is an involution.
* `TauCeti.BorderedHeegaardRegionSystem.betaArcBoundary_reverseBeta_betaBoundary`: the corner
  condition on the `β`-part of the boundary is unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_reverseBeta`,
  `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_reverseBeta`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialPeriodicDomains_reverseBeta`: the domains between
  two generators, the periodic and the provincial periodic domains are unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.admissible_reverseBeta`,
  `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_reverseBeta`: and so are
  admissibility and provincial admissibility.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4:
  bordered Heegaard diagrams, their domains, periodic and provincial periodic domains, and
  (provincial) admissibility.
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-- **The bordered diagram with reversed `β`-circles.** The same curves, ends, regions and boundary
intervals, with the orientations of all the `β`-circles reversed: the successor along a `β`-circle
is the predecessor `H.betaNext.symm`, and the arc starting at `p`, which is the original arc
starting at `H.betaNext.symm p` traversed backwards, has `H.betaRight (H.betaNext.symm p)` on its
left and `H.betaLeft (H.betaNext.symm p)` on its right. -/
def reverseBeta : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region where
  toBorderedHeegaardIntersectionSystem := H.toBorderedHeegaardIntersectionSystem
  arcEnd := H.arcEnd
  alphaNext := H.alphaNext
  alphaNext_isCycleOn := H.alphaNext_isCycleOn
  betaNext := H.betaNext.symm
  betaNext_isCycleOn j := Equiv.Perm.isCycleOn_inv.2 (H.betaNext_isCycleOn j)
  alphaLeft := H.alphaLeft
  alphaRight := H.alphaRight
  betaLeft := H.betaRight ∘ H.betaNext.symm
  betaRight := H.betaLeft ∘ H.betaNext.symm
  borderRegion := H.borderRegion
  crossingCompatible p := (H.crossingCompatible p).reverse_right
  alphaLeft_inr := H.alphaLeft_inr
  alphaRight_inr := H.alphaRight_inr
  alphaLeft_symm_inr := H.alphaLeft_symm_inr
  alphaRight_symm_inr := H.alphaRight_symm_inr
  borderRegion_last := H.borderRegion_last
  regionCovered r := by
    rcases H.regionCovered r with h | ⟨p, hp | hp⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨H.betaNext p, Or.inr (by simpa using hp)⟩)
    · exact Or.inr (Or.inl ⟨H.betaNext p, Or.inl (by simpa using hp)⟩)
    · exact Or.inr (Or.inr h)

@[simp]
theorem reverseBeta_alpha : H.reverseBeta.alpha = H.alpha :=
  (rfl)

@[simp]
theorem reverseBeta_beta : H.reverseBeta.beta = H.beta :=
  (rfl)

@[simp]
theorem reverseBeta_arcEnd : H.reverseBeta.arcEnd = H.arcEnd :=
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
the original arc ending at `p`. -/
@[simp]
theorem reverseBeta_betaLeft (p : Point) :
    H.reverseBeta.betaLeft p = H.betaRight (H.betaNext.symm p) :=
  (rfl)

/-- The region to the right of the reversed `β`-arc starting at `p` is the region to the left of
the original arc ending at `p`. -/
@[simp]
theorem reverseBeta_betaRight (p : Point) :
    H.reverseBeta.betaRight p = H.betaLeft (H.betaNext.symm p) :=
  (rfl)

@[simp]
theorem reverseBeta_borderRegion : H.reverseBeta.borderRegion = H.borderRegion :=
  (rfl)

/-- **Reversing the `β`-circles twice** gives back the original diagram. -/
@[simp]
theorem reverseBeta_reverseBeta : H.reverseBeta.reverseBeta = H := by
  ext <;> simp

@[simp]
theorem reverseBeta_alphaCurve : H.reverseBeta.alphaCurve = H.alphaCurve := by
  ext (p | a) <;> simp

/-- The matching of the boundary points is unchanged. -/
@[simp]
theorem reverseBeta_matching : H.reverseBeta.matching = H.matching := by
  ext i
  obtain ⟨e | e, rfl⟩ := H.arcEnd.surjective i
  · simpa using H.reverseBeta.matching_arcEnd_inl e
  · simpa using H.reverseBeta.matching_arcEnd_inr e

/-! ### Generators -/

/-- **The generators of the reversed diagram** are those of the original one: the curve labels of
the intersection points are unchanged. -/
def reverseBetaGeneratorEquiv : H.Generator ≃ H.reverseBeta.Generator :=
  Equiv.refl _

/-- The point of the generator of the reversed diagram on the `β`-circle `j` is that of `x`. -/
@[simp]
theorem reverseBetaGeneratorEquiv_point (x : H.Generator) (j : Fin g) :
    (H.reverseBetaGeneratorEquiv x).point j = x.point j :=
  (rfl)

@[simp]
theorem reverseBetaGeneratorEquiv_symm_point (y : H.reverseBeta.Generator) (j : Fin g) :
    (H.reverseBetaGeneratorEquiv.symm y).point j = y.point j :=
  (rfl)

/-- The generator of the reversed diagram occupies the same `α`-arcs. -/
@[simp]
theorem occupied_reverseBetaGeneratorEquiv (x : H.Generator) :
    H.reverseBeta.occupied (H.reverseBetaGeneratorEquiv x) = H.occupied x :=
  (rfl)

/-- The generator of the reversed diagram has the same `0`-chain. -/
@[simp]
theorem generatorChain_reverseBetaGeneratorEquiv (x : H.Generator) :
    H.reverseBeta.generatorChain (H.reverseBetaGeneratorEquiv x) = H.generatorChain x :=
  (rfl)

/-! ### Boundaries and domains -/

/-- The `α`-part of the boundary of a domain is unchanged. -/
@[simp]
theorem alphaBoundary_reverseBeta : H.reverseBeta.alphaBoundary = H.alphaBoundary :=
  AddMonoidHom.ext fun D => funext fun v => by simp

@[simp]
theorem alphaArcBoundary_reverseBeta : H.reverseBeta.alphaArcBoundary = H.alphaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun v => by simp

/-- The border class of a domain is unchanged. -/
@[simp]
theorem borderClass_reverseBeta : H.reverseBeta.borderClass = H.borderClass :=
  AddMonoidHom.ext fun D => funext fun i => by simp

/-- The coefficient of the `β`-part of the boundary of a domain on the reversed arc starting at
`p` is minus its coefficient on the original arc ending at `p`. -/
theorem betaBoundary_reverseBeta_apply (D : Region → ℤ) (p : Point) :
    H.reverseBeta.betaBoundary D p = -H.betaBoundary D (H.betaNext.symm p) := by
  simp only [betaBoundary_apply, reverseBeta_betaLeft, reverseBeta_betaRight]
  abel

/-- The boundary of a `1`-chain on the reversed `β`-arcs: the reversed arc starting at `q` ends at
`H.betaNext.symm q`, and the one ending at `q` starts at `H.betaNext q`. -/
theorem betaArcBoundary_reverseBeta_apply (c : Point → ℤ) (q : Point) :
    H.reverseBeta.betaArcBoundary c q = c (H.betaNext q) - c q := by
  simp

/-- **The corner condition on the `β`-part of the boundary is unchanged.** Reversing the arcs
changes the sign of the `β`-part of the boundary of a domain and the sign of the boundary of each
arc, so the boundary of the `β`-part of the boundary is the same. -/
@[simp]
theorem betaArcBoundary_reverseBeta_betaBoundary (D : Region → ℤ) :
    H.reverseBeta.betaArcBoundary (H.reverseBeta.betaBoundary D) =
      H.betaArcBoundary (H.betaBoundary D) := by
  funext q
  simp only [betaArcBoundary_apply, betaBoundary_reverseBeta_apply, reverseBeta_betaNext,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  abel

/-- **Domains of the reversed diagram.** A domain connects two generators in the reversed diagram
exactly when it connects them in the original one. -/
theorem isDomainBetween_reverseBeta {x y : H.Generator} {D : Region → ℤ} :
    H.reverseBeta.IsDomainBetween (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y)
      D ↔ H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary, generatorChain_reverseBetaGeneratorEquiv]

/-- The reversed diagram has the same periodic domains. -/
@[simp]
theorem periodicDomains_reverseBeta : H.reverseBeta.periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, reverseBeta_borderRegion, alphaBoundary_reverseBeta,
    alphaArcBoundary_reverseBeta, betaArcBoundary_reverseBeta_betaBoundary]

/-- The reversed diagram has the same provincial periodic domains. -/
@[simp]
theorem provincialPeriodicDomains_reverseBeta :
    H.reverseBeta.provincialPeriodicDomains = H.provincialPeriodicDomains := by
  ext P
  simp only [mem_provincialPeriodicDomains_iff, periodicDomains_reverseBeta,
    borderClass_reverseBeta]

/-- The reversed diagram is admissible exactly when the original one is. -/
@[simp]
theorem admissible_reverseBeta : H.reverseBeta.Admissible ↔ H.Admissible := by
  simp only [admissible_iff, periodicDomains_reverseBeta]

/-- The reversed diagram is provincially admissible exactly when the original one is. -/
@[simp]
theorem provinciallyAdmissible_reverseBeta :
    H.reverseBeta.ProvinciallyAdmissible ↔ H.ProvinciallyAdmissible := by
  simp only [provinciallyAdmissible_iff, provincialPeriodicDomains_reverseBeta]

/-- The components of `Σ - β` are unchanged: they are read along the `α`-curves. -/
@[simp]
theorem sameBetaComponent_reverseBeta {r r' : Region} :
    H.reverseBeta.SameBetaComponent r r' ↔ H.SameBetaComponent r r' := by
  simp only [sameBetaComponent_iff, reverseBeta_alphaLeft, reverseBeta_alphaRight]

end BorderedHeegaardRegionSystem

end TauCeti
