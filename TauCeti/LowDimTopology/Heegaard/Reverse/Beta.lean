/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.Nice
public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility

/-!
# Reversing the orientations of the `β`-curves

The incidence data `TauCeti.HeegaardRegionSystem` of a pointed Heegaard diagram records an
orientation of every attaching curve: the intersection points along a curve follow each other in
the order of `alphaNext` or `betaNext`, and the arcs between them have a region on their left and
one on their right. These orientations are auxiliary choices, not part of the diagram. This file
reverses the orientations of all the `β`-curves (`TauCeti.HeegaardRegionSystem.reverseBeta`): the
successor along a `β`-curve becomes the predecessor, `betaNext.symm`. The arc starting at `p` in the
reversed diagram is the arc of the original diagram ending at `p`, the one starting at
`betaNext.symm p`, traversed backwards, so its left and right sides are exchanged:

* the region to the left of the arc starting at `p` is `betaRight (betaNext.symm p)`;
* the region to the right of the arc starting at `p` is `betaLeft (betaNext.symm p)`.

The `α`-curves, the regions and the basepoints are unchanged. The four region labels at each
crossing stay compatible, with the two local orientations of the crossing exchanged
(`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.reverse_right`), and reversing twice gives back
the original diagram (`TauCeti.HeegaardRegionSystem.reverseBeta_reverseBeta`).

Nothing of the theory of domains depends on these orientations:

* the generators are the same, as the labels of the intersection points by their curves are
  unchanged (`TauCeti.HeegaardRegionSystem.reverseBetaGeneratorEquiv`);
* the `β`-part of the boundary of a domain changes sign and moves to the reversed arcs, and the
  boundary of a `1`-chain is taken along the reversed arcs, so the corner condition
  `∂(∂D ∩ β) = x - y` is unchanged
  (`TauCeti.HeegaardRegionSystem.betaArcBoundary_reverseBeta_betaBoundary`); hence so are the
  domains connecting two generators (`TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`) and
  the periodic domains (`TauCeti.HeegaardRegionSystem.periodicDomains_reverseBeta`);
* the corners at a crossing are read along the `α`-curves, so the point measures, the Euler
  measures and the Maslov indices are unchanged
  (`TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`), and with them the periodic Maslov
  indices, weak and strong admissibility, the relative grading
  (`TauCeti.HeegaardRegionSystem.relativeGrading_reverseBeta`) and the coefficients of the hat
  differential (`TauCeti.HeegaardRegionSystem.hatCoefficient_reverseBeta`); so are the numbers of
  corners of the regions, and with them niceness
  (`TauCeti.HeegaardRegionSystem.isNice_reverseBeta`).

So a construction made for one orientation of the `β`-curves applies to the other through the
reversed diagram. The finger move of `TauCeti.LowDimTopology.Heegaard.FingerMove` crosses a `β`-arc
having the region of the finger to its right; the reversal gives the move across a `β`-arc having
it to its left, in `TauCeti.LowDimTopology.Heegaard.FingerMove.Left`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.reverseBeta`: the diagram with the orientations of the `β`-curves
  reversed.
* `TauCeti.HeegaardRegionSystem.reverseBetaGeneratorEquiv`: the generators of the two diagrams.

## Main results

* `TauCeti.HeegaardRegionSystem.reverseBeta_reverseBeta`: the reversal is an involution.
* `TauCeti.HeegaardRegionSystem.betaArcBoundary_reverseBeta_betaBoundary`: the corner condition on
  the `β`-part of the boundary is unchanged.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.periodicDomains_reverseBeta`: the domains between two generators and
  the periodic domains are unchanged.
* `TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.relativeGrading_reverseBeta`: so are the Maslov indices, the
  periodic Maslov indices and the relative grading.
* `TauCeti.HeegaardRegionSystem.hatDomains_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_reverseBeta`: and the domains counted by the hat
  differential and its coefficients.
* `TauCeti.HeegaardRegionSystem.weaklyAdmissible_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissibleAt_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.stronglyAdmissible_reverseBeta`: and the admissibility conditions.
* `TauCeti.HeegaardRegionSystem.cornerCount_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.isNice_reverseBeta`,
  `TauCeti.HeegaardRegionSystem.isNiceAwayFrom_reverseBeta`: the regions keep their corners, so
  niceness is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §4.2 (admissibility) and §5 (finger moves and winding).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

section Crossing

variable {A B R : Type*} {aNext : Equiv.Perm A} {aLeft aRight : A → R} {bNext : Equiv.Perm B}
  {bLeft bRight : B → R} {a₀ : A} {b₀ : B}

/-- Reversing the orientation of the second curve at a compatible crossing keeps it compatible,
with the two local orientations of the crossing exchanged: the arc of the reversed curve starting at
`b` is the arc of the original curve ending at `b`, traversed backwards, so its left and right
regions are those of the original arc starting at `bNext.symm b`, exchanged. -/
theorem IsCrossingCompatible.reverse_right
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) :
    IsCrossingCompatible aNext aLeft aRight bNext.symm (bRight ∘ bNext.symm) (bLeft ∘ bNext.symm)
      a₀ b₀ := by
  rcases isCrossingCompatible_iff.1 h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact isCrossingCompatible_iff.2 (Or.inr ⟨by simpa using h₁, by simpa using h₂,
      by simpa using h₃, by simpa using h₄⟩)
  · exact isCrossingCompatible_iff.2 (Or.inl ⟨by simpa using h₁, by simpa using h₂,
      by simpa using h₃, by simpa using h₄⟩)

end Crossing

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- **The diagram with reversed `β`-curves.** The same curves, regions and basepoints, with the
orientations of all the `β`-curves reversed: the successor along a `β`-curve is the predecessor
`H.betaNext.symm`, and the arc starting at `p`, which is the original arc starting at
`H.betaNext.symm p` traversed backwards, has `H.betaRight (H.betaNext.symm p)` on its left and
`H.betaLeft (H.betaNext.symm p)` on its right. -/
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
  crossingCompatible p := (H.crossingCompatible p).reverse_right
  regionCovered r := by
    rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | h
    · exact Or.inl ⟨p, Or.inl hp⟩
    · exact Or.inl ⟨p, Or.inr (Or.inl hp)⟩
    · exact Or.inl ⟨H.betaNext p, Or.inr (Or.inr (Or.inr (by simpa using hp)))⟩
    · exact Or.inl ⟨H.betaNext p, Or.inr (Or.inr (Or.inl (by simpa using hp)))⟩
    · exact Or.inr h
  basepoint := H.basepoint

@[simp]
theorem reverseBeta_alpha : H.reverseBeta.alpha = H.alpha :=
  (rfl)

@[simp]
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
theorem reverseBeta_basepoint : H.reverseBeta.basepoint = H.basepoint :=
  (rfl)

/-- **Reversing the `β`-curves twice** gives back the original diagram. -/
@[simp]
theorem reverseBeta_reverseBeta : H.reverseBeta.reverseBeta = H := by
  obtain ⟨_, _, _, b, _, _, _, bl, br, _, _, _, _⟩ := H
  simp [reverseBeta, Function.comp_def]

/-! ### Generators -/

/-- **The generators of the reversed diagram** are those of the original one: the curve labels of
the intersection points are unchanged. -/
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

/-- The generator of the reversed diagram has the same `0`-chain. -/
@[simp]
theorem generatorChain_reverseBetaGeneratorEquiv (x : H.Generator) :
    H.reverseBeta.generatorChain (H.reverseBetaGeneratorEquiv x) = H.generatorChain x :=
  (rfl)

/-! ### Boundaries and domains -/

/-- The `α`-part of the boundary of a domain is unchanged. -/
@[simp]
theorem alphaBoundary_reverseBeta : H.reverseBeta.alphaBoundary = H.alphaBoundary :=
  AddMonoidHom.ext fun D => funext fun p => by simp

@[simp]
theorem alphaArcBoundary_reverseBeta : H.reverseBeta.alphaArcBoundary = H.alphaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun q => by simp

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
  simp [betaArcBoundary_apply]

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
  simp only [mem_periodicDomains_iff, reverseBeta_basepoint, alphaBoundary_reverseBeta,
    alphaArcBoundary_reverseBeta, betaArcBoundary_reverseBeta_betaBoundary]

/-- The reversed diagram is weakly admissible exactly when the original one is. -/
@[simp]
theorem weaklyAdmissible_reverseBeta : H.reverseBeta.WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff, periodicDomains_reverseBeta]

/-! ### Point measures and Maslov indices -/

/-- The corners at a crossing are read along the `α`-curves, so they are unchanged. -/
@[simp]
theorem cornerRegion_reverseBeta : H.reverseBeta.cornerRegion = H.cornerRegion := by
  funext p
  simp [cornerRegion_eq]

/-- The reversed diagram has the same point measures. -/
@[simp]
theorem pointMeasure_reverseBeta : H.reverseBeta.pointMeasure = H.pointMeasure :=
  AddMonoidHom.ext fun D => funext fun p => by simp

/-- The generator of the reversed diagram has the same point measures. -/
@[simp]
theorem generatorPointMeasure_reverseBeta (x : H.Generator) :
    H.reverseBeta.generatorPointMeasure (H.reverseBetaGeneratorEquiv x) =
      H.generatorPointMeasure x :=
  AddMonoidHom.ext fun D => by simp [generatorPointMeasure_apply]

section Nice

variable [Fintype Point] [DecidableEq Region]

/-- The regions keep their corners. -/
@[simp]
theorem cornerCount_reverseBeta : H.reverseBeta.cornerCount = H.cornerCount := by
  funext r
  simp [cornerCount_eq_card]

variable {χ : Region → ℤ}

/-- The reversed diagram is nice exactly when the original one is. -/
@[simp]
theorem isNice_reverseBeta : H.reverseBeta.IsNice χ ↔ H.IsNice χ := by
  simp [isNice_iff]

/-- The reversed diagram is nice away from a region exactly when the original one is. -/
@[simp]
theorem isNiceAwayFrom_reverseBeta {r₀ : Region} :
    H.reverseBeta.IsNiceAwayFrom χ r₀ ↔ H.IsNiceAwayFrom χ r₀ := by
  simp [isNiceAwayFrom_iff]

end Nice

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The reversed diagram has the same Euler measures. -/
@[simp]
theorem eulerMeasure_reverseBeta (χ : Region → ℤ) :
    H.reverseBeta.eulerMeasure χ = H.eulerMeasure χ :=
  AddMonoidHom.ext fun D => by
    rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
      pointMeasure_reverseBeta]

/-- **The Maslov indices of the reversed diagram.** At the same generators, a domain has the same
Maslov index in the two diagrams. -/
@[simp]
theorem maslovIndex_reverseBeta (χ : Region → ℤ) (x y : H.Generator) :
    H.reverseBeta.maslovIndex χ (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y) =
      H.maslovIndex χ x y :=
  AddMonoidHom.ext fun D => by
    simp only [maslovIndex_apply, eulerMeasure_reverseBeta, generatorPointMeasure_reverseBeta]

/-- The periodic Maslov indices at a generator are unchanged. -/
@[simp]
theorem periodicMaslovIndices_reverseBeta (χ : Region → ℤ) (x : H.Generator) :
    H.reverseBeta.periodicMaslovIndices χ (H.reverseBetaGeneratorEquiv x) =
      H.periodicMaslovIndices χ x := by
  simp only [periodicMaslovIndices_def, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

/-- **The relative grading of the reversed diagram.** Two generators have the same relative grading
in the two diagrams, since they are joined by the same domains, with the same Maslov indices. -/
@[simp]
theorem relativeGrading_reverseBeta [Fintype Basepoint] (χ : Region → ℤ) (x y : H.Generator) :
    H.reverseBeta.relativeGrading χ (H.reverseBetaGeneratorEquiv x)
      (H.reverseBetaGeneratorEquiv y) = H.relativeGrading χ x y :=
  relativeGrading_eq_of_isDomainBetween_eq (funext fun _ => propext H.isDomainBetween_reverseBeta)
    fun _ => by rw [maslovIndex_reverseBeta, reverseBeta_basepoint]

/-- **The hat domains of the reversed diagram.** The domains counted by the hat differential
between two generators are the same in the two diagrams. -/
@[simp]
theorem hatDomains_reverseBeta (χ : Region → ℤ) (x y : H.Generator) :
    H.reverseBeta.hatDomains χ (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y) =
      H.hatDomains χ x y := by
  ext D
  simp only [mem_hatDomains_iff, isDomainBetween_reverseBeta, maslovIndex_reverseBeta,
    reverseBeta_basepoint]

/-- **The hat differential of the reversed diagram.** Its coefficient between two generators is
the coefficient of the original diagram. -/
@[simp]
theorem hatCoefficient_reverseBeta (χ : Region → ℤ) (x y : H.Generator) :
    H.reverseBeta.hatCoefficient χ (H.reverseBetaGeneratorEquiv x)
      (H.reverseBetaGeneratorEquiv y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_reverseBeta]

variable {χ : Region → ℤ} {x : H.Generator}

/-- The reversed diagram is weakly admissible at a generator exactly when the original one is. -/
@[simp]
theorem weaklyAdmissibleAt_reverseBeta :
    H.reverseBeta.WeaklyAdmissibleAt χ (H.reverseBetaGeneratorEquiv x) ↔
      H.WeaklyAdmissibleAt χ x := by
  simp only [weaklyAdmissibleAt_iff, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

/-- The reversed diagram is strongly admissible at a generator exactly when the original one is. -/
@[simp]
theorem stronglyAdmissible_reverseBeta :
    H.reverseBeta.StronglyAdmissible χ (H.reverseBetaGeneratorEquiv x) ↔
      H.StronglyAdmissible χ x := by
  simp only [stronglyAdmissible_iff, periodicDomains_reverseBeta, maslovIndex_reverseBeta]

end HeegaardRegionSystem

end TauCeti
