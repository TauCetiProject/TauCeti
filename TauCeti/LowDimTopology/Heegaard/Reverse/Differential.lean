/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.Reverse.Alpha

/-!
# The hat differential of a diagram with reversed curves

Reversing the orientations of all the `β`-curves of a pointed Heegaard diagram
(`TauCeti.HeegaardRegionSystem.reverseBeta`) changes neither the generators
(`TauCeti.HeegaardRegionSystem.reverseBetaGeneratorEquiv`), nor the domains connecting two of them
(`TauCeti.HeegaardRegionSystem.isDomainBetween_reverseBeta`), nor their Maslov indices
(`TauCeti.HeegaardRegionSystem.maslovIndex_reverseBeta`), nor the basepoints. So the domains
counted by the hat differential of
`TauCeti.LowDimTopology.Heegaard.HatDifferential` between two generators, and with them the
coefficients of the hat differential, are the same in the two diagrams. The same holds when the
orientations of any set of `α`-curves are reversed (`TauCeti.HeegaardRegionSystem.reverseAlpha`).

## Main results

* `TauCeti.HeegaardRegionSystem.hatDomains_reverseBeta` and
  `TauCeti.HeegaardRegionSystem.hatDomains_reverseAlpha`: the domains counted by the hat
  differential are unchanged.
* `TauCeti.HeegaardRegionSystem.hatCoefficient_reverseBeta` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_reverseAlpha`: so are the coefficients of the hat
  differential.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains) and §4.1 (the hat
  chain complex).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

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

/-- **The hat domains of a diagram with some `α`-curves reversed.** The domains counted by the hat
differential between two generators are the same in the two diagrams. -/
@[simp]
theorem hatDomains_reverseAlpha (s : Finset (Fin n)) (χ : Region → ℤ) (x y : H.Generator) :
    (H.reverseAlpha s).hatDomains χ (H.reverseAlphaGeneratorEquiv s x)
      (H.reverseAlphaGeneratorEquiv s y) = H.hatDomains χ x y := by
  ext D
  simp only [mem_hatDomains_iff, isDomainBetween_reverseAlpha, maslovIndex_reverseAlpha,
    reverseAlpha_basepoint]

/-- **The hat differential of a diagram with some `α`-curves reversed.** Its coefficient between
two generators is the coefficient of the original diagram. -/
@[simp]
theorem hatCoefficient_reverseAlpha (s : Finset (Fin n)) (χ : Region → ℤ) (x y : H.Generator) :
    (H.reverseAlpha s).hatCoefficient χ (H.reverseAlphaGeneratorEquiv s x)
      (H.reverseAlphaGeneratorEquiv s y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_reverseAlpha]

end HeegaardRegionSystem

end TauCeti
