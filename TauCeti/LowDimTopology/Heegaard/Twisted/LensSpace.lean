/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.Twisted.AddBasepoint.CoefficientChange
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# The twisted hat complex of a lens space with an added basepoint

The genus-one diagram of a lens space `L(p, q)` (`TauCeti.HeegaardRegionSystem.lensSpace`) has no
nonzero domain from a generator to itself avoiding the basepoint, and no domain between distinct
generators, so the Koszul comparison of
`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_apply` applies. Its twisted hat
differential vanishes, and after adding a basepoint in the basepoint region the twisted hat
differential sends the generator `(x, 0)` to `(1 + t) (x, 1)` and `(x, 1)` to `0`
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_apply`). Its cycles are
the chains vanishing on the generators `(x, 0)`, since `1 + t` is not a zero divisor
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff`).

For `L(1, 1) = S³` this is the twice-pointed diagram of `S³`: the raw complex has two generators and
zero differential, while the twisted one is the injective multiplication by `1 + t` on the group
ring `𝔽₂[t, t⁻¹]` of the single new periodic domain. Its cokernel `𝔽₂[t, t⁻¹] ⧸ (1 + t)` is `𝔽₂`,
as for `S¹ × S²` in `TauCeti.HeegaardRegionSystem.circleTimesSphereQuotientEquiv`; that quotient is
not computed again here.

The lens space has no periodic domains, so the derived change of coefficients of
`TauCeti.LowDimTopology.Heegaard.Twisted.AddBasepoint.CoefficientChange` applies: the reduction
`t ↦ 1` is injective on the twisted homology of the twice-pointed diagram
(`TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective`),
and the Bockstein map onto it is surjective
(`TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_lensSpace_surjective`). For `S³`
one expects the hat homology `𝔽₂²` to be the reduced twisted homology `𝔽₂` together with the `Tor₁`
term `𝔽₂`; these dimensions are not computed here.

## Main results

* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_apply` and
  `TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff`: the
  twisted hat complex of the diagram of a lens space with an added basepoint.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_lensSpace`: the twisted hat differential of
  the genus-one diagram vanishes.
* `TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_lensSpace_surjective` and
  `TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective`:
  the Bockstein triangle of the twice-pointed diagram is a short exact sequence.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §10
  (twisted coefficients for diagrams with several basepoints).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients).
-/

public section

open MonoidAlgebra

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {s : ZMod p}
  (r : (lensSpace p q s).ReferenceDomains)

/-- **The twisted hat complex of a lens space with an added basepoint.** After adding a basepoint to
the genus-one diagram of `L(p, q)` in its basepoint region, the twisted hat differential sends a
chain `c` to the chain whose coefficient at `(y, 1)` is `(1 + t) c(y, 0)` and whose coefficient at
`(y, 0)` is zero: the direct sum over the generators of the Koszul complex of `1 + t`. For `p = 1`
this is the twice-pointed diagram of `S³`. -/
theorem twistedHatDifferential_addBasepoint_lensSpace_apply
    (c : ((lensSpace p q s).addBasepoint s).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains))
    (y : (lensSpace p q s).Generator) (k : Fin 2) :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace)
        (addBasepointEuler 1 s) c ((lensSpace p q s).addBasepointGenerator s y k) =
      if k = 1 then c ((lensSpace p q s).addBasepointGenerator s y 0) *
        (1 + single (Multiplicative.ofAdd
          ((lensSpace p q s).addBasepointPeriodicDomainsEquiv s (0, 1))) 1)
      else 0 := by
  rw [twistedHatDifferential_addBasepoint_apply _ _ y
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1 · y)]
  simp [twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty (hatDomains_lensSpace _ _)]

/-- **The cycles of the twisted hat complex of a lens space with an added basepoint** are the
chains vanishing on the generators `(x, 0)`: the coefficient `1 + t` is not a zero divisor. -/
theorem twistedHatDifferential_addBasepoint_lensSpace_eq_zero_iff
    (c : ((lensSpace p q s).addBasepoint s).Generator →₀
      MonoidAlgebra (ZMod 2) (Multiplicative ((lensSpace p q s).addBasepoint s).periodicDomains)) :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace)
        (addBasepointEuler 1 s) c = 0 ↔
      ∀ x, c ((lensSpace p q s).addBasepointGenerator s x 0) = 0 := by
  constructor
  · intro h x
    have := twistedHatDifferential_addBasepoint_lensSpace_apply r c x 1
    simp only [h, Finsupp.zero_apply, ite_true] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (one_add_single_ne_zero (by simp) _)
  · intro h
    ext g
    obtain ⟨⟨y, k⟩, rfl⟩ := ((lensSpace p q s).addBasepointGeneratorEquiv s).surjective g
    rw [addBasepointGeneratorEquiv_apply, twistedHatDifferential_addBasepoint_lensSpace_apply,
      h, zero_mul, ite_self, Finsupp.zero_apply]

/-- The twisted hat differential of the genus-one diagram of `L(p, q)` vanishes: no domain is
counted. -/
@[simp]
theorem twistedHatDifferential_lensSpace : (lensSpace p q s).twistedHatDifferential r 1 = 0 := by
  ext c x y
  simp [twistedHatDifferential_apply_eq_sum,
    twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty (hatDomains_lensSpace _ _)]

/-- The twisted hat differential of the genus-one diagram of `L(p, q)` squares to zero, since it
vanishes. -/
theorem twistedHatDifferential_lensSpace_comp_self_eq_zero :
    (lensSpace p q s).twistedHatDifferential r 1 ∘ₗ (lensSpace p q s).twistedHatDifferential r 1 =
      0 := by
  simp

/-- The twisted hat differential of the twice-pointed diagram of `L(p, q)` squares to zero
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_addBasepoint_comp_self_eq_zero`). -/
theorem twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero :
    ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s) ∘ₗ
      ((lensSpace p q s).addBasepoint s).twistedHatDifferential
        (r.addBasepoint mem_range_basepoint_lensSpace) (addBasepointEuler 1 s) = 0 :=
  (lensSpace p q s).twistedHatDifferential_addBasepoint_comp_self_eq_zero
    mem_range_basepoint_lensSpace (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r)

/-- **Every twisted class of the twice-pointed diagram of a lens space is the Bockstein of a hat
class.** After adding a basepoint to the genus-one diagram of `L(p, q)`, the Bockstein map from the
hat homology to the twisted homology is surjective
(`TauCeti.HeegaardRegionSystem.twistedHatBockstein_addBasepoint_surjective`). Under
`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso` this Bockstein map is the map to `Tor₁`
(`TauCeti.HeegaardRegionSystem.addBasepointTwistedTorOneIso_toLinearEquiv_twistedHatTorOneMap`). -/
theorem twistedHatBockstein_addBasepoint_lensSpace_surjective :
    Function.Surjective (twistedHatBockstein
      (zmultiples_addBasepointPeriodicDomainsEquiv_zero_one_eq_top_iff.mpr
        periodicDomains_lensSpace)
      ((lensSpace p q s).addBasepointPeriodicDomainsEquiv_zero_one_ne_zero s)
      (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)) :=
  twistedHatBockstein_addBasepoint_surjective mem_range_basepoint_lensSpace
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r) periodicDomains_lensSpace

/-- **The reduction `t ↦ 1` is injective on the twisted homology of the twice-pointed diagram of a
lens space**
(`TauCeti.HeegaardRegionSystem.homologyMap_augmentationChainMap_addBasepoint_injective`): the
twisted homology embeds in the hat homology, as the classes at the generators `(x, 1)`
(`homologyMap_augmentationChainMap_addBasepointTwistedHomologyEquiv_symm`). -/
theorem homologyMap_augmentationChainMap_addBasepoint_lensSpace_injective :
    Function.Injective
      (LinearMap.homologyMap ((lensSpace p q s).addBasepoint s).augmentationChainMap
        (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r)
        (hatDifferential_comp_self_eq_zero_of_twisted
          (twistedHatDifferential_addBasepoint_lensSpace_comp_self_eq_zero r))
        augmentationChainMap_comp_twistedHatDifferential) :=
  homologyMap_augmentationChainMap_addBasepoint_injective mem_range_basepoint_lensSpace
    (eq_zero_of_isDomainBetween_of_maslovIndex_eq_zero_lensSpace 1)
    (twistedHatDifferential_lensSpace_comp_self_eq_zero r) periodicDomains_lensSpace

end HeegaardRegionSystem

end TauCeti
