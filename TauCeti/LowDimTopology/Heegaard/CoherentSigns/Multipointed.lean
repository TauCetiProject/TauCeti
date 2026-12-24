/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed

/-!
# Coherent sign systems through several basepoints

In a multipointed Heegaard diagram `(Σ, α, β, z₁, …, z_b)`, the minus flavor of Heegaard Floer
homology counts holomorphic disks through every basepoint, recording the multiplicity `n_{zᵢ}` at
`zᵢ` as a power of a variable `Uᵢ`. Over the integers these counts need orientations of the disks
through the basepoints, and two orientation systems differ by a coherent sign system of the diagram
with its basepoints forgotten, `H.unpointed.CoherentSigns`
(`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed`). That file classifies these systems
along any family of domains `A z`, one for each basepoint `z`, that are periodic once the
basepoints are forgotten and have multiplicity one at `z` and zero at the other basepoints. With a
single basepoint the whole surface is such a family. This file supplies the family for several
basepoints.

Suppose that distinct basepoints lie in distinct components of `Σ - α`, as they do in a balanced
diagram (`TauCeti.HeegaardRegionSystem.IsBalanced`), and write `A(z)` for the domain of the
component of `Σ - α` containing `z` (`TauCeti.HeegaardRegionSystem.alphaComponentDomain`). Each
`A(z)` is periodic once the basepoints are forgotten
(`TauCeti.HeegaardRegionSystem.alphaComponentDomain_mem_periodicDomains_unpointed`), with
multiplicity one at `z` and zero at the other basepoints
(`TauCeti.HeegaardRegionSystem.alphaComponentDomain_basepoint_apply_basepoint`). So a domain `D`
from `x` to `y` is the domain `D - ∑_z n_z(D) A(z)` from `x` to `y` avoiding the basepoints,
followed by `n_z(D)` copies of each `A(z)` at `y`, and the results of
`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed` for families apply to `A`:

* `s(x, y, D) = s(x, y, D - ∑_z n_z(D) A(z)) ∏_z s(y, y, A(z))^{n_z(D)}`
  (`CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow`), so a coherent sign system through the
  basepoints is determined by its restriction and the signs `s(x, x, A(z))` of the components
  (`CoherentSigns.familySign`, `CoherentSigns.eq_of_restrict_eq_of_familySign_eq`);
* conversely a coherent sign system on the domains avoiding the basepoints and a sign for each
  component give a coherent sign system through the basepoints (`CoherentSigns.extendFamily`), so
  every coherent sign system on the domains avoiding the basepoints extends through them
  (`CoherentSigns.restrict_surjective`), uniquely if every component is to have the sign `1`
  (`CoherentSigns.kerFamilySignEquiv`);
* when every generator is joined to `x` by a domain, the coherent sign systems through the
  basepoints modulo gauge transformations are the pairs of a character of the periodic domains
  with values in `ℤˣ` and a sign for each basepoint
  (`CoherentSigns.quotientRangeCoboundaryFamilySignEquiv`). The domains from `x` to itself are the
  sums of a periodic domain and a combination of the `A(z)`
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains`), so
  these pairs are the characters of the domains from `x` to itself, which the classification
  `CoherentSigns.quotientRangeCoboundaryEquiv` of the diagram with its basepoints forgotten gives.
  On a geometric diagram the periodic domains stand for `H₂(Y; ℤ)`, an identification which is
  geometric and is not formalized here.

When every region lies in the component of a basepoint, the whole surface is `∑_z A(z)` and its
sign is the product of the signs of the components
(`CoherentSigns.surfaceSign_eq_prod_familySign`), linking this to the single-basepoint
classification by the sign of the surface.

## Main results

* `TauCeti.HeegaardRegionSystem.CoherentSigns.restrict_surjective`: every coherent sign system on
  the domains avoiding the basepoints extends through them.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.surfaceSign_eq_prod_familySign`: the sign of the
  whole surface is the product of the signs of the components of the basepoints.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems on
  all Whitney disks and their classification).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multipointed Heegaard diagrams,
  their classes `π₂(x, x)` and the components of `Σ - α`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

namespace CoherentSigns

variable (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')

include hz

/-- When distinct basepoints lie in distinct components of `Σ - α`, every coherent sign system on
the domains avoiding the basepoints is the restriction of a coherent sign system through the
basepoints: its extension along the domains of the components of the basepoints. -/
theorem restrict_surjective : Function.Surjective (restrict (H := H)) := by
  classical
  have := H.finite_basepoint (basepoint_injective_of_sameAlphaComponent hz)
  have := Fintype.ofFinite Basepoint
  exact fun s₀ => ⟨extendFamily (fun z => H.alphaComponentDomain_mem_periodicDomains_unpointed _)
    (H.alphaComponentDomain_basepoint_apply_basepoint hz) (s₀, 1), restrict_extendFamily _ _ _⟩

/-- **The sign of the whole surface.** When every region lies in the component of `Σ - α` of
exactly one basepoint, the whole surface is the sum of the domains of these components, and its
sign is the product of their signs. -/
theorem surfaceSign_eq_prod_familySign [Fintype Basepoint]
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) (s : H.unpointed.CoherentSigns)
    (x : H.Generator) :
    surfaceSign s x =
      ∏ z, familySign (fun z => H.alphaComponentDomain (H.basepoint z)) s x z := by
  rw [surfaceSign_apply, ← sum_alphaComponentDomain_basepoint hz hcover]
  simpa using sign_sum_zsmul s x Finset.univ 1 fun z =>
    H.alphaComponentDomain_mem_periodicDomains_unpointed (H.basepoint z)

end CoherentSigns

end HeegaardRegionSystem

end TauCeti
