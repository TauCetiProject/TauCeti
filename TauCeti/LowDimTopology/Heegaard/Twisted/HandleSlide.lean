/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport

/-!
# The twisted hat differential between old generators after a handle slide

A handle slide (`TauCeti.HeegaardRegionSystem.handleSlide`) slides the `α`-curve `α₁` through `a`
over the `α`-curve `α₂` through `c` along an arc through the region `R = H.alphaLeft a`. The old
generators are generators of the new diagram, and every domain of the new diagram between two of
them is the transport `TauCeti.HeegaardRegionSystem.handleSlideDomain` of a domain of the old
diagram, with the same multiplicities at the basepoints
(`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`); the transport identifies the
periodic domains of the two diagrams
(`TauCeti.HeegaardRegionSystem.handleSlidePeriodicDomainsEquiv`). So the handle slide is a
transport of domains (`TauCeti.HeegaardRegionSystem.handleSlideDomainTransport`) in the sense of
`TauCeti.HeegaardRegionSystem.DomainTransport`, whose map of periodic domains is this
identification (`TauCeti.HeegaardRegionSystem.handleSlideDomainTransport_periodicDomainsHom`).
This file reads off what that says about the twisted hat complex
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential`), over the group rings of the periodic
domains.

Reference domains `D_x` of the old diagram extend to reference domains of the new one with
reference domain `T(D_x)` at each old generator `x`
(`TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains`). For any reference domains `r'`
of the new diagram of this kind, the twisted coefficient of the new diagram between old generators
`x` and `y` is the image, under the isomorphism of group rings induced by the transport, of the sum
of the monomials `t^{A(E)}` over the domains `E` counted from `x` to `y` in the old diagram with
`∂E(a) ≤ E(R_q)` for every `q ≠ c` on `α₂`, where `R_q` is the region to the right of the `α₂`-arc
starting at `q` (`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_handleSlide`): the twisted
form of `TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide`, in which the transported domains
keep their labels. When `R` contains a basepoint, every counted domain satisfies these
inequalities, so the twisted coefficients between old generators are the images of the old ones
(`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_handleSlide_of_mem_range_basepoint`), and the
twisted hat differential of the new diagram, on the coefficients of old generators of the image of
a chain, is the image of the twisted hat differential of the chain
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_handleSlide_twistedChainMap_apply`). The same
holds for the handle slide over a curve oriented oppositely along the region of the slide
(`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`), for which `R_q` is the region
`H.alphaLeft (H.alphaNext.symm q)` to the left of the `α₂`-arc ending at `q`.

This is the part of the twisted hat complex of the new diagram among old generators. The
generators using the copies of the points of `α₂` are cancelled, and the twisted homologies of the
two diagrams compared for a slide through a basepoint region, in
`TauCeti.LowDimTopology.Heegaard.Twisted.HandleSlide.Cancellation`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.handleSlideDomainTransport` and
  `TauCeti.HeegaardRegionSystem.oppositeHandleSlideDomainTransport`: the two handle slides as
  transports of domains.

## Main results

* `TauCeti.HeegaardRegionSystem.handleSlideDomainTransport_periodicDomainsHom` and
  `TauCeti.HeegaardRegionSystem.oppositeHandleSlideDomainTransport_periodicDomainsHom`: the maps
  of periodic domains are the identifications of the periodic domains of the two diagrams, so the
  maps of group rings are bijective
  (`TauCeti.HeegaardRegionSystem.handleSlideDomainTransport_twistedRingHom_bijective` and
  `TauCeti.HeegaardRegionSystem.oppositeHandleSlideDomainTransport_twistedRingHom_bijective`).
* `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_handleSlide`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_handleSlide_of_forall` and
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_handleSlide_of_mem_range_basepoint`: the
  twisted coefficients between old generators after a handle slide.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_handleSlide_twistedChainMap_apply`: the
  twisted hat differential on old generators after a handle slide through a basepoint region.
* `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_oppositeHandleSlide`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_oppositeHandleSlide_of_forall`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_oppositeHandleSlide_of_mem_range_basepoint`
  and
  `TauCeti.HeegaardRegionSystem.twistedHatDifferential_oppositeHandleSlide_twistedChainMap_apply`:
  the same for the handle slide over an oppositely oriented curve.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides), §7 (invariance under nice moves) and §9 (the twisted
  complex in Theorem 9.4).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (handle slide invariance).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients).
-/

public section

open MonoidAlgebra

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Same

variable [DecidableEq Point] {a c : Point} (h : H.IsHandleSlideArc a c)

/-- **The handle slide as a transport of domains.** The old generators are generators of the new
diagram, and the domains of the new diagram between them are the transports
`TauCeti.HeegaardRegionSystem.handleSlideDomain` of the domains of the old diagram between them. -/
def handleSlideDomainTransport : H.DomainTransport (H.handleSlide h) where
  generator := ⟨handleSlideGenerator h, handleSlideGenerator_injective h⟩
  domain := H.handleSlideDomain a c
  domain_injective := H.handleSlideDomain_injective a c
  isDomainBetween_generator_iff := by
    refine fun {x y D'} =>
      (isDomainBetween_handleSlide_iff h).trans ⟨fun ⟨hD, hD'⟩ => ⟨_, hD', hD.symm⟩, ?_⟩
    rintro ⟨D, hD, rfl⟩
    exact ⟨by simp, by simpa using hD⟩
  domain_basepoint D z := by simp
  domain_mem_periodicDomains hQ := (handleSlideDomain_mem_periodicDomains_handleSlide_iff h).mpr hQ

@[simp]
theorem handleSlideDomainTransport_generator :
    ⇑(handleSlideDomainTransport h).generator = handleSlideGenerator h :=
  (rfl)

@[simp]
theorem handleSlideDomainTransport_domain :
    (handleSlideDomainTransport h).domain = H.handleSlideDomain a c :=
  (rfl)

/-- The map of periodic domains of the handle slide is the identification of the periodic domains
of the two diagrams. -/
theorem handleSlideDomainTransport_periodicDomainsHom :
    (handleSlideDomainTransport h).periodicDomainsHom =
      (handleSlidePeriodicDomainsEquiv h).toAddMonoidHom :=
  AddMonoidHom.ext fun _ => Subtype.ext <| by simp

/-- The periodic domains of the diagram after a handle slide are the transports of the old ones. -/
theorem handleSlideDomainTransport_periodicDomainsHom_surjective :
    Function.Surjective (handleSlideDomainTransport h).periodicDomainsHom := by
  rw [handleSlideDomainTransport_periodicDomainsHom]
  exact (handleSlidePeriodicDomainsEquiv h).surjective

/-- The map of the group rings of the periodic domains induced by the handle slide is
bijective. -/
theorem handleSlideDomainTransport_twistedRingHom_bijective :
    Function.Bijective (handleSlideDomainTransport h).twistedRingHom :=
  (handleSlideDomainTransport h).twistedRingHom_bijective
    (handleSlideDomainTransport_periodicDomainsHom_surjective h)

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r : H.ReferenceDomains}
  {r' : (H.handleSlide h).ReferenceDomains}

/-- **The twisted coefficients after a handle slide.** For reference domains of the new diagram
whose reference domain at each old generator `x` is the transport of the old reference domain
`D_x`, the twisted coefficient of an old generator `y` in the twisted hat differential of an old
generator `x` in the new diagram is the image of the sum of the monomials `t^{A(E)}` over the
domains `E` counted from `x` to `y` in the old diagram with `∂E(a) ≤ E(R_q)` for every `q ≠ c` on
`α₂`. -/
theorem twistedHatCoefficient_handleSlide
    (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
    (χ : Region → ℤ) (x y : H.Generator) :
    (H.handleSlide h).twistedHatCoefficient r' (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      (handleSlideDomainTransport h).twistedRingHom
        (∑ᶠ E : {E ∈ H.hatDomains χ x y |
            ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)},
          single (Multiplicative.ofAdd
            ⟨r.label x y E, r.label_mem_periodicDomains_of_mem_hatDomains E.property.1⟩) 1) :=
  (handleSlideDomainTransport h).twistedHatCoefficient_generator hr (Set.sep_subset _ _)
    (hatDomains_handleSlide h χ x y)

/-- A handle slide does not change the twisted coefficient between two old generators when every
domain `E` counted between them satisfies `∂E(a) ≤ E(R_q)` for every `q ≠ c` on `α₂`: the twisted
coefficient of the new diagram is the image of that of the old one. -/
theorem twistedHatCoefficient_handleSlide_of_forall
    (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} {x y : H.Generator}
    (hE : ∀ E ∈ H.hatDomains χ x y,
      ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)) :
    (H.handleSlide h).twistedHatCoefficient r' (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      (handleSlideDomainTransport h).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  (handleSlideDomainTransport h).twistedHatCoefficient_generator_of_hatDomains hr <| by
    rw [handleSlideDomainTransport_generator, hatDomains_handleSlide,
      Set.sep_eq_self_iff_mem_true.mpr hE, handleSlideDomainTransport_domain]

/-- **A handle slide through a basepoint region does not change the twisted coefficients between
old generators.** When the region `R = H.alphaLeft a` through which `α₁` is slid contains a
basepoint, the twisted coefficient between two old generators in the new diagram is the image of
the one in the old diagram. -/
theorem twistedHatCoefficient_handleSlide_of_mem_range_basepoint
    (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} (hR : H.alphaLeft a ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.handleSlide h).twistedHatCoefficient r' (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      (handleSlideDomainTransport h).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  twistedHatCoefficient_handleSlide_of_forall h hr fun _ hE _ _ _ =>
    alphaBoundary_le_of_mem_hatDomains hE hR _

/-- **The twisted hat differential on old generators after a handle slide through a basepoint
region.** When `R` contains a basepoint, the coefficient of an old generator `y` in the twisted hat
differential of the new diagram of the image of a chain `ξ` is the image of the coefficient of `y`
in the twisted hat differential of `ξ`. -/
theorem twistedHatDifferential_handleSlide_twistedChainMap_apply
    (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (ξ : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (y : H.Generator) :
    (H.handleSlide h).twistedHatDifferential r' (Sum.elim χ 1)
        ((handleSlideDomainTransport h).twistedChainMap ξ) (handleSlideGenerator h y) =
      (handleSlideDomainTransport h).twistedRingHom (H.twistedHatDifferential r χ ξ y) :=
  (handleSlideDomainTransport h).twistedHatDifferential_twistedChainMap_apply
    (fun x => twistedHatCoefficient_handleSlide_of_mem_range_basepoint h hr hR x y) ξ

end Same

section Opposite

variable [DecidableEq Point] {a c : Point} (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)

variable (H) in
/-- **The handle slide over a curve oriented oppositely along the region of the slide, as a
transport of domains.** The old generators are generators of the new diagram, and the domains of
the new diagram between them are the transports of the domains of the old diagram between them,
as for the handle slide of the diagram with the orientation of `α₂` reversed. -/
noncomputable def oppositeHandleSlideDomainTransport :
    H.DomainTransport (H.oppositeHandleSlide h) where
  generator := ⟨H.oppositeHandleSlideGenerator h, H.oppositeHandleSlideGenerator_injective h⟩
  domain := (H.reverseAlpha {H.alpha c}).handleSlideDomain a c
  domain_injective := (H.reverseAlpha {H.alpha c}).handleSlideDomain_injective a c
  isDomainBetween_generator_iff := by
    refine fun {x y D'} => H.isDomainBetween_oppositeHandleSlide_iff.trans
      ⟨fun ⟨hD, hD'⟩ => ⟨_, hD', hD.symm⟩, ?_⟩
    rintro ⟨D, hD, rfl⟩
    exact ⟨by simp, by simpa using hD⟩
  domain_basepoint D z := by simp [oppositeHandleSlide_basepoint]
  domain_mem_periodicDomains hQ :=
    H.handleSlideDomain_mem_periodicDomains_oppositeHandleSlide_iff.mpr hQ

@[simp]
theorem oppositeHandleSlideDomainTransport_generator :
    ⇑(H.oppositeHandleSlideDomainTransport h).generator = H.oppositeHandleSlideGenerator h :=
  (rfl)

@[simp]
theorem oppositeHandleSlideDomainTransport_domain :
    (H.oppositeHandleSlideDomainTransport h).domain =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c :=
  (rfl)

/-- The map of periodic domains of the handle slide over an oppositely oriented curve is the
identification of the periodic domains of the two diagrams. -/
theorem oppositeHandleSlideDomainTransport_periodicDomainsHom :
    (H.oppositeHandleSlideDomainTransport h).periodicDomainsHom =
      (H.oppositeHandleSlidePeriodicDomainsEquiv h).toAddMonoidHom :=
  AddMonoidHom.ext fun _ => Subtype.ext <| by simp

/-- The periodic domains of the diagram after a handle slide over an oppositely oriented curve are
the transports of the old ones. -/
theorem oppositeHandleSlideDomainTransport_periodicDomainsHom_surjective :
    Function.Surjective (H.oppositeHandleSlideDomainTransport h).periodicDomainsHom := by
  rw [oppositeHandleSlideDomainTransport_periodicDomainsHom]
  exact (H.oppositeHandleSlidePeriodicDomainsEquiv h).surjective

/-- The map of the group rings of the periodic domains induced by the handle slide over an
oppositely oriented curve is bijective. -/
theorem oppositeHandleSlideDomainTransport_twistedRingHom_bijective :
    Function.Bijective (H.oppositeHandleSlideDomainTransport h).twistedRingHom :=
  (H.oppositeHandleSlideDomainTransport h).twistedRingHom_bijective
    (oppositeHandleSlideDomainTransport_periodicDomainsHom_surjective h)

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r : H.ReferenceDomains}
  {r' : (H.oppositeHandleSlide h).ReferenceDomains}

/-- **The twisted coefficients after a handle slide over an oppositely oriented curve.** For
reference domains of the new diagram whose reference domain at each old generator `x` is the
transport of the old reference domain `D_x`, the twisted coefficient of an old generator `y` in the
twisted hat differential of an old generator `x` in the new diagram is the image of the sum of the
monomials `t^{A(E)}` over the domains `E` counted from `x` to `y` in the old diagram with
`∂E(a) ≤ E(R'_q)` for every `q ≠ c` on `α₂`, where `R'_q` is the region to the left of the
`α₂`-arc ending at `q`. -/
theorem twistedHatCoefficient_oppositeHandleSlide
    (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
    (χ : Region → ℤ) (x y : H.Generator) :
    (H.oppositeHandleSlide h).twistedHatCoefficient r' (Sum.elim χ 1)
        (H.oppositeHandleSlideGenerator h x) (H.oppositeHandleSlideGenerator h y) =
      (H.oppositeHandleSlideDomainTransport h).twistedRingHom
        (∑ᶠ E : {E ∈ H.hatDomains χ x y | ∀ q, H.alpha q = H.alpha c → q ≠ c →
            H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q))},
          single (Multiplicative.ofAdd
            ⟨r.label x y E, r.label_mem_periodicDomains_of_mem_hatDomains E.property.1⟩) 1) :=
  (H.oppositeHandleSlideDomainTransport h).twistedHatCoefficient_generator hr (Set.sep_subset _ _)
    (hatDomains_oppositeHandleSlide h χ x y)

/-- A handle slide over an oppositely oriented curve does not change the twisted coefficient
between two old generators when every domain `E` counted between them satisfies
`∂E(a) ≤ E(R'_q)` for every `q ≠ c` on `α₂`. -/
theorem twistedHatCoefficient_oppositeHandleSlide_of_forall
    (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} {x y : H.Generator}
    (hE : ∀ E ∈ H.hatDomains χ x y, ∀ q, H.alpha q = H.alpha c → q ≠ c →
      H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q))) :
    (H.oppositeHandleSlide h).twistedHatCoefficient r' (Sum.elim χ 1)
        (H.oppositeHandleSlideGenerator h x) (H.oppositeHandleSlideGenerator h y) =
      (H.oppositeHandleSlideDomainTransport h).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  (H.oppositeHandleSlideDomainTransport h).twistedHatCoefficient_generator_of_hatDomains hr <| by
    rw [oppositeHandleSlideDomainTransport_generator, hatDomains_oppositeHandleSlide,
      Set.sep_eq_self_iff_mem_true.mpr hE, oppositeHandleSlideDomainTransport_domain]

/-- A handle slide over an oppositely oriented curve, through a region containing a basepoint,
does not change the twisted coefficients between old generators: they are the images of the old
ones. -/
theorem twistedHatCoefficient_oppositeHandleSlide_of_mem_range_basepoint
    (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} (hR : H.alphaLeft a ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.oppositeHandleSlide h).twistedHatCoefficient r' (Sum.elim χ 1)
        (H.oppositeHandleSlideGenerator h x) (H.oppositeHandleSlideGenerator h y) =
      (H.oppositeHandleSlideDomainTransport h).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  twistedHatCoefficient_oppositeHandleSlide_of_forall h hr fun _ hE _ _ _ =>
    alphaBoundary_le_of_mem_hatDomains hE hR _

/-- After a handle slide over an oppositely oriented curve, through a region containing a
basepoint, the coefficient of an old generator `y` in the twisted hat differential of the new
diagram of the image of a chain `ξ` is the image of the coefficient of `y` in the twisted hat
differential of `ξ`. -/
theorem twistedHatDifferential_oppositeHandleSlide_twistedChainMap_apply
    (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
    {χ : Region → ℤ} (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (ξ : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (y : H.Generator) :
    (H.oppositeHandleSlide h).twistedHatDifferential r' (Sum.elim χ 1)
        ((H.oppositeHandleSlideDomainTransport h).twistedChainMap ξ)
        (H.oppositeHandleSlideGenerator h y) =
      (H.oppositeHandleSlideDomainTransport h).twistedRingHom
        (H.twistedHatDifferential r χ ξ y) :=
  (H.oppositeHandleSlideDomainTransport h).twistedHatDifferential_twistedChainMap_apply
    (fun x => twistedHatCoefficient_oppositeHandleSlide_of_mem_range_basepoint h hr hR x y) ξ

end Opposite

end HeegaardRegionSystem

end TauCeti
