/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport

/-!
# The twisted hat differential between old generators after a finger move

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) pushes a finger of the `α`-arc starting
at `a = P.alphaStart` through the region `R = H.alphaLeft a` to its left and across a `β`-arc into
the region `R'` beyond it. The old generators are generators of the new diagram, and every domain
of the new diagram between two of them is the transport
`TauCeti.HeegaardRegionSystem.fingerMoveDomain` of a domain of the old diagram, with the same
multiplicities at the basepoints; the transport identifies the periodic domains of the two diagrams
(`TauCeti.HeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`). So the finger move is a transport
of domains (`TauCeti.HeegaardRegionSystem.fingerMoveDomainTransport`) in the sense of
`TauCeti.HeegaardRegionSystem.DomainTransport`, and this file reads off what that says about the
twisted hat complex (`TauCeti.HeegaardRegionSystem.twistedHatDifferential`), over the group rings
of the periodic domains.

Reference domains `D_x` of the old diagram extend to reference domains of the new one with
reference domain `T(D_x)` at each old generator `x`
(`TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains`). For any reference domains `r'`
of the new diagram of this kind, the twisted coefficient of the new diagram between old generators
`x` and `y` is the image, under the map of group rings induced by the transport, of the sum of the
monomials `t^{A(D)}` over the domains `D` counted from `x` to `y` in the old diagram with
`∂D(a) ≤ D(R')` (`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove`): the twisted
form of `TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove`, in which the transported domains
keep their labels. When the finger leaves the `α`-curve into a region containing a basepoint,
every counted domain satisfies this inequality, so the twisted coefficients between old generators
are the images of the old ones
(`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove_of_mem_range_basepoint`), and the
twisted hat differential of the new diagram, on the coefficients of old generators of the image of
a chain, is the image of the twisted hat differential of the chain
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_fingerMove_twistedChainMap_apply`). The same
holds for the finger move across a `β`-arc having the finger on its left
(`TauCeti.HeegaardRegionSystem.leftFingerMove`), for which `R'` is the region to the right of the
`β`-arc ending at `P.betaStart`.

This is the part of the twisted hat complex of the new diagram among old generators. The new
generators, joined by the tip of the finger, are cancelled in
`TauCeti.LowDimTopology.Heegaard.Twisted.FingerMove.Cancellation`, which identifies the twisted
homologies of the two diagrams for a finger leaving into a region containing a basepoint.

## Main definitions

* `TauCeti.HeegaardRegionSystem.fingerMoveDomainTransport` and
  `TauCeti.HeegaardRegionSystem.leftFingerMoveDomainTransport`: the two finger moves as transports
  of domains.

## Main results

* `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove_of_forall` and
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove_of_mem_range_basepoint`: the
  twisted coefficients between old generators after a finger move.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_fingerMove_twistedChainMap_apply`: the
  twisted hat differential on old generators after a finger move out of a basepoint region.
* `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_leftFingerMove`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_leftFingerMove_of_forall`,
  `TauCeti.HeegaardRegionSystem.twistedHatCoefficient_leftFingerMove_of_mem_range_basepoint` and
  `TauCeti.HeegaardRegionSystem.twistedHatDifferential_leftFingerMove_twistedChainMap_apply`: the
  same for the finger move across a `β`-arc having the finger on its left.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.3 (nice isotopies), §7 (invariance under nice moves) and §9 (the twisted complex in
  Theorem 9.4).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (isotopy invariance).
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

section Right

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

variable (H) in
/-- **The finger move as a transport of domains.** The old generators are generators of the new
diagram, and the domains of the new diagram between them are the transports
`TauCeti.HeegaardRegionSystem.fingerMoveDomain` of the domains of the old diagram between them. -/
def fingerMoveDomainTransport : H.DomainTransport (H.fingerMove hP) where
  generator := ⟨H.fingerMoveGenerator hP, H.fingerMoveGenerator_injective hP⟩
  domain := H.fingerMoveDomain P
  domain_injective := H.fingerMoveDomain_injective P
  isDomainBetween_generator_iff := by
    refine fun {x y D'} =>
      H.isDomainBetween_fingerMove_iff.trans ⟨fun ⟨hD, h⟩ => ⟨_, h, hD.symm⟩, ?_⟩
    rintro ⟨D, h, rfl⟩
    exact ⟨by simp, by simpa using h⟩
  domain_basepoint D z := by simp
  domain_mem_periodicDomains hQ := H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff.mpr hQ

@[simp]
theorem fingerMoveDomainTransport_generator :
    ⇑(H.fingerMoveDomainTransport hP).generator = H.fingerMoveGenerator hP :=
  (rfl)

@[simp]
theorem fingerMoveDomainTransport_domain :
    (H.fingerMoveDomainTransport hP).domain = H.fingerMoveDomain P :=
  (rfl)

/-- Every periodic domain of the diagram after a finger move is the transport of one of the old
diagram. -/
theorem fingerMoveDomainTransport_periodicDomainsHom_surjective :
    Function.Surjective (H.fingerMoveDomainTransport hP).periodicDomainsHom := fun Q =>
  ⟨(H.fingerMovePeriodicDomainsEquiv hP).symm Q,
    Subtype.ext (by simpa using (H.mem_periodicDomains_fingerMove_iff.mp Q.property).1.symm)⟩

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r : H.ReferenceDomains}
  {r' : (H.fingerMove hP).ReferenceDomains}

/-- **The twisted coefficients after a finger move.** For reference domains of the new diagram
whose reference domain at each old generator `x` is the transport of the old reference domain
`D_x`, the twisted coefficient of an old generator `y` in the twisted hat differential of an old
generator `x` in the new diagram is the image of the sum of the monomials `t^{A(D)}` over the
domains `D` counted from `x` to `y` in the old diagram with `∂D(a) ≤ D(R')`. -/
theorem twistedHatCoefficient_fingerMove
    (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
    (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.fingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.fingerMoveGenerator hP x) (H.fingerMoveGenerator hP y) =
      (H.fingerMoveDomainTransport hP).twistedRingHom
        (∑ᶠ D : {D ∈ H.hatDomains χ x y |
            H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)},
          single (Multiplicative.ofAdd
            ⟨r.label x y D, r.label_mem_periodicDomains_of_mem_hatDomains D.property.1⟩) 1) :=
  (H.fingerMoveDomainTransport hP).twistedHatCoefficient_generator hr (Set.sep_subset _ _)
    (H.hatDomains_fingerMove hP χ e x y)

/-- A finger move does not change the twisted coefficient between two old generators when every
domain `D` counted between them satisfies `∂D(a) ≤ D(R')`: the twisted coefficient of the new
diagram is the image of that of the old one. -/
theorem twistedHatCoefficient_fingerMove_of_forall
    (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) {x y : H.Generator}
    (h : ∀ D ∈ H.hatDomains χ x y, H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)) :
    (H.fingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.fingerMoveGenerator hP x) (H.fingerMoveGenerator hP y) =
      (H.fingerMoveDomainTransport hP).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  (H.fingerMoveDomainTransport hP).twistedHatCoefficient_generator_of_hatDomains hr <| by
    rw [fingerMoveDomainTransport_generator, hatDomains_fingerMove,
      Set.sep_eq_self_iff_mem_true.mpr h, fingerMoveDomainTransport_domain]

/-- **A finger move out of a basepoint region does not change the twisted coefficients between old
generators.** When the region `R` into which the finger leaves the `α`-curve contains a basepoint,
the twisted coefficient between two old generators in the new diagram is the image of the one in
the old diagram. -/
theorem twistedHatCoefficient_fingerMove_of_mem_range_basepoint
    (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
    (x y : H.Generator) :
    (H.fingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.fingerMoveGenerator hP x) (H.fingerMoveGenerator hP y) =
      (H.fingerMoveDomainTransport hP).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  H.twistedHatCoefficient_fingerMove_of_forall hP hr e fun _ hD =>
    alphaBoundary_le_of_mem_hatDomains hD hR _

/-- **The twisted hat differential on old generators after a finger move out of a basepoint
region.** When `R` contains a basepoint, the coefficient of an old generator `y` in the twisted hat
differential of the new diagram of the image of a chain `c` is the image of the coefficient of `y`
in the twisted hat differential of `c`. -/
theorem twistedHatDifferential_fingerMove_twistedChainMap_apply
    (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (y : H.Generator) :
    (H.fingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e)
        ((H.fingerMoveDomainTransport hP).twistedChainMap c) (H.fingerMoveGenerator hP y) =
      (H.fingerMoveDomainTransport hP).twistedRingHom (H.twistedHatDifferential r χ c y) :=
  (H.fingerMoveDomainTransport hP).twistedHatDifferential_twistedChainMap_apply
    (fun x => H.twistedHatCoefficient_fingerMove_of_mem_range_basepoint hP hr e hR x y) c

end Right

section Left

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

variable (H) in
/-- **The finger move across a `β`-arc having the finger on its left, as a transport of
domains.** The old generators are generators of the new diagram, and the domains of the new
diagram between them are the transports of the domains of the old diagram between them, as for the
finger move of the diagram with the `β`-curves reversed. -/
def leftFingerMoveDomainTransport : H.DomainTransport (H.leftFingerMove hP) where
  generator := ⟨H.leftFingerMoveGenerator hP, H.leftFingerMoveGenerator_injective hP⟩
  domain := H.reverseBeta.fingerMoveDomain P
  domain_injective := H.reverseBeta.fingerMoveDomain_injective P
  isDomainBetween_generator_iff := by
    refine fun {x y D'} =>
      H.isDomainBetween_leftFingerMove_iff.trans ⟨fun ⟨hD, h⟩ => ⟨_, h, hD.symm⟩, ?_⟩
    rintro ⟨D, h, rfl⟩
    exact ⟨by simp, by simpa using h⟩
  domain_basepoint D z := by simp
  domain_mem_periodicDomains hQ :=
    H.fingerMoveDomain_mem_periodicDomains_leftFingerMove_iff.mpr hQ

@[simp]
theorem leftFingerMoveDomainTransport_generator :
    ⇑(H.leftFingerMoveDomainTransport hP).generator = H.leftFingerMoveGenerator hP :=
  (rfl)

@[simp]
theorem leftFingerMoveDomainTransport_domain :
    (H.leftFingerMoveDomainTransport hP).domain = H.reverseBeta.fingerMoveDomain P :=
  (rfl)

/-- Every periodic domain of the diagram after a finger move across a `β`-arc having the finger on
its left is the transport of one of the old diagram. -/
theorem leftFingerMoveDomainTransport_periodicDomainsHom_surjective :
    Function.Surjective (H.leftFingerMoveDomainTransport hP).periodicDomainsHom := fun Q =>
  ⟨⟨_, (H.mem_periodicDomains_leftFingerMove_iff.mp Q.property).2⟩,
    Subtype.ext (by simpa using (H.mem_periodicDomains_leftFingerMove_iff.mp Q.property).1.symm)⟩

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r : H.ReferenceDomains}
  {r' : (H.leftFingerMove hP).ReferenceDomains}

/-- **The twisted coefficients after a finger move across a `β`-arc having the finger on its
left.** For reference domains of the new diagram whose reference domain at each old generator `x`
is the transport of the old reference domain `D_x`, the twisted coefficient of an old generator `y`
in the twisted hat differential of an old generator `x` in the new diagram is the image of the sum
of the monomials `t^{A(D)}` over the domains `D` counted from `x` to `y` in the old diagram with
`∂D(a) ≤ D(R')`, where `R'` is the region to the right of the `β`-arc ending at
`P.betaStart`. -/
theorem twistedHatCoefficient_leftFingerMove
    (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
      H.reverseBeta.fingerMoveDomain P (r.domain x))
    (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.leftFingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      (H.leftFingerMoveDomainTransport hP).twistedRingHom
        (∑ᶠ D : {D ∈ H.hatDomains χ x y |
            H.alphaBoundary D P.alphaStart ≤ D (H.betaRight (H.betaNext.symm P.betaStart))},
          single (Multiplicative.ofAdd
            ⟨r.label x y D, r.label_mem_periodicDomains_of_mem_hatDomains D.property.1⟩) 1) :=
  (H.leftFingerMoveDomainTransport hP).twistedHatCoefficient_generator hr (Set.sep_subset _ _)
    (H.hatDomains_leftFingerMove hP χ e x y)

/-- A finger move across a `β`-arc having the finger on its left does not change the twisted
coefficient between two old generators when every domain `D` counted between them satisfies
`∂D(a) ≤ D(R')`. -/
theorem twistedHatCoefficient_leftFingerMove_of_forall
    (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
      H.reverseBeta.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) {x y : H.Generator}
    (h : ∀ D ∈ H.hatDomains χ x y,
      H.alphaBoundary D P.alphaStart ≤ D (H.betaRight (H.betaNext.symm P.betaStart))) :
    (H.leftFingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      (H.leftFingerMoveDomainTransport hP).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  (H.leftFingerMoveDomainTransport hP).twistedHatCoefficient_generator_of_hatDomains hr <|
    by rw [leftFingerMoveDomainTransport_generator, hatDomains_leftFingerMove,
      Set.sep_eq_self_iff_mem_true.mpr h, leftFingerMoveDomainTransport_domain]

/-- A finger move across a `β`-arc having the finger on its left, out of a region containing a
basepoint, does not change the twisted coefficients between old generators: they are the images
of the old ones. -/
theorem twistedHatCoefficient_leftFingerMove_of_mem_range_basepoint
    (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
      H.reverseBeta.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
    (x y : H.Generator) :
    (H.leftFingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      (H.leftFingerMoveDomainTransport hP).twistedRingHom (H.twistedHatCoefficient r χ x y) :=
  H.twistedHatCoefficient_leftFingerMove_of_forall hP hr e fun _ hD =>
    alphaBoundary_le_of_mem_hatDomains hD hR _

/-- After a finger move across a `β`-arc having the finger on its left, out of a region containing
a basepoint, the coefficient of an old generator `y` in the twisted hat differential of the new
diagram of the image of a chain `c` is the image of the coefficient of `y` in the twisted hat
differential of `c`. -/
theorem twistedHatDifferential_leftFingerMove_twistedChainMap_apply
    (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
      H.reverseBeta.fingerMoveDomain P (r.domain x))
    {χ : Region → ℤ} (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (y : H.Generator) :
    (H.leftFingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e)
        ((H.leftFingerMoveDomainTransport hP).twistedChainMap c) (H.leftFingerMoveGenerator hP y) =
      (H.leftFingerMoveDomainTransport hP).twistedRingHom (H.twistedHatDifferential r χ c y) :=
  (H.leftFingerMoveDomainTransport hP).twistedHatDifferential_twistedChainMap_apply
    (fun x => H.twistedHatCoefficient_leftFingerMove_of_mem_range_basepoint hP hr e hR x y) c

end Left

end HeegaardRegionSystem

end TauCeti
