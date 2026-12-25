/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator
public import TauCeti.LowDimTopology.Heegaard.Twisted.HandleSlide
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport.Cancellation
import TauCeti.LowDimTopology.Heegaard.HandleSlide.Invariance

/-!
# Handle slides through basepoint regions do not change the twisted homology

Slide the `α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c` along an arc through the
region `R = H.alphaLeft a` (`TauCeti.HeegaardRegionSystem.handleSlide`). The generators of the new
diagram are the old ones and those using a copy of a point of `α₂` on the new curve `α₁'`
(`TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator`). This file cancels the latter in the
twisted hat complex (`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) of the new diagram, and
shows that the twisted homology is unchanged when `R` contains a basepoint. Neither diagram has to
be nice: weak admissibility of the original diagram is enough.

**The new generators cancel.** Write `K` for the source family
(`TauCeti.HeegaardRegionSystem.handleSlideSourceGenerators`) and `L` for the target family
(`TauCeti.HeegaardRegionSystem.handleSlideTargetGenerators`). For a weakly admissible diagram a
rectangle made of strips along `α₂` is the only domain counted from a generator in `K` to its
partner in `L`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDomains_handleSlideSwapGenerator`), so their
twisted coefficient is a single monomial `t^P`, a unit of the group ring; the other counted domains
from `K` to `L` are triangular for a strict order. So the block of the twisted differential from `K`
to `L` is bijective, for any region `R`
(`WeaklyAdmissible.bijective_blockEliminationPivot_twisted_handleSlide`), and block Gaussian
elimination cancels `K` against `L`.

**What is left.** When `R` contains a basepoint, no domain is counted from an old generator to a
new one (`TauCeti.HeegaardRegionSystem.hatDomains_handleSlideGenerator_eq_empty`). So the old
generators span a subcomplex, which is the twisted complex of the original diagram
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential_handleSlide_twistedChainMap`), and the
cancellation does not correct the coefficients between them. Hence the inclusion of the old
generators induces an isomorphism of twisted homologies, semilinear along the identification of the
group rings of the periodic domains of the two diagrams
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideTwistedHomologyEquiv`). For a finger move
out of a basepoint region it is the other way round: no domain is counted from a generator of `K` to
an old one (`TauCeti.LowDimTopology.Heegaard.Twisted.FingerMove.Cancellation`).

The same holds for the handle slide over a curve oriented oppositely along the region of the slide
(`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`), whose generators and counted domains are those
of the handle slide of the diagram with `α₂` reversed
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.oppositeHandleSlideTwistedHomologyEquiv`).

The reference domains of the new diagram are assumed to extend those of the old one, as those of
`TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains` do. Any other choice gives an
isomorphic twisted homology by `TauCeti.HeegaardRegionSystem.twistedHatHomologyEquiv`. That the
twisted differential of the new diagram squares to zero is a hypothesis wherever homology is
formed, and the same for the original diagram is then a consequence.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideTwistedHomologyEquiv` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.oppositeHandleSlideTwistedHomologyEquiv`: the
  isomorphisms of twisted homologies for the two handle slides.

## Main results

* `WeaklyAdmissible.bijective_blockEliminationPivot_twisted_handleSlide` and
  `WeaklyAdmissible.bijective_blockEliminationPivot_twisted_oppositeHandleSlide`, in the namespace
  `TauCeti.HeegaardRegionSystem`: the pairs of new generators can be cancelled in the twisted hat
  complex.
* `TauCeti.HeegaardRegionSystem.twistedHatDifferential_handleSlide_twistedChainMap` and
  `TauCeti.HeegaardRegionSystem.twistedHatDifferential_oppositeHandleSlide_twistedChainMap`: when
  `R` contains a basepoint, the inclusion of the old generators is a chain map.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isTwistedCancellation_handleSlide` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isTwistedCancellation_oppositeHandleSlide`: when
  `R` contains a basepoint, cancelling the new generators leaves the twisted hat complex of the
  original diagram.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides), §7 (cancelling the new generators) and §9 (the twisted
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

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region] {a c : Point}
  {r : H.ReferenceDomains}

section Same

variable (h : H.IsHandleSlideArc a c) {r' : (H.handleSlide h).ReferenceDomains}

/-- **The pairs of new generators can be cancelled in the twisted hat complex.** When the original
diagram is weakly admissible, the block of the twisted hat differential of the diagram after a
handle slide, from the chains on the source family to the coefficients on the target family, is
bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_twisted_handleSlide
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) :
    Function.Bijective (((H.handleSlide h).twistedHatDifferential r'
      (Sum.elim χ 1)).blockEliminationPivot (handleSlideSourceGenerators h)
        (handleSlideTargetGenerators h)) := by
  obtain ⟨s, _, hs⟩ := hW.exists_isStrictOrder_handleSlideSourceGenerators h
  exact bijective_blockEliminationPivot_twistedHatDifferential (handleSlideSwapEquiv h)
    (hW.exists_hatDomains_handleSlideSwapEquiv_eq_singleton χ) (hs _)

/-- When `R` contains a basepoint, the twisted coefficients from old generators to new ones
vanish. -/
theorem twistedHatCoefficient_handleSlideGenerator_eq_zero
    (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (χ' : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) (x : H.Generator)
    {g : (H.handleSlide h).Generator} (hg : g ∉ Set.range (handleSlideGenerator h)) :
    (H.handleSlide h).twistedHatCoefficient r' χ' (handleSlideGenerator h x) g = 0 :=
  twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty
    (hatDomains_handleSlideGenerator_eq_empty hR χ' x hg)

variable (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
  (χ : Region → ℤ) (hR : H.alphaLeft a ∈ Set.range H.basepoint)

include hr hR in
/-- **The old generators span a subcomplex**, which is the twisted hat complex of the original
diagram, when `R` contains a basepoint: the inclusion of the old generators intertwines the twisted
hat differentials. -/
theorem twistedHatDifferential_handleSlide_twistedChainMap
    (ξ : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    (H.handleSlide h).twistedHatDifferential r' (Sum.elim χ 1)
        ((handleSlideDomainTransport h).twistedChainMap ξ) =
      (handleSlideDomainTransport h).twistedChainMap (H.twistedHatDifferential r χ ξ) :=
  (handleSlideDomainTransport h).twistedHatDifferential_twistedChainMap
    (by simpa only [handleSlideDomainTransport_generator] using
      twistedHatCoefficient_handleSlide_of_mem_range_basepoint h hr hR)
    (by simpa only [handleSlideDomainTransport_generator] using
      fun x _ hg => twistedHatCoefficient_handleSlideGenerator_eq_zero h hR _ x hg) ξ

/-- **Cancelling the new generators of a handle slide through a basepoint region leaves the twisted
hat complex of the original diagram.** The original diagram is weakly admissible, and the reference
domains of the new diagram at the old generators are the transports of the old ones. -/
theorem WeaklyAdmissible.isTwistedCancellation_handleSlide (hW : H.WeaklyAdmissible)
    (hr : ∀ x, r'.domain (handleSlideGenerator h x) = H.handleSlideDomain a c (r.domain x))
    (χ : Region → ℤ) (hR : H.alphaLeft a ∈ Set.range H.basepoint) :
    (handleSlideDomainTransport h).IsTwistedCancellation r χ r' (Sum.elim χ 1)
      (handleSlideSourceGenerators h) (handleSlideTargetGenerators h) where
  surjective_periodicDomainsHom := handleSlideDomainTransport_periodicDomainsHom_surjective h
  disjoint := disjoint_handleSlideSourceGenerators_handleSlideTargetGenerators h
  compl_union_eq_range := by
    rw [handleSlideDomainTransport_generator,
      compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators]
  bijective_pivot := hW.bijective_blockEliminationPivot_twisted_handleSlide h χ
  coefficient_eq_zero := .inr fun x _ hg => by
    rw [handleSlideDomainTransport_generator]
    exact twistedHatCoefficient_handleSlideGenerator_eq_zero h hR _ x
      (notMem_range_handleSlideGenerator_of_mem_handleSlideTargetGenerators hg)
  coefficient_generator x y := by
    rw [handleSlideDomainTransport_generator]
    exact twistedHatCoefficient_handleSlide_of_mem_range_basepoint h hr hR x y

variable (hW : H.WeaklyAdmissible)
  (hd' : (H.handleSlide h).twistedHatDifferential r' (Sum.elim χ 1) ∘ₗ
    (H.handleSlide h).twistedHatDifferential r' (Sum.elim χ 1) = 0)

/-- **A handle slide through a basepoint region does not change the twisted homology.** When the
original diagram is weakly admissible, the region through which the curve is slid contains a
basepoint, and the twisted hat differential of the new diagram squares to zero, the twisted
homologies of the two diagrams are isomorphic, semilinearly along the identification of the group
rings of their periodic domains. -/
noncomputable def WeaklyAdmissible.handleSlideTwistedHomologyEquiv :
    (H.twistedHatDifferential r χ).homology
        ((hW.isTwistedCancellation_handleSlide h hr χ hR).comp_self_eq_zero hd') ≃ₛₗ[
      ((handleSlideDomainTransport h).twistedRingEquiv
          (handleSlideDomainTransport_periodicDomainsHom_surjective h) :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative (H.handleSlide h).periodicDomains))]
      ((H.handleSlide h).twistedHatDifferential r' (Sum.elim χ 1)).homology hd' :=
  (hW.isTwistedCancellation_handleSlide h hr χ hR).twistedHomologyEquiv hd'

/-- The isomorphism of twisted homologies is induced by the inclusion of the old generators: it
sends the class of a cycle `z` of the original diagram to the class of the image of `z` in the new
diagram. -/
@[simp]
theorem WeaklyAdmissible.handleSlideTwistedHomologyEquiv_mk
    (z : LinearMap.ker (H.twistedHatDifferential r χ)) :
    hW.handleSlideTwistedHomologyEquiv h hr χ hR hd' (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(handleSlideDomainTransport h).twistedChainMap z, by
        rw [LinearMap.mem_ker, twistedHatDifferential_handleSlide_twistedChainMap h hr χ hR,
          LinearMap.mem_ker.mp z.property, map_zero]⟩ := by
  refine (hW.isTwistedCancellation_handleSlide h hr χ
    hR).twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap hd' (fun x _ hg => ?_) rfl
  rw [handleSlideDomainTransport_generator]
  exact twistedHatCoefficient_handleSlideGenerator_eq_zero h hR _ x
    (notMem_range_handleSlideGenerator_of_mem_handleSlideTargetGenerators hg)

end Same

/-! ### The handle slide over a curve oriented oppositely along the region of the slide -/

section Opposite

variable (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)
  {r' : (H.oppositeHandleSlide h).ReferenceDomains}

/-- **The pairs of new generators can be cancelled in the twisted hat complex** after a handle slide
over an oppositely oriented curve, when the original diagram is weakly admissible. The two families
of new generators are those of the handle slide of the diagram with `α₂` reversed. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_twisted_oppositeHandleSlide
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) :
    Function.Bijective (((H.oppositeHandleSlide h).twistedHatDifferential r'
      (Sum.elim χ 1)).blockEliminationPivot
        (H.oppositeHandleSlideGeneratorEquiv h '' handleSlideSourceGenerators h)
        (H.oppositeHandleSlideGeneratorEquiv h '' handleSlideTargetGenerators h)) := by
  have hW' := (H.weaklyAdmissible_reverseAlpha {H.alpha c}).mpr hW
  obtain ⟨s, _, hs⟩ := hW'.exists_isStrictOrder_handleSlideSourceGenerators h
  exact bijective_blockEliminationPivot_twistedHatDifferential_image
    (H.oppositeHandleSlideGeneratorEquiv h)
    (hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv h (Sum.elim χ 1))
    (handleSlideSwapEquiv h) (hW'.exists_hatDomains_handleSlideSwapEquiv_eq_singleton χ) (hs _)

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The old generators of the new diagram are the images of the old generators of the handle slide
of the diagram with `α₂` reversed. -/
private theorem range_oppositeHandleSlideGenerator :
    Set.range (H.oppositeHandleSlideGenerator h) =
      H.oppositeHandleSlideGeneratorEquiv h '' Set.range (handleSlideGenerator h) := by
  rw [← Set.range_comp,
    ← (H.reverseAlphaGeneratorEquiv {H.alpha c}).symm.surjective.range_comp
      (H.oppositeHandleSlideGenerator h)]
  exact congrArg _
    (funext fun x => (H.oppositeHandleSlideGeneratorEquiv_handleSlideGenerator h x).symm)

/-- When `R` contains a basepoint, the twisted coefficients from old generators to new ones vanish
after a handle slide over an oppositely oriented curve. -/
theorem twistedHatCoefficient_oppositeHandleSlideGenerator_eq_zero
    (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (x : H.Generator) {g : (H.oppositeHandleSlide h).Generator}
    (hg : g ∉ Set.range (H.oppositeHandleSlideGenerator h)) :
    (H.oppositeHandleSlide h).twistedHatCoefficient r' χ' (H.oppositeHandleSlideGenerator h x) g =
      0 := by
  obtain ⟨g, rfl⟩ := (H.oppositeHandleSlideGeneratorEquiv h).surjective g
  obtain ⟨x, rfl⟩ := (H.reverseAlphaGeneratorEquiv {H.alpha c}).symm.surjective x
  rw [range_oppositeHandleSlideGenerator,
    (H.oppositeHandleSlideGeneratorEquiv h).injective.mem_set_image] at hg
  rw [← oppositeHandleSlideGeneratorEquiv_handleSlideGenerator]
  refine twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty ?_
  rw [hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv]
  refine hatDomains_handleSlideGenerator_eq_empty ?_ χ' x hg
  rwa [reverseAlpha_alphaLeft_of_notMem h.alpha_notMem_singleton, reverseAlpha_basepoint]

variable (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
  (χ : Region → ℤ) (hR : H.alphaLeft a ∈ Set.range H.basepoint)

include hr hR in
/-- **The old generators span a subcomplex**, which is the twisted hat complex of the original
diagram, after a handle slide over an oppositely oriented curve through a region containing a
basepoint. -/
theorem twistedHatDifferential_oppositeHandleSlide_twistedChainMap
    (ξ : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    (H.oppositeHandleSlide h).twistedHatDifferential r' (Sum.elim χ 1)
        ((H.oppositeHandleSlideDomainTransport h).twistedChainMap ξ) =
      (H.oppositeHandleSlideDomainTransport h).twistedChainMap (H.twistedHatDifferential r χ ξ) :=
  (H.oppositeHandleSlideDomainTransport h).twistedHatDifferential_twistedChainMap
    (by simpa only [oppositeHandleSlideDomainTransport_generator] using
      twistedHatCoefficient_oppositeHandleSlide_of_mem_range_basepoint h hr hR)
    (by simpa only [oppositeHandleSlideDomainTransport_generator] using
      fun x _ hg => twistedHatCoefficient_oppositeHandleSlideGenerator_eq_zero h hR _ x hg) ξ

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- A generator of the target family of a handle slide over an oppositely oriented curve is not an
old one. -/
private theorem notMem_range_oppositeHandleSlideGenerator {g : (H.oppositeHandleSlide h).Generator}
    (hg : g ∈ H.oppositeHandleSlideGeneratorEquiv h '' handleSlideTargetGenerators h) :
    g ∉ Set.range (H.oppositeHandleSlideGenerator h) := by
  obtain ⟨g, hg, rfl⟩ := hg
  rw [range_oppositeHandleSlideGenerator,
    (H.oppositeHandleSlideGeneratorEquiv h).injective.mem_set_image]
  exact notMem_range_handleSlideGenerator_of_mem_handleSlideTargetGenerators hg

/-- **Cancelling the new generators of a handle slide over an oppositely oriented curve, through a
basepoint region, leaves the twisted hat complex of the original diagram.** -/
theorem WeaklyAdmissible.isTwistedCancellation_oppositeHandleSlide (hW : H.WeaklyAdmissible)
    (hr : ∀ x, r'.domain (H.oppositeHandleSlideGenerator h x) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (r.domain x))
    (χ : Region → ℤ) (hR : H.alphaLeft a ∈ Set.range H.basepoint) :
    (H.oppositeHandleSlideDomainTransport h).IsTwistedCancellation r χ r' (Sum.elim χ 1)
      (H.oppositeHandleSlideGeneratorEquiv h '' handleSlideSourceGenerators h)
      (H.oppositeHandleSlideGeneratorEquiv h '' handleSlideTargetGenerators h) where
  surjective_periodicDomainsHom :=
    oppositeHandleSlideDomainTransport_periodicDomainsHom_surjective h
  disjoint := (Set.disjoint_image_iff (H.oppositeHandleSlideGeneratorEquiv h).injective).mpr
    (disjoint_handleSlideSourceGenerators_handleSlideTargetGenerators h)
  compl_union_eq_range := by
    rw [oppositeHandleSlideDomainTransport_generator, ← Set.image_union,
      ← Set.image_compl_eq (H.oppositeHandleSlideGeneratorEquiv h).bijective,
      compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators,
      range_oppositeHandleSlideGenerator]
  bijective_pivot := hW.bijective_blockEliminationPivot_twisted_oppositeHandleSlide h χ
  coefficient_eq_zero := .inr fun x _ hg => by
    rw [oppositeHandleSlideDomainTransport_generator]
    exact twistedHatCoefficient_oppositeHandleSlideGenerator_eq_zero h hR _ x
      (notMem_range_oppositeHandleSlideGenerator h hg)
  coefficient_generator x y := by
    rw [oppositeHandleSlideDomainTransport_generator]
    exact twistedHatCoefficient_oppositeHandleSlide_of_mem_range_basepoint h hr hR x y

variable (hW : H.WeaklyAdmissible)
  (hd' : (H.oppositeHandleSlide h).twistedHatDifferential r' (Sum.elim χ 1) ∘ₗ
    (H.oppositeHandleSlide h).twistedHatDifferential r' (Sum.elim χ 1) = 0)

/-- **A handle slide over an oppositely oriented curve, through a basepoint region, does not change
the twisted homology.** The hypotheses are those of
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideTwistedHomologyEquiv`. -/
noncomputable def WeaklyAdmissible.oppositeHandleSlideTwistedHomologyEquiv :
    (H.twistedHatDifferential r χ).homology
        ((hW.isTwistedCancellation_oppositeHandleSlide h hr χ hR).comp_self_eq_zero hd') ≃ₛₗ[
      ((H.oppositeHandleSlideDomainTransport h).twistedRingEquiv
          (oppositeHandleSlideDomainTransport_periodicDomainsHom_surjective h) :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative (H.oppositeHandleSlide h).periodicDomains))]
      ((H.oppositeHandleSlide h).twistedHatDifferential r' (Sum.elim χ 1)).homology hd' :=
  (hW.isTwistedCancellation_oppositeHandleSlide h hr χ hR).twistedHomologyEquiv hd'

/-- The isomorphism of twisted homologies is induced by the inclusion of the old generators: it
sends the class of a cycle `z` of the original diagram to the class of the image of `z` in the new
diagram. -/
@[simp]
theorem WeaklyAdmissible.oppositeHandleSlideTwistedHomologyEquiv_mk
    (z : LinearMap.ker (H.twistedHatDifferential r χ)) :
    hW.oppositeHandleSlideTwistedHomologyEquiv h hr χ hR hd' (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(H.oppositeHandleSlideDomainTransport h).twistedChainMap z, by
        rw [LinearMap.mem_ker,
          twistedHatDifferential_oppositeHandleSlide_twistedChainMap h hr χ hR,
          LinearMap.mem_ker.mp z.property, map_zero]⟩ := by
  refine (hW.isTwistedCancellation_oppositeHandleSlide h hr χ
    hR).twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap hd' (fun x _ hg => ?_) rfl
  rw [oppositeHandleSlideDomainTransport_generator]
  exact twistedHatCoefficient_oppositeHandleSlideGenerator_eq_zero h hR _ x
    (notMem_range_oppositeHandleSlideGenerator h hg)

end Opposite

end HeegaardRegionSystem

end TauCeti
