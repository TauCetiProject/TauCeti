/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Tip
public import TauCeti.LowDimTopology.Heegaard.Twisted.FingerMove
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport.Cancellation
import TauCeti.LowDimTopology.Heegaard.FingerMove.Cancellation

/-!
# Finger moves out of basepoint regions do not change the twisted homology

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) pushes a finger of an `α`-arc through the
region `R` to its left and across a `β`-arc. The generators of the new diagram are the old ones and
those using one of the two new points `Sum.inr 0` and `Sum.inr 1`
(`TauCeti.LowDimTopology.Heegaard.FingerMove.Tip`). This file cancels the new generators in the
twisted hat complex (`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) of the new diagram, and
shows that the twisted homology is unchanged when `R` contains a basepoint. Neither diagram has to
be nice: weak admissibility of the original diagram is enough.

**The new generators cancel.** Write `K` for the generators using `Sum.inr 1` and `L` for those
using `Sum.inr 0`. For a weakly admissible diagram the tip of the finger is the only domain counted
from a generator in `K` to its partner in `L`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDomains_fingerMoveTipGenerator_one_zero`), so
their twisted coefficient is a single monomial `t^P`, a unit of the group ring; the other counted
domains from `K` to `L` are triangular for a strict order
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_isStrictOrder_fingerMoveTipGenerators`). So
the block of the twisted differential from `K` to `L` is bijective, for any region `R`
(`WeaklyAdmissible.bijective_blockEliminationPivot_twisted_fingerMove`), and block Gaussian
elimination cancels `K` against `L`.

**What is left.** The finger cuts a piece `Sum.inr 0` off `R`. The multiplicity of a domain on this
piece is its multiplicity on `R` plus the number of new points used by its final generator, minus
the number of those used by its initial generator
(`TauCeti.HeegaardRegionSystem.apply_inr_zero_eq_of_isDomainBetween_fingerMove`). When `R` contains
a basepoint, a domain avoiding the basepoints from a new generator to an old one therefore has
multiplicity `-1` there, so it is not counted
(`HeegaardRegionSystem.hatDomains_fingerMoveGenerator_eq_empty_of_mem_fingerMoveTipGenerators`).
Hence the cancellation does not correct the coefficients between old generators, which are the
images of the old ones
(`TauCeti.HeegaardRegionSystem.twistedHatCoefficient_fingerMove_of_mem_range_basepoint`), and the
twisted homologies of the two diagrams are isomorphic, semilinearly along the identification of the
group rings of their periodic domains
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTwistedHomologyEquiv`).

The same holds for the finger move across a `β`-arc having the finger on its left
(`TauCeti.HeegaardRegionSystem.leftFingerMove`), whose generators and counted domains are those of
the finger move of the diagram with the `β`-curves reversed
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.leftFingerMoveTwistedHomologyEquiv`).

The reference domains of the new diagram are assumed to extend those of the old one, as those of
`TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains` do. Any other choice gives an
isomorphic twisted homology by `TauCeti.HeegaardRegionSystem.twistedHatHomologyEquiv`. That the
twisted differential of the new diagram squares to zero is a hypothesis wherever homology is
formed, and the same for the original diagram is then a consequence.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTwistedHomologyEquiv` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.leftFingerMoveTwistedHomologyEquiv`: the
  isomorphisms of twisted homologies for the two finger moves.

## Main results

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_twisted_fingerMove`
  and its counterpart for `leftFingerMove`: the pairs of new generators can be cancelled in the
  twisted hat complex.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isTwistedCancellation_fingerMove` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isTwistedCancellation_leftFingerMove`: when `R`
  contains a basepoint, cancelling them leaves the twisted hat complex of the original diagram.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.3 (nice isotopies), §7.1–7.2 (cancelling the new generators) and §9 (the twisted
  complex in Theorem 9.4).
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

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region]
  {P : FingerPath Point} {r : H.ReferenceDomains}

section Right

variable (hP : H.IsFingerPath P) {r' : (H.fingerMove hP).ReferenceDomains}

/-- **The pairs of new generators can be cancelled in the twisted hat complex.** When the original
diagram is weakly admissible, the block of the twisted hat differential of the diagram after a
finger move, from the chains on the generators using the second new point to the coefficients on
those using the first, is bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_twisted_fingerMove
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (e : ℤ) :
    Function.Bijective (((H.fingerMove hP).twistedHatDifferential r'
      (H.fingerMoveEuler P χ e)).blockEliminationPivot (H.fingerMoveTipGenerators hP 1)
        (H.fingerMoveTipGenerators hP 0)) := by
  obtain ⟨s, _, hs⟩ := hW.exists_isStrictOrder_fingerMoveTipGenerators hP
  exact bijective_blockEliminationPivot_twistedHatDifferential (H.fingerMoveTipEquiv hP 1 0)
    (fun g => ⟨_, hW.hatDomains_fingerMoveTipEquiv χ e g⟩) (hs _)

/-- When `R` contains a basepoint, the twisted coefficients from the generators using the second new
point to the old generators vanish. -/
private theorem twistedHatCoefficient_fingerMoveGenerator_eq_zero (χ : Region → ℤ) (e : ℤ)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) {g : (H.fingerMove hP).Generator}
    (hg : g ∈ H.fingerMoveTipGenerators hP 1) (y : H.Generator) :
    (H.fingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e) g
      (H.fingerMoveGenerator hP y) = 0 :=
  twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty
    (hatDomains_fingerMoveGenerator_eq_empty_of_mem_fingerMoveTipGenerators hR _ hg y)

/-- **Cancelling the new generators of a finger move out of a basepoint region leaves the twisted
hat complex of the original diagram.** The original diagram is weakly admissible, and the reference
domains of the new diagram at the old generators are the transports of the old ones. -/
theorem WeaklyAdmissible.isTwistedCancellation_fingerMove (hW : H.WeaklyAdmissible)
    (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
    (χ : Region → ℤ) (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) :
    (H.fingerMoveDomainTransport hP).IsTwistedCancellation r χ r' (H.fingerMoveEuler P χ e)
      (H.fingerMoveTipGenerators hP 1) (H.fingerMoveTipGenerators hP 0) where
  surjective_periodicDomainsHom := fingerMoveDomainTransport_periodicDomainsHom_surjective hP
  disjoint := disjoint_fingerMoveTipGenerators (by decide)
  compl_union_eq_range := by
    rw [fingerMoveDomainTransport_generator, compl_union_fingerMoveTipGenerators]
  bijective_pivot := hW.bijective_blockEliminationPivot_twisted_fingerMove hP χ e
  coefficient_eq_zero_or_coefficient_eq_zero := .inl fun _ hg y => by
    rw [fingerMoveDomainTransport_generator]
    exact twistedHatCoefficient_fingerMoveGenerator_eq_zero hP χ e hR hg y
  coefficient_generator x y := by
    rw [fingerMoveDomainTransport_generator]
    exact twistedHatCoefficient_fingerMove_of_mem_range_basepoint hP hr e hR x y

variable (hW : H.WeaklyAdmissible)
  (hr : ∀ x, r'.domain (H.fingerMoveGenerator hP x) = H.fingerMoveDomain P (r.domain x))
  (χ : Region → ℤ) (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
  (hd' : (H.fingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e) ∘ₗ
    (H.fingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e) = 0)

/-- **A finger move out of a basepoint region does not change the twisted homology.** When the
original diagram is weakly admissible, the region into which the finger leaves the `α`-curve
contains a basepoint, and the twisted hat differential of the new diagram squares to zero, the
twisted homologies of the two diagrams are isomorphic, semilinearly along the identification of the
group rings of their periodic domains. -/
noncomputable def WeaklyAdmissible.fingerMoveTwistedHomologyEquiv :
    (H.twistedHatDifferential r χ).homology
        ((hW.isTwistedCancellation_fingerMove hP hr χ e hR).comp_self_eq_zero hd') ≃ₛₗ[
      ((H.fingerMoveDomainTransport hP).twistedRingEquiv
          (fingerMoveDomainTransport_periodicDomainsHom_surjective hP) :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative (H.fingerMove hP).periodicDomains))]
      ((H.fingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e)).homology hd' :=
  (hW.isTwistedCancellation_fingerMove hP hr χ e hR).twistedHomologyEquiv hd'

/-- The isomorphism of twisted homologies sends the class of a cycle `c` of the original diagram to
the class of any cycle `z` of the new diagram whose coefficient at each old generator is the image
of that of `c`. -/
theorem WeaklyAdmissible.fingerMoveTwistedHomologyEquiv_mk_eq_mk
    {c : LinearMap.ker (H.twistedHatDifferential r χ)}
    {z : LinearMap.ker ((H.fingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e))}
    (hcz : ∀ x, (z : (H.fingerMove hP).Generator →₀ _) (H.fingerMoveGenerator hP x) =
      (H.fingerMoveDomainTransport hP).twistedRingHom ((c : H.Generator →₀ _) x)) :
    hW.fingerMoveTwistedHomologyEquiv hP hr χ e hR hd' (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk z :=
  (hW.isTwistedCancellation_fingerMove hP hr χ e hR).twistedHomologyEquiv_mk_eq_mk hd'
    (by simpa only [fingerMoveDomainTransport_generator] using
      fun _ => twistedHatCoefficient_fingerMoveGenerator_eq_zero hP χ e hR)
    (by simpa only [fingerMoveDomainTransport_generator] using hcz)

end Right

/-! ### The finger move across a `β`-arc having the finger on its left -/

section Left

variable (hP : H.reverseBeta.IsFingerPath P) {r' : (H.leftFingerMove hP).ReferenceDomains}

/-- **The pairs of new generators can be cancelled in the twisted hat complex** after a finger move
across a `β`-arc having the finger on its left, when the original diagram is weakly admissible. The
generators using a given new point are those of the finger move of the diagram with the `β`-curves
reversed. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_twisted_leftFingerMove
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (e : ℤ) :
    Function.Bijective (((H.leftFingerMove hP).twistedHatDifferential r'
      (H.fingerMoveEuler P χ e)).blockEliminationPivot
        (H.leftFingerMoveGeneratorEquiv hP '' H.reverseBeta.fingerMoveTipGenerators hP 1)
        (H.leftFingerMoveGeneratorEquiv hP '' H.reverseBeta.fingerMoveTipGenerators hP 0)) := by
  have hW' := (weaklyAdmissible_reverseBeta H).mpr hW
  obtain ⟨s, _, hs⟩ := hW'.exists_isStrictOrder_fingerMoveTipGenerators hP
  refine bijective_blockEliminationPivot_twistedHatDifferential_image
    (H.leftFingerMoveGeneratorEquiv hP)
    (hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv hP (H.fingerMoveEuler P χ e))
    (H.reverseBeta.fingerMoveTipEquiv hP 1 0) (fun g => ⟨Pi.single (Sum.inr 1) 1, ?_⟩) (hs _)
  rw [← fingerMoveEuler_reverseBeta]
  exact hW'.hatDomains_fingerMoveTipEquiv χ e g

/-- When `R` contains a basepoint, the twisted coefficients from the generators using the second new
point to the old generators vanish. -/
private theorem twistedHatCoefficient_leftFingerMoveGenerator_eq_zero (χ : Region → ℤ) (e : ℤ)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) {g : (H.leftFingerMove hP).Generator}
    (hg : g ∈ H.leftFingerMoveGeneratorEquiv hP '' H.reverseBeta.fingerMoveTipGenerators hP 1)
    (y : H.Generator) :
    (H.leftFingerMove hP).twistedHatCoefficient r' (H.fingerMoveEuler P χ e) g
      (H.leftFingerMoveGenerator hP y) = 0 := by
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨y, rfl⟩ := H.reverseBetaGeneratorEquiv.symm.surjective y
  rw [← leftFingerMoveGeneratorEquiv_fingerMoveGenerator]
  refine twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty ?_
  exact (hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv hP _ g _).trans
    (hatDomains_fingerMoveGenerator_eq_empty_of_mem_fingerMoveTipGenerators (H := H.reverseBeta)
      (by simpa using hR) _ hg _)

/-- **Cancelling the new generators of a finger move across a `β`-arc having the finger on its left,
out of a basepoint region, leaves the twisted hat complex of the original diagram.** -/
theorem WeaklyAdmissible.isTwistedCancellation_leftFingerMove (hW : H.WeaklyAdmissible)
    (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
      H.reverseBeta.fingerMoveDomain P (r.domain x))
    (χ : Region → ℤ) (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) :
    (H.leftFingerMoveDomainTransport hP).IsTwistedCancellation r χ r' (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGeneratorEquiv hP '' H.reverseBeta.fingerMoveTipGenerators hP 1)
      (H.leftFingerMoveGeneratorEquiv hP '' H.reverseBeta.fingerMoveTipGenerators hP 0) where
  surjective_periodicDomainsHom := leftFingerMoveDomainTransport_periodicDomainsHom_surjective hP
  disjoint := (Set.disjoint_image_iff (H.leftFingerMoveGeneratorEquiv hP).injective).mpr
    (disjoint_fingerMoveTipGenerators (by decide))
  compl_union_eq_range := by
    rw [leftFingerMoveDomainTransport_generator, ← Set.image_union,
      ← Set.image_compl_eq (H.leftFingerMoveGeneratorEquiv hP).bijective,
      compl_union_fingerMoveTipGenerators, ← Set.range_comp,
      ← H.reverseBetaGeneratorEquiv.symm.surjective.range_comp (H.leftFingerMoveGenerator hP)]
    exact congrArg _ (funext (H.leftFingerMoveGeneratorEquiv_fingerMoveGenerator hP))
  bijective_pivot := hW.bijective_blockEliminationPivot_twisted_leftFingerMove hP χ e
  coefficient_eq_zero_or_coefficient_eq_zero := .inl fun _ hg y => by
    rw [leftFingerMoveDomainTransport_generator]
    exact twistedHatCoefficient_leftFingerMoveGenerator_eq_zero hP χ e hR hg y
  coefficient_generator x y := by
    rw [leftFingerMoveDomainTransport_generator]
    exact twistedHatCoefficient_leftFingerMove_of_mem_range_basepoint hP hr e hR x y

variable (hW : H.WeaklyAdmissible)
  (hr : ∀ x, r'.domain (H.leftFingerMoveGenerator hP x) =
    H.reverseBeta.fingerMoveDomain P (r.domain x))
  (χ : Region → ℤ) (e : ℤ) (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint)
  (hd' : (H.leftFingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e) ∘ₗ
    (H.leftFingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e) = 0)

/-- **A finger move across a `β`-arc having the finger on its left, out of a basepoint region, does
not change the twisted homology.** The hypotheses are those of
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTwistedHomologyEquiv`. -/
noncomputable def WeaklyAdmissible.leftFingerMoveTwistedHomologyEquiv :
    (H.twistedHatDifferential r χ).homology
        ((hW.isTwistedCancellation_leftFingerMove hP hr χ e hR).comp_self_eq_zero hd') ≃ₛₗ[
      ((H.leftFingerMoveDomainTransport hP).twistedRingEquiv
          (leftFingerMoveDomainTransport_periodicDomainsHom_surjective hP) :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative (H.leftFingerMove hP).periodicDomains))]
      ((H.leftFingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e)).homology hd' :=
  (hW.isTwistedCancellation_leftFingerMove hP hr χ e hR).twistedHomologyEquiv hd'

/-- The isomorphism of twisted homologies sends the class of a cycle `c` of the original diagram to
the class of any cycle `z` of the new diagram whose coefficient at each old generator is the image
of that of `c`. -/
theorem WeaklyAdmissible.leftFingerMoveTwistedHomologyEquiv_mk_eq_mk
    {c : LinearMap.ker (H.twistedHatDifferential r χ)}
    {z : LinearMap.ker ((H.leftFingerMove hP).twistedHatDifferential r' (H.fingerMoveEuler P χ e))}
    (hcz : ∀ x, (z : (H.leftFingerMove hP).Generator →₀ _) (H.leftFingerMoveGenerator hP x) =
      (H.leftFingerMoveDomainTransport hP).twistedRingHom ((c : H.Generator →₀ _) x)) :
    hW.leftFingerMoveTwistedHomologyEquiv hP hr χ e hR hd' (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk z :=
  (hW.isTwistedCancellation_leftFingerMove hP hr χ e hR).twistedHomologyEquiv_mk_eq_mk hd'
    (by simpa only [leftFingerMoveDomainTransport_generator] using
      fun _ => twistedHatCoefficient_leftFingerMoveGenerator_eq_zero hP χ e hR)
    (by simpa only [leftFingerMoveDomainTransport_generator] using hcz)

end Left

end HeegaardRegionSystem

end TauCeti
