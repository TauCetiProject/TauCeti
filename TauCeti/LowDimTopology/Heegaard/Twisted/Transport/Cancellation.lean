/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport
import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# Cancelling the new generators in the twisted hat complex after a move

A move of Heegaard diagrams that carries the domains of a diagram `H` to those of a diagram `H'`
(`TauCeti.HeegaardRegionSystem.DomainTransport`), such as a finger move, makes the generators of
`H` generators of `H'`, among new ones. This file compares the twisted hat complexes
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) of the two diagrams when the new
generators cancel against each other.

**Unitriangular pivots.** Let `K` and `L` be sets of generators of a diagram in bijection by `J`.
Suppose that exactly one domain is counted from each `k` in `K` to `J k`, and that, for some strict
order on `K`, domains are counted from `k` to `J k'` with `k' ≠ k` only if `k` precedes `k'`. The
twisted coefficient from `k` to `J k` is then a single monomial `t^P`, a unit of the group ring, so
the block of the twisted hat differential from the chains on `K` to the coefficients on `L` is
bijective
(`TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential`), and block
Gaussian elimination (`LinearMap.blockEliminationContraction`) cancels `K` against `L`.

**Cancelling transports.** Let `T` be a transport of domains from `H` to `H'` under which every
periodic domain of `H'` is transported from `H`, so that the group rings of the periodic domains
are identified (`TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingEquiv`). Suppose that the
generators of `H'` outside `K ∪ L` are the old ones, that the block of the twisted differential
from `K` to `L` is bijective, that its coefficients from `K` to old generators vanish, and that its
coefficients between old generators are the images of those of `H`
(`TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation`). As no coefficient leads
from `K` to an old generator, the elimination does not correct the coefficients between old
generators, and what is left after it is the twisted complex of `H`. So the twisted homologies of
the two diagrams are isomorphic, semilinearly along the identification of the group rings
(`TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.twistedHomologyEquiv`). The
isomorphism matches the class of a cycle `c` of `H` with the class of any cycle of `H'` whose
coefficients at the old generators are the images of those of `c`
(`IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingEquiv`: the identification of the group
  rings of the periodic domains.
* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation`: the new generators cancel
  in the twisted hat complex, without correcting the coefficients between old generators.
* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.twistedHomologyEquiv`: the
  resulting isomorphism of twisted homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential`: a
  unitriangular block of the twisted hat differential is bijective.
* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.comp_self_eq_zero`: the
  twisted hat differential of `H` squares to zero when that of `H'` does.
* `IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk`, in the namespace
  `TauCeti.HeegaardRegionSystem.DomainTransport`: the isomorphism on classes.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3–7.5 and Proposition 7.6: cancelling a unitriangular block) and §9 (the twisted
  complex in Theorem 9.4).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §8 (Floer homology with twisted
  coefficients).
-/

public section

open MonoidAlgebra Function

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w u' v'

variable {n n' : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {Point' : Type u'} {Region' : Type v'}

variable {H : HeegaardRegionSystem n Point Region Basepoint}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint}

section Pivot

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {r : H.ReferenceDomains}
  {χ : Region → ℤ}

/-- When exactly one domain is counted between two generators, the twisted coefficient between
them, a monomial, is a unit of the group ring. -/
theorem isUnit_twistedHatCoefficient_of_hatDomains_eq_singleton {x y : H.Generator}
    {D : Region → ℤ} (h : H.hatDomains χ x y = {D}) :
    IsUnit (H.twistedHatCoefficient r χ x y) := by
  rw [twistedHatCoefficient_of_hatDomains_eq_singleton h]
  exact isUnit_single (Group.isUnit _) isUnit_one

/-- **A unitriangular block of the twisted hat differential is bijective.** Let `K` and `L` be sets
of generators in bijection by `J`, and `s` a strict order on `K`. If exactly one domain is counted
from `k` to `J k` for every `k`, and domains are counted from `k` to `J k'` with `k ≠ k'` only if
`s k k'`, then the block of the twisted hat differential from the chains on `K` to the
coefficients on `L` is bijective. -/
theorem bijective_blockEliminationPivot_twistedHatDifferential {K L : Set H.Generator}
    (J : K ≃ L) {s : K → K → Prop} [IsStrictOrder K s]
    (hJ : ∀ k : K, ∃ D, H.hatDomains χ k (J k) = {D})
    (hs : ∀ k k' : K, k ≠ k' → (H.hatDomains χ k (J k')).Nonempty → s k k') :
    Bijective ((H.twistedHatDifferential r χ).blockEliminationPivot K L) := by
  refine LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt (r := s) J (fun k => ?_)
    (fun k k' hkk' h => hs k k' hkk' ?_)
  · obtain ⟨D, hD⟩ := hJ k
    rw [twistedHatDifferential_single_apply, one_mul]
    exact isUnit_twistedHatCoefficient_of_hatDomains_eq_singleton hD
  · rw [twistedHatDifferential_single_apply, one_mul] at h
    exact Set.ne_empty_iff_nonempty.mp
      (mt twistedHatCoefficient_eq_zero_of_hatDomains_eq_empty h)

end Pivot

namespace DomainTransport

variable (T : H.DomainTransport H')

section Ring

/-- When every periodic domain of the new diagram is the transport of one of the old diagram, the
transport identifies the group rings of the periodic domains, sending each monomial `t^P` to
`t^{T(P)}`. -/
noncomputable def twistedRingEquiv (hT : Surjective T.periodicDomainsHom) :
    MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) ≃+*
      MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) :=
  RingEquiv.ofBijective T.twistedRingHom (T.twistedRingHom_bijective hT)

variable {T} (hT : Surjective T.periodicDomainsHom)

/-- The identification of the group rings is the map induced by the transport. -/
@[simp]
theorem twistedRingEquiv_apply (a : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    T.twistedRingEquiv hT a = T.twistedRingHom a :=
  (rfl)

/-- The identification of the group rings and its inverse form a pair of inverse ring maps, so that
the twisted complexes can be compared by semilinear equivalences along it. -/
instance :
    RingHomInvPair
      (T.twistedRingEquiv hT :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains))
      ((T.twistedRingEquiv hT).symm :
        MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :=
  .of_ringEquiv _

/-- The inverse of the identification of the group rings and the identification form a pair of
inverse ring maps. -/
instance :
    RingHomInvPair
      ((T.twistedRingEquiv hT).symm :
        MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
      (T.twistedRingEquiv hT :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains)) :=
  .of_ringEquiv_symm _

end Ring

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Point']
  [DecidableEq Region'] [Fintype Region']

/-- **The new generators cancel in the twisted hat complex.** For a transport `T` of domains from
`H` to `H'` and sets `K` and `L` of generators of `H'`: every periodic domain of `H'` is
transported from `H`, the generators outside `K ∪ L` are the old ones, the block of the twisted hat
differential of `H'` from `K` to `L` is bijective, no coefficient leads from `K` to an old
generator, and the coefficients between old generators are the images of those of `H`. -/
structure IsTwistedCancellation (r : H.ReferenceDomains) (χ : Region → ℤ)
    (r' : H'.ReferenceDomains) (χ' : Region' → ℤ) (K L : Set H'.Generator) : Prop where
  /-- Every periodic domain of the new diagram is the transport of one of the old diagram. -/
  surjective_periodicDomainsHom : Surjective T.periodicDomainsHom
  /-- The two sets of new generators are disjoint. -/
  disjoint : Disjoint K L
  /-- The generators outside the two sets are the old ones. -/
  compl_union_eq_range : (K ∪ L)ᶜ = Set.range T.generator
  /-- The block of the twisted differential from `K` to `L` is bijective. -/
  bijective_pivot :
    Bijective ((H'.twistedHatDifferential r' χ').blockEliminationPivot K L)
  /-- The twisted coefficients from `K` to old generators vanish. -/
  coefficient_eq_zero {g : H'.Generator} (hg : g ∈ K) (y : H.Generator) :
    H'.twistedHatCoefficient r' χ' g (T.generator y) = 0
  /-- The twisted coefficients between old generators are the images of the old ones. -/
  coefficient_generator (x y : H.Generator) :
    H'.twistedHatCoefficient r' χ' (T.generator x) (T.generator y) =
      T.twistedRingHom (H.twistedHatCoefficient r χ x y)

namespace IsTwistedCancellation

variable {T} {r : H.ReferenceDomains} {χ : Region → ℤ} {r' : H'.ReferenceDomains}
  {χ' : Region' → ℤ} {K L : Set H'.Generator} (h : T.IsTwistedCancellation r χ r' χ' K L)

/-- The old generators, as the generators of the new diagram outside `K ∪ L`. -/
private noncomputable def generatorEquiv : H.Generator ≃ ((K ∪ L)ᶜ : Set H'.Generator) :=
  (Equiv.ofInjective _ T.generator.injective).trans (Set.equivOfEq h.compl_union_eq_range.symm)

private theorem coe_generatorEquiv (x : H.Generator) :
    (h.generatorEquiv x : H'.Generator) = T.generator x := by
  simp [generatorEquiv]

/-- The twisted chains of the old diagram, as the chains of the new diagram on the generators
outside `K ∪ L`, semilinearly along the identification of the group rings. -/
private noncomputable def chainEquiv :
    (H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) ≃ₛₗ[
      (T.twistedRingEquiv h.surjective_periodicDomainsHom :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains))]
      ((K ∪ L)ᶜ : Set H'.Generator) →₀
        MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) :=
  (Finsupp.mapRange.linearEquiv
    (T.twistedRingEquiv h.surjective_periodicDomainsHom).toSemilinearEquiv).trans
    (Finsupp.domLCongr h.generatorEquiv)

private theorem chainEquiv_single (x : H.Generator)
    (a : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    h.chainEquiv (Finsupp.single x a) =
      Finsupp.single (h.generatorEquiv x) (T.twistedRingHom a) := by
  simp [chainEquiv, Finsupp.domLCongr_apply]

private theorem chainEquiv_apply
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (x : H.Generator) :
    h.chainEquiv c (h.generatorEquiv x) = T.twistedRingHom (c x) := by
  simp [chainEquiv, Finsupp.domLCongr_apply]

include h in
private theorem coefficient_eq_zero_of_mem_compl (g : H'.Generator) (hg : g ∈ K)
    (g' : H'.Generator) (hg' : g' ∈ (K ∪ L)ᶜ) :
    H'.twistedHatDifferential r' χ' (Finsupp.single g 1) g' = 0 := by
  obtain ⟨y, rfl⟩ := h.compl_union_eq_range.le hg'
  rw [twistedHatDifferential_single_apply, h.coefficient_eq_zero hg, mul_zero]

/-- After the cancellation, the reduced differential is the twisted hat differential of the old
diagram. -/
private theorem chainEquiv_comp_twistedHatDifferential :
    h.chainEquiv.toLinearMap ∘ₛₗ H.twistedHatDifferential r χ =
      LinearMap.blockElimination h.bijective_pivot ∘ₛₗ h.chainEquiv.toLinearMap := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := h.generatorEquiv.surjective g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, chainEquiv_apply,
    chainEquiv_single, twistedHatDifferential_single_apply, map_mul]
  rw [LinearMap.blockElimination_apply_of_forall_eq_zero _ h.coefficient_eq_zero_of_mem_compl,
    Finsupp.mapDomain_single, twistedHatDifferential_single_apply, coe_generatorEquiv,
    coe_generatorEquiv, h.coefficient_generator]

variable (hd' : H'.twistedHatDifferential r' χ' ∘ₗ H'.twistedHatDifferential r' χ' = 0)

include h hd' in
/-- The twisted hat differential of the old diagram squares to zero when that of the new diagram
does. -/
theorem comp_self_eq_zero : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0 :=
  (h.chainEquiv.comp_self_eq_zero_iff_of_comp_eq h.chainEquiv_comp_twistedHatDifferential).mp
    (LinearMap.blockElimination_comp_self h.bijective_pivot hd' h.disjoint)

/-- **The twisted homology is unchanged when the new generators cancel.** The twisted homology of
the old diagram is isomorphic to that of the new diagram, semilinearly along the identification of
the group rings of the periodic domains. It is described on classes
by `twistedHomologyEquiv_mk_eq_mk`. -/
noncomputable def twistedHomologyEquiv :
    (H.twistedHatDifferential r χ).homology (h.comp_self_eq_zero hd') ≃ₛₗ[
      (T.twistedRingEquiv h.surjective_periodicDomainsHom :
        MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
          MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains))]
      (H'.twistedHatDifferential r' χ').homology hd' :=
  (h.chainEquiv.homologyEquiv _ (LinearMap.blockElimination_comp_self _ hd' h.disjoint)
    h.chainEquiv_comp_twistedHatDifferential).trans
    ((LinearMap.blockEliminationContraction _ K L h.bijective_pivot hd'
      h.disjoint).toLinearContraction.homologyEquiv hd')

/-- **The isomorphism on classes.** The class of a cycle `c` of the old diagram goes to the class of
any cycle `z` of the new diagram whose coefficient at each old generator is the image of that of
`c`. -/
theorem twistedHomologyEquiv_mk_eq_mk {c : LinearMap.ker (H.twistedHatDifferential r χ)}
    {z : LinearMap.ker (H'.twistedHatDifferential r' χ')}
    (hcz : ∀ x, (z : H'.Generator →₀ _) (T.generator x) =
      T.twistedRingHom ((c : H.Generator →₀ _) x)) :
    h.twistedHomologyEquiv hd' (Submodule.Quotient.mk c) = Submodule.Quotient.mk z := by
  rw [twistedHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk,
    ← LinearEquiv.eq_symm_apply, LinearContraction.homologyEquiv_symm_mk]
  refine congrArg _ (Subtype.ext ?_)
  dsimp only
  rw [LinearMap.blockEliminationContraction_proj_apply_of_forall_eq_zero _ _ _
    h.coefficient_eq_zero_of_mem_compl]
  ext g : 1
  obtain ⟨x, rfl⟩ := h.generatorEquiv.surjective g
  rw [chainEquiv_apply, Finsupp.subtypeDomain_apply, coe_generatorEquiv, hcz]

end IsTwistedCancellation

end DomainTransport

end HeegaardRegionSystem

end TauCeti
