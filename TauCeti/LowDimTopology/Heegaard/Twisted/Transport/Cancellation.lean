/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.Twisted.Transport

/-!
# Cancelling the new generators in the twisted hat complex after a move

A move of Heegaard diagrams that carries the domains of a diagram `H` to those of a diagram `H'`
(`TauCeti.HeegaardRegionSystem.DomainTransport`), such as a finger move or a handle slide, makes the
generators of `H` generators of `H'`, among new ones. This file compares the twisted hat complexes
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) of the two diagrams when the new
generators cancel against each other.

**Unitriangular pivots.** Let `K` and `L` be sets of generators of a diagram in bijection by `J`.
Suppose that exactly one domain is counted from each `k` in `K` to `J k`, and that, for some strict
order on `K`, domains are counted from `k` to `J k'` with `k' ≠ k` only if `k` precedes `k'`. The
twisted coefficient from `k` to `J k` is then a single monomial `t^P`, a unit of the group ring, so
the block of the twisted hat differential from the chains on `K` to the coefficients on `L` is
bijective
(`TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential`), and block
Gaussian elimination (`LinearMap.blockEliminationContraction`) cancels `K` against `L`. The
hypotheses only concern the counted domains, so they pass to a second diagram whose generators are
identified with those of the first with the same counted domains, such as the diagram with some
curves reversed
(`TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential_image`).

**Cancelling transports.** Let `T` be a transport of domains from `H` to `H'` under which every
periodic domain of `H'` is transported from `H`, so that the group rings of the periodic domains
are identified (`TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingEquiv`). Suppose that the
generators of `H'` outside `K ∪ L` are the old ones, that the block of the twisted differential
from `K` to `L` is bijective, that its coefficients from `K` to old generators vanish or those from
old generators to `L` do, and that its coefficients between old generators are the images of those
of `H` (`TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation`). The elimination
corrects the coefficients between old generators along paths from an old generator into `L`, back to
`K` and out to an old generator. There are none, so what is left after it is the twisted complex of
`H`. So the twisted homologies of
the two diagrams are isomorphic, semilinearly along the identification of the group rings
(`TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.twistedHomologyEquiv`).

When no coefficient leads from `K` to an old generator, as for finger moves, the isomorphism matches
the class of a cycle `c` of `H` with the class of any cycle of `H'` whose coefficients at the old
generators are the images of those of `c` (`IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk`).
When no coefficient leads from an old generator to `L`, as for handle slides, it sends the class of
`c` to the class of the image of `c` itself
(`IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation`: the new generators cancel
  in the twisted hat complex, without correcting the coefficients between old generators.
* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.twistedHomologyEquiv`: the
  resulting isomorphism of twisted homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential`: a
  unitriangular block of the twisted hat differential is bijective.
* `TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential_image`: the
  same for the image of the block in a diagram with the same counted domains.
* `TauCeti.HeegaardRegionSystem.DomainTransport.IsTwistedCancellation.comp_self_eq_zero`: the
  twisted hat differential of `H` squares to zero when that of `H'` does.
* `IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk` and
  `IsTwistedCancellation.twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap`, in the namespace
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

/-- **A unitriangular block in a diagram with the same counted domains.** Let `H₂` be a diagram with
the same regions as `H`, whose generators are identified by `φ` with those of `H` with the same
counted domains. If the block of the twisted hat differential of `H` from `K` to `L` is
unitriangular as in
`TauCeti.HeegaardRegionSystem.bijective_blockEliminationPivot_twistedHatDifferential`, then the
block of the twisted hat differential of `H₂` from `φ '' K` to `φ '' L` is bijective. -/
theorem bijective_blockEliminationPivot_twistedHatDifferential_image [Fintype Point']
    {Basepoint' : Type*} {H₂ : HeegaardRegionSystem n' Point' Region Basepoint'}
    {r₂ : H₂.ReferenceDomains} {χ₂ : Region → ℤ} (φ : H.Generator ≃ H₂.Generator)
    (hφ : ∀ g g', H₂.hatDomains χ₂ (φ g) (φ g') = H.hatDomains χ g g') {K L : Set H.Generator}
    (J : K ≃ L) {s : K → K → Prop} [IsStrictOrder K s]
    (hJ : ∀ k : K, ∃ D, H.hatDomains χ k (J k) = {D})
    (hs : ∀ k k' : K, k ≠ k' → (H.hatDomains χ k (J k')).Nonempty → s k k') :
    Bijective ((H₂.twistedHatDifferential r₂ χ₂).blockEliminationPivot (φ '' K) (φ '' L)) := by
  let e := φ.image K
  have : IsStrictOrder _ (e.symm ⁻¹'o s) :=
    (RelIso.preimage e.symm s).toRelEmbedding.isStrictOrder
  have hdom (k k' : K) : H₂.hatDomains χ₂ (e k) (((e.symm.trans J).trans (φ.image L)) (e k')) =
      H.hatDomains χ k (J k') := by
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.image_apply_coe,
      Equiv.image_apply_coe, hφ]
  refine bijective_blockEliminationPivot_twistedHatDifferential ((e.symm.trans J).trans (φ.image L))
    (s := e.symm ⁻¹'o s) (fun k => ?_) (fun k k' hkk' h => ?_)
  · obtain ⟨k, rfl⟩ := e.surjective k
    rw [hdom]
    exact hJ k
  · obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    rw [hdom] at h
    rw [Order.Preimage, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hs k k' (fun h => hkk' (by rw [h])) h

end Pivot

namespace DomainTransport

variable (T : H.DomainTransport H')

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Point']
  [DecidableEq Region'] [Fintype Region']

/-- **The new generators cancel in the twisted hat complex.** For a transport `T` of domains from
`H` to `H'` and sets `K` and `L` of generators of `H'`: every periodic domain of `H'` is
transported from `H`, the generators outside `K ∪ L` are the old ones, the block of the twisted hat
differential of `H'` from `K` to `L` is bijective, no coefficient leads from `K` to an old
generator or none leads from an old generator to `L`, and the coefficients between old generators
are the images of those of `H`. -/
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
  /-- The twisted coefficients from `K` to old generators vanish, or those from old generators to
  `L` do. -/
  coefficient_eq_zero :
    (∀ g ∈ K, ∀ y, H'.twistedHatCoefficient r' χ' g (T.generator y) = 0) ∨
      ∀ x, ∀ g ∈ L, H'.twistedHatCoefficient r' χ' (T.generator x) g = 0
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
private theorem coefficient_eq_zero_of_mem_left
    (hK : ∀ g ∈ K, ∀ y, H'.twistedHatCoefficient r' χ' g (T.generator y) = 0)
    (g : H'.Generator) (hg : g ∈ K) (g' : H'.Generator) (hg' : g' ∈ (K ∪ L)ᶜ) :
    H'.twistedHatDifferential r' χ' (Finsupp.single g 1) g' = 0 := by
  obtain ⟨y, rfl⟩ := h.compl_union_eq_range.le hg'
  rw [twistedHatDifferential_single_apply, hK g hg, mul_zero]

include h in
private theorem coefficient_eq_zero_of_mem_right
    (hL : ∀ x, ∀ g ∈ L, H'.twistedHatCoefficient r' χ' (T.generator x) g = 0)
    (g : H'.Generator) (hg : g ∈ (K ∪ L)ᶜ) (g' : H'.Generator) (hg' : g' ∈ L) :
    H'.twistedHatDifferential r' χ' (Finsupp.single g 1) g' = 0 := by
  obtain ⟨x, rfl⟩ := h.compl_union_eq_range.le hg
  rw [twistedHatDifferential_single_apply, hL x g' hg', mul_zero]

/-- After the cancellation, the reduced differential is the block of the twisted hat differential at
the old generators. -/
private theorem blockElimination_apply_eq
    (w : ((K ∪ L)ᶜ : Set H'.Generator) →₀
      MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains))
    (g : ((K ∪ L)ᶜ : Set H'.Generator)) :
    LinearMap.blockElimination h.bijective_pivot w g =
      H'.twistedHatDifferential r' χ' (w.mapDomain (↑)) g := by
  rcases h.coefficient_eq_zero with hK | hL
  · exact LinearMap.blockElimination_apply_of_forall_eq_zero _
      (h.coefficient_eq_zero_of_mem_left hK) w g
  · exact LinearMap.blockElimination_apply_of_forall_right_eq_zero _
      (h.coefficient_eq_zero_of_mem_right hL) w g

/-- After the cancellation, the reduced differential is the twisted hat differential of the old
diagram. -/
private theorem chainEquiv_comp_twistedHatDifferential :
    h.chainEquiv.toLinearMap ∘ₛₗ H.twistedHatDifferential r χ =
      LinearMap.blockElimination h.bijective_pivot ∘ₛₗ h.chainEquiv.toLinearMap := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := h.generatorEquiv.surjective g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, chainEquiv_apply,
    chainEquiv_single, twistedHatDifferential_single_apply, map_mul]
  rw [h.blockElimination_apply_eq, Finsupp.mapDomain_single, twistedHatDifferential_single_apply,
    coe_generatorEquiv, coe_generatorEquiv, h.coefficient_generator]

variable (hd' : H'.twistedHatDifferential r' χ' ∘ₗ H'.twistedHatDifferential r' χ' = 0)

include h hd' in
/-- The twisted hat differential of the old diagram squares to zero when that of the new diagram
does. -/
theorem comp_self_eq_zero : H.twistedHatDifferential r χ ∘ₗ H.twistedHatDifferential r χ = 0 :=
  (h.chainEquiv.comp_self_eq_zero_iff_of_comp_eq h.chainEquiv_comp_twistedHatDifferential).mp
    (LinearMap.blockElimination_comp_self h.bijective_pivot hd' h.disjoint)

/-- **The twisted homology is unchanged when the new generators cancel.** The twisted homology of
the old diagram is isomorphic to that of the new diagram, semilinearly along the identification of
the group rings of the periodic domains. It is described on classes by
`twistedHomologyEquiv_mk_eq_mk` and `twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap`. -/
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

/-- **The isomorphism on classes when no coefficient leads from `K` to an old generator.** The class
of a cycle `c` of the old diagram goes to the class of any cycle `z` of the new diagram whose
coefficient at each old generator is the image of that of `c`. -/
theorem twistedHomologyEquiv_mk_eq_mk
    (hK : ∀ g ∈ K, ∀ y, H'.twistedHatCoefficient r' χ' g (T.generator y) = 0)
    {c : LinearMap.ker (H.twistedHatDifferential r χ)}
    {z : LinearMap.ker (H'.twistedHatDifferential r' χ')}
    (hcz : ∀ x, (z : H'.Generator →₀ _) (T.generator x) =
      T.twistedRingHom ((c : H.Generator →₀ _) x)) :
    h.twistedHomologyEquiv hd' (Submodule.Quotient.mk c) = Submodule.Quotient.mk z := by
  rw [twistedHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk,
    ← LinearEquiv.eq_symm_apply, LinearContraction.homologyEquiv_symm_mk]
  refine congrArg _ (Subtype.ext ?_)
  dsimp only
  rw [LinearMap.blockEliminationContraction_proj_apply_of_forall_eq_zero _ _ _
    (h.coefficient_eq_zero_of_mem_left hK)]
  ext g : 1
  obtain ⟨x, rfl⟩ := h.generatorEquiv.surjective g
  rw [chainEquiv_apply, Finsupp.subtypeDomain_apply, coe_generatorEquiv, hcz]

/-- The chains on the generators outside `K ∪ L`, read as chains of the new diagram, are the images
of the chains of the old diagram. -/
private theorem mapDomain_chainEquiv
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    (h.chainEquiv c).mapDomain (↑) = T.twistedChainMap c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, Finsupp.mapDomain_add, hc, hd, map_add]
  | single x a =>
    rw [chainEquiv_single, Finsupp.mapDomain_single, coe_generatorEquiv, twistedChainMap_single]

/-- **The isomorphism on classes when no coefficient leads from an old generator to `L`.** The class
of a cycle `c` of the old diagram goes to the class of the image of `c` in the new diagram. -/
theorem twistedHomologyEquiv_mk_eq_mk_of_eq_twistedChainMap
    (hL : ∀ x, ∀ g ∈ L, H'.twistedHatCoefficient r' χ' (T.generator x) g = 0)
    {c : LinearMap.ker (H.twistedHatDifferential r χ)}
    {z : LinearMap.ker (H'.twistedHatDifferential r' χ')}
    (hcz : (z : H'.Generator →₀ _) = T.twistedChainMap c) :
    h.twistedHomologyEquiv hd' (Submodule.Quotient.mk c) = Submodule.Quotient.mk z := by
  rw [twistedHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk,
    LinearContraction.homologyEquiv_mk]
  refine congrArg _ (Subtype.ext ?_)
  dsimp only
  rw [LinearMap.blockEliminationContraction_incl_apply_of_forall_right_eq_zero _ _ _
    (h.coefficient_eq_zero_of_mem_right hL), hcz]
  exact h.mapDomain_chainEquiv c

end IsTwistedCancellation

end DomainTransport

end HeegaardRegionSystem

end TauCeti
