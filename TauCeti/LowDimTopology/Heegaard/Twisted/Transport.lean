/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Twisted.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Twisted coefficients along a transport of domains

Some moves of a Heegaard diagram `H`, such as finger moves and handle slides, keep the old
generators as generators of the new diagram `H'` and transport the domains of `H` to domains of
`H'`, in such a way that the domains of `H'` between two old generators are exactly the transports
of the domains of `H` between them, with the same multiplicities at the basepoints. A
`TauCeti.HeegaardRegionSystem.DomainTransport` records these data. The new diagram may have new
generators, so the twisted hat complexes
(`TauCeti.HeegaardRegionSystem.twistedHatDifferential`) of `H` and `H'` are not isomorphic in
general; this file compares their parts among the old generators.

**Coefficients.** A transport sends periodic domains to periodic domains
(`TauCeti.HeegaardRegionSystem.DomainTransport.periodicDomainsHom`), and so induces a ring map
`TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingHom` between the group rings of the
periodic domains, sending the monomial `t^P` to `t^{T(P)}`. It is injective, and bijective when
every periodic domain of `H'` is a transport
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingHom_bijective`).

**Reference domains.** Reference domains `D_x` of `H` extend to reference domains of `H'`
(`TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains`) whose reference domain at an old
generator `x` is the transport `T(D_x)`. A new generator joined to an old generator `x` by a domain
`E` avoiding the basepoints gets the reference generator of `x` and the reference domain
`T(D_x) + E`; on the classes of generators containing no old generator any reference domains will
do. Two old generators joined in `H'` are joined in `H`, which is what makes these choices
consistent. For any reference domains of `H'` whose reference domains at old generators are the
transports, the label of a transported domain is the transport of its label
(`TauCeti.HeegaardRegionSystem.DomainTransport.label_generator`).

**Twisted coefficients.** If the domains counted by the hat differential of `H'` between two old
generators are the transports of a set `S` of domains counted in `H`, then the twisted coefficient
of `H'` between them is the image of the sum of the monomials of the labels of the domains of `S`
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatCoefficient_generator`), and the image of
the twisted coefficient of `H` when `S` is all of them
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatCoefficient_generator_of_hatDomains`).
At the level of chains, when this holds for all old generators, carrying chains of `H` into `H'`
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedChainMap`) intertwines the twisted hat
differentials on the coefficients of old generators
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatDifferential_twistedChainMap_apply`), and
is a chain map when moreover the twisted coefficients from old generators to the other ones vanish
(`TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatDifferential_twistedChainMap`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.DomainTransport`: an embedding of generators with a transport of
  domains between them.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingHom`: the induced map of the group rings
  of the periodic domains.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingEquiv`: the identification of the group
  rings of the periodic domains when every periodic domain of the new diagram is transported.
* `TauCeti.HeegaardRegionSystem.DomainTransport.referenceDomains`: reference domains of the new
  diagram extending those of the old one.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedChainMap`: the induced map of twisted
  chains.

## Main results

* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingHom_bijective`: the map of group rings
  is bijective when the transport is onto the periodic domains.
* `TauCeti.HeegaardRegionSystem.DomainTransport.label_generator`: labels of transported domains.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatCoefficient_generator` and
  `TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatCoefficient_generator_of_hatDomains`:
  the twisted coefficients between old generators.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatDifferential_twistedChainMap_apply`: the
  twisted hat differentials agree on the old generators.
* `TauCeti.HeegaardRegionSystem.DomainTransport.twistedHatDifferential_twistedChainMap`: the map of
  twisted chains is a chain map when no twisted coefficient leads out of the old generators.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §§7 and 9 (invariance under nice moves, and the twisted complex in Theorem 9.4).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains).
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

variable (H : HeegaardRegionSystem n Point Region Basepoint)
  (H' : HeegaardRegionSystem n' Point' Region' Basepoint)

/-- A transport of domains from `H` to `H'`: an embedding of the generators of `H` into those of
`H'` and an injective additive transport of domains, such that the domains of `H'` between two old
generators are exactly the transports of the domains of `H` between them, the transport keeps the
multiplicities at the basepoints, and it sends periodic domains to periodic domains. Finger moves
are of this kind (`TauCeti.HeegaardRegionSystem.fingerMoveDomainTransport`), and so are handle
slides (`TauCeti.HeegaardRegionSystem.handleSlideDomainTransport`). -/
structure DomainTransport where
  /-- The old generators, as generators of the new diagram. -/
  generator : H.Generator ↪ H'.Generator
  /-- The transport of domains. -/
  domain : (Region → ℤ) →+ (Region' → ℤ)
  domain_injective : Injective domain
  /-- The domains of the new diagram between old generators are the transports of the domains of
  the old diagram between them. -/
  isDomainBetween_generator_iff {x y : H.Generator} {D' : Region' → ℤ} :
    H'.IsDomainBetween (generator x) (generator y) D' ↔
      ∃ D, H.IsDomainBetween x y D ∧ domain D = D'
  /-- The transport keeps the multiplicities at the basepoints. -/
  domain_basepoint (D : Region → ℤ) (z : Basepoint) : domain D (H'.basepoint z) = D (H.basepoint z)
  /-- The transport of a periodic domain is periodic. -/
  domain_mem_periodicDomains {Q : Region → ℤ} :
    Q ∈ H.periodicDomains → domain Q ∈ H'.periodicDomains

namespace DomainTransport

attribute [simp] domain_basepoint

variable {H H'} (T : H.DomainTransport H')

section Domain

variable {x y : H.Generator} {D : Region → ℤ}

/-- The transport of a domain between two old generators is a domain between them in the new
diagram. -/
theorem isDomainBetween_domain (hD : H.IsDomainBetween x y D) :
    H'.IsDomainBetween (T.generator x) (T.generator y) (T.domain D) :=
  T.isDomainBetween_generator_iff.mpr ⟨D, hD, rfl⟩

/-- A transported domain joins two old generators in the new diagram exactly when the domain joins
them in the old one. -/
theorem isDomainBetween_domain_iff :
    H'.IsDomainBetween (T.generator x) (T.generator y) (T.domain D) ↔ H.IsDomainBetween x y D := by
  refine ⟨fun h => ?_, T.isDomainBetween_domain⟩
  obtain ⟨E, hE, hED⟩ := T.isDomainBetween_generator_iff.mp h
  rwa [T.domain_injective hED] at hE

/-- The transport of periodic domains. -/
def periodicDomainsHom : H.periodicDomains →+ H'.periodicDomains :=
  (T.domain.comp H.periodicDomains.subtype).codRestrict _ fun Q =>
    T.domain_mem_periodicDomains Q.property

@[simp]
theorem coe_periodicDomainsHom_apply (Q : H.periodicDomains) :
    (T.periodicDomainsHom Q : Region' → ℤ) = T.domain Q :=
  (rfl)

/-- The map of the group rings of the periodic domains induced by the transport, sending the
monomial `t^P` to `t^{T(P)}`. -/
noncomputable def twistedRingHom :
    MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains) →+*
      MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) :=
  mapDomainRingHom (ZMod 2) T.periodicDomainsHom.toMultiplicative

@[simp]
theorem twistedRingHom_single (P : H.periodicDomains) (a : ZMod 2) :
    T.twistedRingHom (single (Multiplicative.ofAdd P) a) =
      single (Multiplicative.ofAdd (T.periodicDomainsHom P)) a := by
  simp [twistedRingHom]

/-- The map of the group rings of the periodic domains induced by the transport is injective. -/
theorem twistedRingHom_injective : Injective T.twistedRingHom :=
  mapDomain_injective fun _ _ h => Multiplicative.toAdd.injective <| Subtype.ext <|
    T.domain_injective congr(((Multiplicative.toAdd $h : H'.periodicDomains) : Region' → ℤ))

/-- When every periodic domain of the new diagram is the transport of a periodic domain of the old
one, the map of the group rings of the periodic domains induced by the transport is bijective. -/
theorem twistedRingHom_bijective (hT : Surjective T.periodicDomainsHom) :
    Bijective T.twistedRingHom :=
  ⟨T.twistedRingHom_injective, mapDomain_surjective fun m =>
    let ⟨Q, hQ⟩ := hT (Multiplicative.toAdd m)
    ⟨Multiplicative.ofAdd Q, by simp [hQ]⟩⟩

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

/-- The inverse of the identification of the group rings sends the monomial `t^{T(P)}` back to
`t^P`. -/
@[simp]
theorem twistedRingEquiv_symm_single (P : H.periodicDomains) (a : ZMod 2) :
    (T.twistedRingEquiv hT).symm (single (Multiplicative.ofAdd (T.periodicDomainsHom P)) a) =
      single (Multiplicative.ofAdd P) a := by
  rw [RingEquiv.symm_apply_eq, twistedRingEquiv_apply, twistedRingHom_single]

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

end Domain

section ReferenceDomains

/-- An old generator `x` and a domain `E` avoiding the basepoints from `x` to the generator `g` of
the new diagram, chosen when they exist, and the old generator itself with `E = 0` when `g` is
old. -/
private noncomputable def anchor (g : H'.Generator) : Option (H.Generator × (Region' → ℤ)) :=
  open Classical in
  if h : ∃ x, T.generator x = g then some (h.choose, 0)
  else if h' : ∃ p : H.Generator × (Region' → ℤ),
      H'.IsDomainBetween (T.generator p.1) g p.2 ∧ ∀ z, p.2 (H'.basepoint z) = 0 then
    some h'.choose
  else none

private theorem anchor_spec {g : H'.Generator} {x : H.Generator} {E : Region' → ℤ}
    (h : T.anchor g = some (x, E)) :
    H'.IsDomainBetween (T.generator x) g E ∧ ∀ z, E (H'.basepoint z) = 0 := by
  unfold anchor at h
  split_ifs at h with h₁ h₂
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [h₁.choose_spec]
    exact ⟨isDomainBetween_zero g, fun _ => rfl⟩
  · have hp := h₂.choose_spec
    rwa [Option.some.inj h] at hp

private theorem anchor_eq_none {g : H'.Generator} (h : T.anchor g = none) (x : H.Generator)
    (E : Region' → ℤ) (hE : H'.IsDomainBetween (T.generator x) g E)
    (hz : ∀ z, E (H'.basepoint z) = 0) : False := by
  unfold anchor at h
  split_ifs at h with h₁ h₂
  exact h₂ ⟨(x, E), hE, hz⟩

private theorem anchor_generator (x : H.Generator) : T.anchor (T.generator x) = some (x, 0) := by
  unfold anchor
  split_ifs with h
  · rw [T.generator.injective h.choose_spec]
  all_goals exact absurd ⟨x, rfl⟩ h

/-- Old generators joined in the new diagram by a domain avoiding the basepoints have the same
reference generator. -/
private theorem base_eq_base_of_isDomainBetween (r : H.ReferenceDomains) {x x' : H.Generator}
    {E : Region' → ℤ} (hE : H'.IsDomainBetween (T.generator x) (T.generator x') E)
    (hz : ∀ z, E (H'.basepoint z) = 0) : r.base x = r.base x' := by
  obtain ⟨F, hF, rfl⟩ := T.isDomainBetween_generator_iff.mp hE
  exact r.base_eq_base hF fun z => (T.domain_basepoint F z).symm.trans (hz z)

/-- The reference domains of the new diagram extending reference domains `D_x` of the old one: an
old generator `x` keeps its reference generator, with the reference domain `T(D_x)`; a new
generator joined to an old generator `x` by a domain `E` avoiding the basepoints gets the reference
generator of `x` and the reference domain `T(D_x) + E`; on the remaining classes of generators the
reference domains are arbitrary. -/
noncomputable def referenceDomains (r : H.ReferenceDomains) : H'.ReferenceDomains where
  base g := (T.anchor g).elim ((Classical.arbitrary H'.ReferenceDomains).base g)
    fun p => T.generator (r.base p.1)
  domain g := (T.anchor g).elim ((Classical.arbitrary H'.ReferenceDomains).domain g)
    fun p => T.domain (r.domain p.1) + p.2
  isDomainBetween_domain g := by
    rcases h : T.anchor g with _ | ⟨x, E⟩
    · exact ReferenceDomains.isDomainBetween_domain _ g
    · exact (T.isDomainBetween_domain (r.isDomainBetween_domain x)).add (T.anchor_spec h).1
  domain_basepoint g z := by
    rcases h : T.anchor g with _ | ⟨x, E⟩
    · exact ReferenceDomains.domain_basepoint _ g z
    · simp [r.domain_basepoint, (T.anchor_spec h).2 z]
  base_eq_base {g g' D} hD hz := by
    rcases h : T.anchor g with _ | ⟨x, E⟩ <;> rcases h' : T.anchor g' with _ | ⟨x', E'⟩
    · exact ReferenceDomains.base_eq_base _ hD hz
    · obtain ⟨hE', hz'⟩ := T.anchor_spec h'
      exact (T.anchor_eq_none h x' (E' - D) (by simpa [sub_eq_add_neg] using hE'.add hD.neg)
        fun z => by simp [hz z, hz' z]).elim
    · obtain ⟨hE, hzE⟩ := T.anchor_spec h
      exact (T.anchor_eq_none h' x (E + D) (hE.add hD) fun z => by simp [hz z, hzE z]).elim
    · obtain ⟨hE, hzE⟩ := T.anchor_spec h
      obtain ⟨hE', hz'⟩ := T.anchor_spec h'
      simp only [Option.elim_some]
      rw [T.base_eq_base_of_isDomainBetween r ((hE.add hD).add hE'.neg)
        fun z => by simp [hz z, hzE z, hz' z]]

variable (r : H.ReferenceDomains)

/-- An old generator keeps its reference generator. -/
@[simp]
theorem referenceDomains_base_generator (x : H.Generator) :
    (T.referenceDomains r).base (T.generator x) = T.generator (r.base x) := by
  simp [referenceDomains, anchor_generator]

/-- The reference domain of an old generator is the transport of its old reference domain. -/
@[simp]
theorem referenceDomains_domain_generator (x : H.Generator) :
    (T.referenceDomains r).domain (T.generator x) = T.domain (r.domain x) := by
  simp [referenceDomains, anchor_generator]

variable {r} {r' : H'.ReferenceDomains}

/-- **Labels of transported domains.** For reference domains of the new diagram whose reference
domains at old generators are the transports of the old ones, the label of the transport of a
domain between old generators is the transport of its label. -/
theorem label_generator (hr : ∀ x, r'.domain (T.generator x) = T.domain (r.domain x))
    (x y : H.Generator) (D : Region → ℤ) :
    r'.label (T.generator x) (T.generator y) (T.domain D) = T.domain (r.label x y D) := by
  simp [ReferenceDomains.label_def, hr]

end ReferenceDomains

section Coefficient

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Point']
  [DecidableEq Region'] [Fintype Region'] {r : H.ReferenceDomains} {r' : H'.ReferenceDomains}
  {χ : Region → ℤ} {χ' : Region' → ℤ} {x y : H.Generator}

/-- **The twisted coefficients between old generators.** Let `r'` be reference domains of the new
diagram whose reference domains at old generators are the transports of those of `r`. If the
domains counted by the hat differential of the new diagram from `x` to `y` are the transports of a
set `S` of domains counted in the old diagram, then the twisted coefficient of the new diagram from
`x` to `y` is the image of the sum of the monomials `t^{A(D)}` of the labels of the domains of
`S`. -/
theorem twistedHatCoefficient_generator
    (hr : ∀ x, r'.domain (T.generator x) = T.domain (r.domain x)) {S : Set (Region → ℤ)}
    (hS : S ⊆ H.hatDomains χ x y)
    (h : H'.hatDomains χ' (T.generator x) (T.generator y) = T.domain '' S) :
    H'.twistedHatCoefficient r' χ' (T.generator x) (T.generator y) =
      T.twistedRingHom (∑ᶠ D : S, single (Multiplicative.ofAdd
        ⟨r.label x y D, r.label_mem_periodicDomains_of_mem_hatDomains (hS D.property)⟩) 1) := by
  let e : S ≃ H'.hatDomains χ' (T.generator x) (T.generator y) :=
    (Equiv.Set.imageOfInjOn T.domain S T.domain_injective.injOn).trans (Set.equivOfEq h.symm)
  rw [twistedHatCoefficient_def, ← finsum_comp_equiv e]
  have hterm (D : S) : (single (Multiplicative.ofAdd
      ⟨r'.label (T.generator x) (T.generator y) (e D),
        r'.label_mem_periodicDomains_of_mem_hatDomains (e D).property⟩) 1 :
        MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains)) =
      T.twistedRingHom (single (Multiplicative.ofAdd
        ⟨r.label x y D, r.label_mem_periodicDomains_of_mem_hatDomains (hS D.property)⟩) 1) := by
    rw [twistedRingHom_single]
    congr 2
    exact Subtype.ext (T.label_generator hr x y D)
  simp_rw [hterm]
  exact (T.twistedRingHom.toAddMonoidHom.map_finsum_of_injective T.twistedRingHom_injective _).symm

/-- When the domains counted by the hat differential of the new diagram between two old
generators are the transports of all the domains counted between them in the old diagram, the
twisted coefficient of the new diagram is the image of that of the old one. -/
theorem twistedHatCoefficient_generator_of_hatDomains
    (hr : ∀ x, r'.domain (T.generator x) = T.domain (r.domain x))
    (h : H'.hatDomains χ' (T.generator x) (T.generator y) = T.domain '' H.hatDomains χ x y) :
    H'.twistedHatCoefficient r' χ' (T.generator x) (T.generator y) =
      T.twistedRingHom (H.twistedHatCoefficient r χ x y) := by
  rw [T.twistedHatCoefficient_generator hr subset_rfl h, twistedHatCoefficient_def]

end Coefficient

section Differential

/-- The map of twisted chains induced by the transport: the generator `x` goes to the old generator
`x` of the new diagram, and the coefficients are carried along
`TauCeti.HeegaardRegionSystem.DomainTransport.twistedRingHom`. It is semilinear along that map. -/
noncomputable def twistedChainMap :
    (H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) →ₛₗ[
      T.twistedRingHom]
      H'.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H'.periodicDomains) :=
  Finsupp.lmapDomain _ _ T.generator ∘ₛₗ Finsupp.mapRange.linearMap T.twistedRingHom.toSemilinearMap

/-- The map of twisted chains sends `a x` to `T(a) x`. -/
@[simp]
theorem twistedChainMap_single (x : H.Generator)
    (a : MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    T.twistedChainMap (Finsupp.single x a) =
      Finsupp.single (T.generator x) (T.twistedRingHom a) := by
  simp [twistedChainMap]

/-- The coefficient of an old generator `x` in the image of a chain is the image of the coefficient
of `x`. -/
@[simp]
theorem twistedChainMap_apply_generator
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains))
    (x : H.Generator) : T.twistedChainMap c (T.generator x) = T.twistedRingHom (c x) := by
  simp [twistedChainMap, Finsupp.mapDomain_apply_of_injective T.generator.injective]

/-- The coefficient of a generator outside the old ones in the image of a chain is zero. -/
theorem twistedChainMap_apply_of_notMem_range {g : H'.Generator} (hg : g ∉ Set.range T.generator)
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    T.twistedChainMap c g = 0 := by
  simp [twistedChainMap, Finsupp.mapDomain_of_notMem_range _ _ hg]

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Point']
  [DecidableEq Region'] [Fintype Region'] {r : H.ReferenceDomains} {r' : H'.ReferenceDomains}
  {χ : Region → ℤ} {χ' : Region' → ℤ}

/-- **The twisted hat differentials agree on the old generators.** If the twisted coefficients of
the new diagram from every old generator to the old generator `y` are the images of those of the
old diagram, then the coefficient of `y` in the twisted hat differential of the image of a chain
is the image of its coefficient in the twisted hat differential of the chain. -/
theorem twistedHatDifferential_twistedChainMap_apply {y : H.Generator}
    (h : ∀ x, H'.twistedHatCoefficient r' χ' (T.generator x) (T.generator y) =
      T.twistedRingHom (H.twistedHatCoefficient r χ x y))
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    H'.twistedHatDifferential r' χ' (T.twistedChainMap c) (T.generator y) =
      T.twistedRingHom (H.twistedHatDifferential r χ c y) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, add_apply, hc, hd]
  | single x a => simp [h]

/-- **The transport of twisted chains commutes with the twisted hat differentials** when the twisted
coefficients of the new diagram between old generators are the images of those of the old diagram
and those from old generators to the other ones vanish. -/
theorem twistedHatDifferential_twistedChainMap
    (h : ∀ x y, H'.twistedHatCoefficient r' χ' (T.generator x) (T.generator y) =
      T.twistedRingHom (H.twistedHatCoefficient r χ x y))
    (h0 : ∀ x, ∀ g ∉ Set.range T.generator,
      H'.twistedHatCoefficient r' χ' (T.generator x) g = 0)
    (c : H.Generator →₀ MonoidAlgebra (ZMod 2) (Multiplicative H.periodicDomains)) :
    H'.twistedHatDifferential r' χ' (T.twistedChainMap c) =
      T.twistedChainMap (H.twistedHatDifferential r χ c) := by
  ext g : 1
  by_cases hg : g ∈ Set.range T.generator
  · obtain ⟨y, rfl⟩ := hg
    rw [T.twistedHatDifferential_twistedChainMap_apply (h · y), twistedChainMap_apply_generator]
  · rw [T.twistedChainMap_apply_of_notMem_range hg]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, add_apply, hc, hd, add_zero]
    | single x a => simp [h0 x g hg]

end Differential

end DomainTransport

end HeegaardRegionSystem

end TauCeti
