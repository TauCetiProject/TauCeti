/-
Copyright (c) 2026 daouid. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: daouid
-/
module


public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.Topology.Irreducible

import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.Stalk.MinimalPrimes

/-!
# Irreducibility of connected schemes with domain stalks

We show that a locally noetherian connected scheme whose stalks are domains is irreducible;
when its stalks are regular local rings, it is integral.

We prove that a locally noetherian connected scheme whose stalks have unique
minimal primes is irreducible (`irreducibleSpace_of_connected_of_unique_minimalPrime_stalk`),
from which we deduce that such a scheme is irreducible if its stalks are
integral domains (`irreducibleSpace_of_connected_of_isDomain_stalk`). On the way, a point whose
stalk has a unique minimal prime lies on exactly one irreducible component
(`existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk`), and if the scheme is
locally noetherian and all its stalks have unique minimal primes, its irreducible components are
open (`isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk`). The open subscheme on
each component is given by `irreducibleComponentAsOpen`. The component containing such a point is
`TauCeti.irreducibleComponentOf x` (`irreducibleComponentOf_eq_iff`).
Both apply to integral-domain stalks through the instance `IsDomain.uniqueMinimalPrimes`.
Since regular local rings are domains (`TauCeti.IsRegularLocalRing.isDomain`), a locally
noetherian connected scheme whose stalks are regular local rings is integral
(`isIntegral_of_connected_of_isRegularLocalRing_stalk`). In particular a regular ring with connected
spectrum is a domain (`TauCeti.IsRegularRing.isDomain_of_connectedSpace`).

The proof proceeds by showing that the irreducible components of such
a scheme are pairwise disjoint and open (hence clopen), so
connectedness forces a unique component. A point whose stalk has a unique minimal prime lies on
a unique component because the minimal primes of the stalk correspond to the generic points of the
components through that point (`TauCeti.AlgebraicGeometry.Scheme.minimalPrimesStalkEquiv`).
-/

public section

open TopologicalSpace Set AlgebraicGeometry Topology CategoryTheory PrimeSpectrum

universe u

namespace TauCeti

namespace AlgebraicGeometry

/-- If the stalk at `x` has a unique minimal prime, then
`x` belongs to a unique irreducible component: the generic points `ξ ⤳ x` of the components
through `x` correspond to the minimal primes of the stalk (`Scheme.minimalPrimesStalkEquiv`). -/
theorem existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk {X : Scheme}
    (x : X.carrier) [Unique (minimalPrimes (X.presheaf.stalk x))] :
    ∃! c : irreducibleComponents X.carrier,
      x ∈ (c : Set X.carrier) := by
  have : Subsingleton {q : PrimeSpectrum (X.presheaf.stalk x) //
      q.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)} :=
    ⟨fun q q' ↦ Subtype.ext <| PrimeSpectrum.ext <| congrArg Subtype.val <|
      Subsingleton.elim (⟨q.val.asIdeal, q.property⟩ : minimalPrimes _)
        ⟨q'.val.asIdeal, q'.property⟩⟩
  have : Subsingleton {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x} :=
    (Scheme.minimalPrimesStalkEquiv x).symm.subsingleton
  obtain ⟨I, hI⟩ : minimalPrimes (X.presheaf.stalk x) := default
  let ξ := Scheme.minimalPrimesStalkEquiv x ⟨⟨I, hI.1.1⟩, hI⟩
  refine ⟨genericPoints.component ⟨ξ.val, ξ.property.1⟩,
    specializes_iff_mem_closure.mp ξ.property.2, fun c hc ↦ ?_⟩
  -- The generic point of `c` specializes to `x`, so it is `ξ`.
  have hη : (⟨_, (genericPoints.ofComponent c).property,
      (genericPoints.isGenericPoint_ofComponent c).specializes hc⟩ :
        {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}) = ξ :=
    Subsingleton.elim _ _
  have hval : (genericPoints.ofComponent c).val = ξ.val := congrArg Subtype.val hη
  rw [← genericPoints.component_ofComponent c]
  exact congrArg genericPoints.component (Subtype.ext hval)

/-- In a scheme whose stalks have unique minimal primes, the irreducible
components are pairwise disjoint. -/
private lemma disjoint_irreducibleComponents_of_unique_minimalPrime {Z : Scheme}
  (hStalks : ∀ x : Z.carrier, Unique (minimalPrimes (Z.presheaf.stalk x))) :
  ∀ c1 c2 : irreducibleComponents Z.carrier, c1 ≠ c2 →
    Disjoint (c1 : Set Z.carrier) (c2 : Set Z.carrier) := by
  intro c1 c2 hneq
  rw [Set.disjoint_iff]
  intro x hx
  have hx1 : x ∈ (c1 : Set Z.carrier) := hx.1
  have hx2 : x ∈ (c2 : Set Z.carrier) := hx.2
  have h_unique := existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk x
  obtain ⟨c, _, hcUniq⟩ := h_unique
  have hEq1 : c1 = c := hcUniq c1 hx1
  have hEq2 : c2 = c := hcUniq c2 hx2
  rw [hEq1, hEq2] at hneq
  exact hneq rfl

/-- In a topological space with finitely many irreducible components, pairwise-disjoint
components are open. -/
private lemma isOpen_irreducibleComponents_of_pairwise_disjoint {α : Type*} [TopologicalSpace α]
    (hFinite : (irreducibleComponents α).Finite)
    (hDisj : ∀ c1 c2 : irreducibleComponents α, c1 ≠ c2 →
      Disjoint (c1 : Set α) (c2 : Set α))
    (c : irreducibleComponents α) : IsOpen (c : Set α) := by
  have hEq : (c : Set α) = (⋃ c' ∈ (irreducibleComponents α \ {c.val}), c')ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_sdiff, mem_singleton_iff]
    constructor
    · intro hx
      rintro ⟨c', ⟨hc', hneq⟩, hxc'⟩
      have hDisj' := hDisj c ⟨c', hc'⟩ (fun heq => hneq (congrArg Subtype.val heq).symm)
      exact hDisj'.le_bot ⟨hx, hxc'⟩
    · intro hx
      have hUniv : x ∈ ⋃₀ (irreducibleComponents α) := by
        rw [sUnion_irreducibleComponents]
        exact mem_univ x
      rcases hUniv with ⟨c', hc'S, hxc'⟩
      by_contra hc
      apply hx
      refine ⟨c', ⟨hc'S, ?_⟩, hxc'⟩
      intro heq
      exact hc (heq ▸ hxc')
  rw [hEq]
  rw [isOpen_compl_iff]
  exact Set.Finite.isClosed_biUnion hFinite.sdiff
    (fun t ht => isClosed_of_mem_irreducibleComponents t ht.1)

/-- In an affine locally noetherian scheme whose stalks have unique minimal
primes, every irreducible component is open. -/
private theorem isOpen_irreducibleComponents_of_affine_unique_minimalPrime {X : Scheme.{u}}
    [IsAffine X]
    [IsLocallyNoetherian X] (hStalks : ∀ x : X.carrier, Unique (minimalPrimes (X.presheaf.stalk x)))
    (c : irreducibleComponents X.carrier) : IsOpen (c : Set X.carrier) := by
  have : NoetherianSpace X.carrier :=
    @noetherianSpace_of_isAffine X _
      (IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩)
  apply isOpen_irreducibleComponents_of_pairwise_disjoint
    (NoetherianSpace.finite_irreducibleComponents (X := X.carrier))
  exact disjoint_irreducibleComponents_of_unique_minimalPrime hStalks

/-- In a locally noetherian scheme whose stalks have unique minimal primes,
every irreducible component is open. -/
theorem isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] (hStalks : ∀ x : Z.carrier, Unique (minimalPrimes (Z.presheaf.stalk x)))
    {c : Set Z.carrier} (hc : c ∈ irreducibleComponents Z.carrier) : IsOpen c := by
  lift c to irreducibleComponents Z.carrier using hc
  rw [isOpen_iff_of_cover (fun j ↦ (Z.affineCover.f j).isOpenEmbedding.isOpen_range)
    Z.affineCover.iUnion_range]
  intro j
  rw [inter_comm]
  let f := Z.affineCover.f j
  have hf : IsOpenEmbedding f.toLRSHom'.base := f.isOpenEmbedding
  rw [← image_preimage_eq_inter_range]
  apply hf.isOpenMap
  let Y := Z.affineCover.X j
  have hStalksY : ∀ y : Y.carrier, Unique (minimalPrimes (Y.presheaf.stalk y)) := by
    intro y
    haveI hU : Unique (minimalPrimes (Z.presheaf.stalk (f.toLRSHom'.base y))) := hStalks
        (f.toLRSHom'.base y)
    exact Equiv.unique (minimalPrimes.equivOfRingEquiv
      (asIso <| f.stalkMap y).commRingCatIsoToRingEquiv.symm)
  by_cases hEmpty : (f.toLRSHom'.base ⁻¹' (c : Set Z.carrier)).Nonempty
  · have hNonempty : ((c : Set Z.carrier) ∩ Set.range f.toLRSHom'.base).Nonempty := by
      obtain ⟨x, hx⟩ := hEmpty
      exact ⟨f.toLRSHom'.base x, hx, ⟨x, rfl⟩⟩
    have hComp : f.toLRSHom'.base ⁻¹' (c : Set Z.carrier) ∈ irreducibleComponents Y.carrier :=
      preimage_mem_irreducibleComponents c.property hf hNonempty
    have hOpen := isOpen_irreducibleComponents_of_affine_unique_minimalPrime hStalksY ⟨_, hComp⟩
    exact hOpen
  · rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty]
    exact isOpen_empty

/-- An irreducible component as an open subscheme of a locally Noetherian scheme whose stalks
have unique minimal primes. -/
def irreducibleComponentAsOpen {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x)))
    (c : irreducibleComponents Z.carrier) : Z.Opens :=
  ⟨c, isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk hStalks c.property⟩

/-- The underlying set of a component open is the given irreducible component. -/
@[simp] theorem coe_irreducibleComponentAsOpen {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x)))
    (c : irreducibleComponents Z.carrier) : (irreducibleComponentAsOpen hStalks c : Set Z) = c :=
  (rfl)

/-- A point belongs to a component open exactly when it belongs to its underlying component. -/
@[simp] theorem mem_irreducibleComponentAsOpen {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x)))
    (c : irreducibleComponents Z.carrier) {x : Z} :
    x ∈ irreducibleComponentAsOpen hStalks c ↔ x ∈ (c : Set Z) :=
  Iff.rfl

/-- The irreducible component opens cover the scheme. -/
theorem iSup_irreducibleComponentAsOpen_eq_top {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x))) :
    ⨆ c, irreducibleComponentAsOpen hStalks c = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ⟨irreducibleComponentOf x, (mem_irreducibleComponentAsOpen hStalks _).mpr
      (mem_irreducibleComponentOf x)⟩

/-- Distinct component opens are disjoint because each stalk has a unique minimal prime. -/
theorem pairwise_disjoint_irreducibleComponentAsOpen {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x))) :
    Pairwise (Function.onFun Disjoint (irreducibleComponentAsOpen hStalks)) := by
  intro v w hvw
  apply TopologicalSpace.Opens.coe_disjoint.mp
  rw [coe_irreducibleComponentAsOpen, coe_irreducibleComponentAsOpen]
  exact disjoint_irreducibleComponents_of_unique_minimalPrime hStalks v w hvw

/-- The open subscheme on an irreducible component is irreducible. -/
theorem irreducibleSpace_irreducibleComponentAsOpen {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (hStalks : ∀ x : Z, Unique (minimalPrimes (Z.presheaf.stalk x)))
    (c : irreducibleComponents Z.carrier) :
    IrreducibleSpace (irreducibleComponentAsOpen hStalks c) :=
  Subtype.irreducibleSpace ((coe_irreducibleComponentAsOpen hStalks c).symm ▸ c.property.1)

/-- A connected topological space with open irreducible components is irreducible. -/
private lemma irreducibleSpace_of_connected_of_open_components {α : Type*} [TopologicalSpace α]
    [ConnectedSpace α] (hOpen : ∀ c : irreducibleComponents α, IsOpen (c : Set α)) :
    IrreducibleSpace α := by
  have hNonempty : Nonempty (irreducibleComponents α) := by
    have h_ne : Nonempty α := inferInstance
    obtain ⟨x⟩ := h_ne
    have hSU : x ∈ ⋃₀ irreducibleComponents α := by
      rw [sUnion_irreducibleComponents]
      exact mem_univ x
    obtain ⟨c, hc_in, _⟩ := hSU
    exact ⟨⟨c, hc_in⟩⟩
  obtain ⟨c⟩ := hNonempty
  have hcClopen : IsClopen (c : Set α) :=
    ⟨isClosed_of_mem_irreducibleComponents (c : Set α) c.property, hOpen c⟩
  have hcNonempty : (c : Set α).Nonempty := c.property.1.1
  have hcEqUniv : (c : Set α) = univ := IsClopen.eq_univ hcClopen hcNonempty
  have hIrredUniv : IsIrreducible (univ : Set α) := by
    rw [← hcEqUniv]
    exact c.property.1
  have : PreirreducibleSpace α := ⟨hIrredUniv.2⟩
  exact ⟨inferInstance⟩

/-- A locally noetherian connected scheme whose stalks have unique minimal
primes is irreducible. -/
theorem irreducibleSpace_of_connected_of_unique_minimalPrime_stalk (Z : Scheme.{u})
    [IsLocallyNoetherian Z]
    [ConnectedSpace Z] (hStalks : ∀ x : Z.carrier, Unique (minimalPrimes (Z.presheaf.stalk x))) :
    IrreducibleSpace Z := by
  apply irreducibleSpace_of_connected_of_open_components
  intro c
  exact isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk hStalks c.property

/-- A locally noetherian connected scheme whose stalks are integral domains
is irreducible. -/
theorem irreducibleSpace_of_connected_of_isDomain_stalk (Z : Scheme.{u}) [IsLocallyNoetherian Z]
    [ConnectedSpace Z] (hStalks : ∀ x : Z.carrier, IsDomain (Z.presheaf.stalk x)) :
    IrreducibleSpace Z :=
  irreducibleSpace_of_connected_of_unique_minimalPrime_stalk Z fun x ↦
    have := hStalks x
    inferInstance

/-- If the stalk at `x` has a unique minimal prime (for instance, is an integral domain), then
`irreducibleComponentOf x` is the irreducible component containing `x`. -/
theorem irreducibleComponentOf_eq_iff {Z : Scheme.{u}} {x : Z}
    [Unique (minimalPrimes (Z.presheaf.stalk x))] {c : irreducibleComponents Z.carrier} :
    irreducibleComponentOf x = c ↔ x ∈ (c : Set Z.carrier) :=
  irreducibleComponentOf_eq_iff_of_existsUnique
    (existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk x)

/-- A locally noetherian connected scheme whose stalks are regular local rings is integral. -/
theorem isIntegral_of_connected_of_isRegularLocalRing_stalk (Z : Scheme.{u})
    [IsLocallyNoetherian Z] [ConnectedSpace Z]
    [∀ x : Z, IsRegularLocalRing (Z.presheaf.stalk x)] : IsIntegral Z :=
  have := irreducibleSpace_of_connected_of_isDomain_stalk Z fun _ ↦ inferInstance
  have := isReduced_of_isReduced_stalk Z
  isIntegral_of_irreducibleSpace_of_isReduced Z

end AlgebraicGeometry

/-- A regular ring with connected spectrum is a domain. -/
theorem IsRegularRing.isDomain_of_connectedSpace (R : Type*) [CommRing R] [IsRegularRing R]
    [ConnectedSpace (PrimeSpectrum R)] : IsDomain R :=
  have : ConnectedSpace (Spec (.of R)) := ‹ConnectedSpace (PrimeSpectrum R)›
  (affine_isIntegral_iff (.of R)).mp
    (AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk (Spec (.of R)))

end TauCeti
