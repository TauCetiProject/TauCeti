/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RingTheory.CentralIdempotent
import TauCeti.NumberTheory.Height.FamilyOverPairs.IntegralAction
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Scaled central projections on twisted lattices

When the twist maps intertwine the group action, stability of each allowed integral target
suffices for integrality after the order-scaled central projection. No integral model of the
source representation is required: the source submodule is the intersection of the tests
in the allowed targets.

This adapts `New.Data.goodProjTranslate_mem_integralForms` from
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

namespace TauCeti.TwistedLattice

/-- The order-scaled central idempotent acts integrally on the reference submodule of a
twisted lattice if the twist maps are equivariant and the local submodules in the allowed
targets are invariant. The input may first be translated by any group element. -/
theorem card_smul_asAlgebraHom_apply_mem_integralVectors
    {G T C V : Type*} [Group G] [One T] [Fintype C]
    [AddCommMonoid V] [Module ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (ι : PrimePadicIso) (ρ : Representation ℂ G V)
    (τ : ∀ t, Representation ℂ G (S t))
    (hlift : ∀ t, L.allowed t ι.primeIndex → ∀ g x, L.lift t (ρ g x) = τ t g (L.lift t x))
    (hstable : ∀ t (ht : L.allowed t ι.primeIndex) g {y},
      y ∈ L.integral t ι ht → τ t g y ∈ L.integral t ι ht)
    {e : MonoidAlgebra ℂ G} (he : e ∈ centralIdempotents (MonoidAlgebra ℂ G))
    (s : G) {x : V} (hx : x ∈ L.integralVectors ι) :
    (Nat.card G : ℂ) • ρ.asAlgebraHom e (ρ s x) ∈ L.integralVectors ι := by
  obtain ⟨hid, hc⟩ := mem_centralIdempotents.mp he
  refine (L.mem_integralVectors_iff ι).mpr fun t ht ↦ ?_
  let F := (L.lift t).intertwiningMap_of_isIntertwiningMap ρ (τ t) (hlift t ht)
  have hcoeff (g : G) : IsIntegral ℤ (((Nat.card G : ℂ) • e).coeff g) := by
    simpa only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] using
      hid.isIntegral_card_mul_coeff hc g
  have h := F.apply_smul_asAlgebraHom_mem_of_isIntegral_coeff ι (L.integral t ι ht)
    (fun g _ ↦ hcoeff g) (fun g _ hy ↦ hstable t ht g hy) (c := 1)
    (by simpa only [one_smul, F, LinearMap.toIntertwiningMap] using
      (L.mem_integralVectors_iff ι).mp hx t ht) s
  simpa only [one_smul, map_smul, LinearMap.smul_apply, F, LinearMap.toIntertwiningMap] using h

end TauCeti.TwistedLattice
