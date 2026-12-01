/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CentralProjection

/-!
# Scaled central projections on twisted lattices

When the twist maps intertwine the group action, stability of each allowed integral target
suffices for integrality after the order-scaled central projection. No integral model of the
source representation is required: the source submodule is the intersection of the tests
in the allowed targets.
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
  refine ρ.card_smul_asAlgebraHom_mem_of_mem_centralIdempotents
    ι.integers_isIntegers (L.integralVectors ι) he fun g ↦ ?_
  rw [L.mem_integralVectors_iff]
  intro t ht
  rw [← mul_apply_eq_comp, ← map_mul, hlift t ht]
  exact hstable t ht (g * s) ((L.mem_integralVectors_iff ι).mp hx t ht)

end TauCeti.TwistedLattice
