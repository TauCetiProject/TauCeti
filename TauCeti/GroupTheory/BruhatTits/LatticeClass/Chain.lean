/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.Module.Lattice.Homothety

/-!
# Homothety classes of a lattice chain

For a chain of full lattices stable under nonzero scalars, the period counts the classes
represented in a single half-open interval.

## Main results

* `IsChain.bijOn_mk_inter_Ioc_maximalIdeal_smul`: over a discrete valuation ring
  with fraction field `K`, in a nonzero `K`-vector space, each homothety class of a scalar-stable
  chain of full lattices has exactly one representative in `(𝔪 L, L]` for any member `L`.
* `IsChain.ncard_inter_Ioc_maximalIdeal_smul`: under the same hypotheses, the
  interval count equals the number of homothety classes in the chain.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §1.9, p. 268.
* `TauCeti.LatticeClass.neighborEquiv` treats the open interval of neighbours.
* OpenAI Codex assisted with the formalization.
-/

public section

open IsLocalRing Submodule TauCeti
open scoped Pointwise

namespace IsChain

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module O V] [Module K V]
  [IsScalarTower O K V]
  {C : Set (fullLattices O K V)} {L : fullLattices O K V}

/-- In a scalar-stable chain of full lattices over a discrete valuation ring, each member `M`
has a scalar multiple in the chain strictly above `𝔪 L` and contained in `L`, provided `L`
belongs to the chain and the ambient vector space over the fraction field is nonzero. -/
private theorem exists_smul_mem_Ioc [Nontrivial V] (hC : IsChain (· ≤ ·) C)
    (hs : ∀ a : Kˣ, ∀ M ∈ C, a • M ∈ C) (hL : L ∈ C) {M : fullLattices O K V}
    (hM : M ∈ C) :
    ∃ a : Kˣ, a • M ∈ C ∧
      ((a • M : fullLattices O K V) : Submodule O V) ∈ Set.Ioc
        (maximalIdeal O • (L : Submodule O V)) L := by
  obtain ⟨-, π, -, -, h𝔪⟩ := exists_units_maximalIdeal_smul_eq O K V
  obtain ⟨a, hle, hnle⟩ := IsFullLattice.exists_smul_le_and_not_le (K := K)
    (M : Submodule O V) (L : Submodule O V) (IsLattice.fg K _) fun h ↦ by
      simpa [h] using IsFullLattice.span_eq_top (A := K) (M := (M : Submodule O V))
  rw [h𝔪] at hnle
  have hlt : π • L < a • M :=
    hC.lt_of_not_ge (hs a M hM) (hs π L hL) fun h ↦ hnle (Subtype.coe_le_coe.2 h)
  refine ⟨a, hs a M hM, ?_, by rwa [SubMulAction.val_smul]⟩
  rw [h𝔪, ← SubMulAction.val_smul]
  exact Subtype.coe_lt_coe.2 hlt

/-- For a chain of full lattices over a discrete valuation ring, stable under nonzero scalars of
the fraction field, in a nonzero vector space over that field, `LatticeClass.mk` sends the members
strictly above `𝔪 L` and contained in `L` bijectively to the classes of the chain for each
member `L`. -/
theorem bijOn_mk_inter_Ioc_maximalIdeal_smul [Nontrivial V] (hC : IsChain (· ≤ ·) C)
    (hs : ∀ a : Kˣ, ∀ M ∈ C, a • M ∈ C) (hL : L ∈ C) :
    Set.BijOn LatticeClass.mk
      (C ∩ {N | (N : Submodule O V) ∈ Set.Ioc (maximalIdeal O • (L : Submodule O V)) L})
      (LatticeClass.mk '' C) := by
  refine ⟨fun M hM => ⟨M, hM.1, rfl⟩, ?_, ?_⟩
  · intro M hM N hN he
    have unique : ∀ {P Q : fullLattices O K V},
        maximalIdeal O • (L : Submodule O V) < (P : Submodule O V) → (Q : Submodule O V) ≤ L →
        LatticeClass.mk P = LatticeClass.mk Q → P ≤ Q → P = Q := by
      intro P Q hP hQ heq hpq
      by_contra hne
      obtain ⟨a, rfl⟩ := LatticeClass.mk_eq_mk_iff.mp heq
      have hlt : a • Q < Q := lt_of_le_of_ne hpq hne
      rw [← Subtype.coe_lt_coe] at hlt
      rw [SubMulAction.val_smul] at hlt hP
      exact hP.not_ge ((smul_le_maximalIdeal_smul_of_smul_lt hlt).trans (smul_mono_right _ hQ))
    rcases hC.total hM.1 hN.1 with h | h
    · exact unique hM.2.1 hN.2.2 he h
    · exact (unique hN.2.1 hM.2.2 he.symm h).symm
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨a, ha⟩ := hC.exists_smul_mem_Ioc hs hL hM
    exact ⟨a • M, ha, LatticeClass.mk_smul a M⟩

/-- For a chain of full lattices over a discrete valuation ring, stable under nonzero scalars of
the fraction field, in a nonzero vector space over that field, the number of members strictly
above `𝔪 L` and contained in `L` equals the number of homothety classes of the chain for each
member `L`. -/
theorem ncard_inter_Ioc_maximalIdeal_smul [Nontrivial V] (hC : IsChain (· ≤ ·) C)
    (hs : ∀ a : Kˣ, ∀ M ∈ C, a • M ∈ C) (hL : L ∈ C) :
    (C ∩ {N | (N : Submodule O V) ∈ Set.Ioc (maximalIdeal O • (L : Submodule O V)) L}).ncard =
      (LatticeClass.mk '' C).ncard :=
  (hC.bijOn_mk_inter_Ioc_maximalIdeal_smul hs hL).ncard_eq

end IsChain
