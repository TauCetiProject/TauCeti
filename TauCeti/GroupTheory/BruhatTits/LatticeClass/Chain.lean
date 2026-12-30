/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass
public import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Jacobson.Radical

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
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq O K V
  obtain ⟨k, hk⟩ := IsFullLattice.exists_maximalIdeal_pow_smul_le K
    (M : Submodule O V) (IsLattice.fg K (L : Submodule O V))
  rw [maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ] at hk
  let A := (π ^ k)⁻¹ • M
  have hLA : (L : Submodule O V) ≤ (A : Submodule O V) := by
    rw [SubMulAction.val_smul]
    exact pointwise_smul_le_iff.mp hk
  have hA := hs (π ^ k)⁻¹ M hM
  have hex : ∃ n : ℕ, (π ^ n • A : fullLattices O K V) ≤ L := by
    obtain ⟨n, hn⟩ := IsFullLattice.exists_maximalIdeal_pow_smul_le K
      (L : Submodule O V) (IsLattice.fg K (A : Submodule O V))
    rw [maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ] at hn
    refine ⟨n, Subtype.coe_le_coe.mp ?_⟩
    rw [SubMulAction.val_smul]
    exact hn
  classical
  have hle := Nat.find_spec hex
  refine ⟨π ^ Nat.find hex * (π ^ k)⁻¹, ?_⟩
  rw [mul_smul]
  refine ⟨hs _ A hA, ?_, Subtype.coe_le_coe.mpr hle⟩
  cases h : Nat.find hex with
  | zero =>
    rw [pow_zero, one_smul]
    have hne : (L : Submodule O V) ≠ ⊥ := by
      intro he
      have ht := IsFullLattice.span_eq_top (A := K) (M := (L : Submodule O V))
      simp [he] at ht
    rw [← ringJacobson_eq_maximalIdeal]
    exact (FG.jacobson_smul_lt hne (IsLattice.fg K (L : Submodule O V))).trans_le hLA
  | succ n =>
    have hlt : L < π ^ n • A :=
      hC.lt_of_not_ge (hs _ A hA) hL (Nat.find_min hex (by rw [h]; exact Nat.lt_succ_self n))
    rw [h𝔪, pow_succ', mul_smul, SubMulAction.val_smul]
    exact pointwise_smul_lt_pointwise_smul_iff.mpr (Subtype.coe_lt_coe.mpr hlt)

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
