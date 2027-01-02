/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Primitive multiples of a lattice

Let `O` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`, let `M` be a
full `O`-lattice in a `K`-vector space, and let `L` be a nonzero finitely generated `O`-submodule,
for instance another full lattice or the span of a nonzero vector. Some scalar multiple `a L`, with
`a ∈ Kˣ`, is contained in `M` but not in `𝔪 M`
(`Submodule.IsFullLattice.exists_smul_le_and_not_le`). Up to homothety one may therefore compare `L`
with `M` through vectors of `a L` which are part of a basis of `M`.
-/

public section

open IsLocalRing

open scoped Pointwise

namespace Submodule.IsFullLattice

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V]
  [IsScalarTower O K V]

/-- **Every nonzero lattice has a primitive multiple in a full lattice.** Let `O` be a discrete
valuation ring with maximal ideal `𝔪` and fraction field `K`. For a full lattice `M` and a nonzero
finitely generated `O`-submodule `L`, some multiple `a L`, with `a ∈ Kˣ`, is contained in `M` but
not in `𝔪 M`. -/
theorem exists_smul_le_and_not_le (L M : Submodule O V) [M.IsFullLattice K] (hL : L.FG)
    (hne : L ≠ ⊥) : ∃ a : Kˣ, a • L ≤ M ∧ ¬a • L ≤ maximalIdeal O • M := by
  obtain ⟨ϖ, π, hϖ, hπ, -⟩ := exists_units_maximalIdeal_smul_eq O K V
  have hpow (n : ℕ) (N : Submodule O V) : maximalIdeal O ^ n • N = π ^ n • N :=
    maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ n N
  obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_smul_le K M hL
  rw [hpow] at hm
  -- `π ^ m L` lies in `𝔪 ^ 0 M`, but not in every `𝔪 ^ j M`
  have hex : ∃ j, ¬π ^ m • L ≤ maximalIdeal O ^ j • M := by
    by_contra! hle
    refine hne ((Submodule.eq_bot_iff _).2 fun x hx ↦ (smul_eq_zero_iff_eq (π ^ m)).1 ?_)
    exact (IsLattice.fg K M).eq_zero_of_forall_mem_ideal_pow_smul
      (ringJacobson_eq_maximalIdeal O).ge fun n ↦ hle n (smul_mem_pointwise_smul x _ L hx)
  -- divide by the largest power of `𝔪` for which the inclusion holds
  obtain ⟨j, hle, hnle⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j ↦ ¬π ^ m • L ≤ maximalIdeal O ^ j • M) (by simpa using hm) hex
  rw [not_not] at hle
  have hsmul : π ^ m • L = π ^ j • ((π ^ j)⁻¹ * π ^ m) • L := by
    rw [mul_smul, smul_inv_smul]
  rw [hsmul, hpow] at hle
  rw [hsmul, pow_succ, Submodule.mul_smul, hpow] at hnle
  exact ⟨_, pointwise_smul_le_pointwise_smul_iff.1 hle,
    fun h ↦ hnle (pointwise_smul_le_pointwise_smul_iff.2 h)⟩

end Submodule.IsFullLattice
