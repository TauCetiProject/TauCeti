/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Primitive multiples of a lattice

Let `O` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`, and let `L` and
`M` be full `O`-lattices in a nonzero `K`-vector space. Some scalar multiple `a L`, with `a ∈ Kˣ`,
is contained in `M` but not in `𝔪 M` (`Submodule.IsFullLattice.exists_smul_le_and_not_le`). Up to
homothety one may therefore compare `L` with `M` through vectors of `a L` which are part of a basis
of `M`.
-/

public section

open IsLocalRing

open scoped Pointwise

namespace Submodule.IsFullLattice

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V]
  [IsScalarTower O K V]

/-- **Every lattice has a primitive multiple in another lattice.** For full lattices `L` and `M` in
a nonzero space over the fraction field of a discrete valuation ring with maximal ideal `𝔪`, some
multiple `a L`, with `a ∈ Kˣ`, is contained in `M` but not in `𝔪 M`. -/
theorem exists_smul_le_and_not_le [Nontrivial V] (L M : Submodule O V) [L.IsFullLattice K]
    [M.IsFullLattice K] : ∃ a : Kˣ, a • L ≤ M ∧ ¬a • L ≤ maximalIdeal O • M := by
  classical
  obtain ⟨ϖ, π, hϖ, hπ, -⟩ := exists_units_maximalIdeal_smul_eq O K V
  have hpow (n : ℕ) (N : Submodule O V) : maximalIdeal O ^ n • N = π ^ n • N :=
    maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ n N
  obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_smul_le K M (IsLattice.fg K L)
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_smul_le K (π ^ m • L) (IsLattice.fg K M)
  rw [hpow] at hm
  -- `π ^ m L` lies in `𝔪 ^ 0 M`, but not in every `𝔪 ^ j M`
  have hex : ∃ j, ¬π ^ m • L ≤ maximalIdeal O ^ j • M := by
    refine ⟨n + 1, fun hle ↦ ?_⟩
    have hbot : maximalIdeal O ^ n • M ≤ ⊥ := by
      refine le_of_le_smul_of_le_jacobson ?_ (ringJacobson_eq_maximalIdeal O).ge ?_
      · rw [hpow]
        exact IsLattice.fg K _
      · rw [bot_sup_eq, ← Submodule.mul_smul, ← pow_succ']
        exact hn.trans hle
    rw [hpow, le_bot_iff] at hbot
    have hM : M = ⊥ := by
      rw [← inv_smul_smul (π ^ n) M, hbot]
      exact smul_bot' _
    have := span_eq_top (A := K) (M := M)
    simp [hM] at this
  -- divide by the largest power of `𝔪` for which the inclusion holds
  have hpos : Nat.find hex ≠ 0 := fun h ↦ Nat.find_spec hex (by simpa [h] using hm)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hle : π ^ m • L ≤ maximalIdeal O ^ j • M :=
    not_not.1 (Nat.find_min hex (hj ▸ j.lt_succ_self))
  have hnle : ¬π ^ m • L ≤ maximalIdeal O ^ (j + 1) • M := by
    simpa only [hj] using Nat.find_spec hex
  have hsmul : π ^ m • L = π ^ j • ((π ^ j)⁻¹ * π ^ m) • L := by
    rw [mul_smul, smul_inv_smul]
  rw [hsmul, hpow] at hle
  rw [hsmul, pow_succ, Submodule.mul_smul, hpow] at hnle
  exact ⟨_, pointwise_smul_le_pointwise_smul_iff.1 hle,
    fun h ↦ hnle (pointwise_smul_le_pointwise_smul_iff.2 h)⟩

end Submodule.IsFullLattice
