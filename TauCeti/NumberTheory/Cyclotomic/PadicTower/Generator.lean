/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.NumberTheory.Padics.Exp.Disc

/-!
# Successive generators in the p-adic cyclotomic tower

The cyclotomic character of the absolute Galois group of `ℚ_p` is surjective. A
level-`n` primitive root is fixed exactly when the character is congruent to one
modulo `p^(n+1)`. The logarithmic generator of the principal units has powers of
exact successive depths, so a lift of the appropriate power to the absolute Galois
group satisfies Tate's successive-generator condition on the cyclotomic tower.

For `p = 2` the starting level must be at least one, in accordance with the
torsion-free principal unit subgroup `1 + 4ℤ₂`. For odd `p` any starting level is
allowed. This supplies the arithmetic generator used in the normalized-trace
estimate of `TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level`.
-/

public section

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => PadicAlgCl p

/-- Fixing the chosen cyclotomic root at level `n` is equivalent to the local
cyclotomic character belonging to the principal units of depth `n+1`. -/
theorem fixes_compatibleCyclotomicRoot_iff_mem_unitsPrincipal (n : ℕ)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    (show Ω ≃ₐ[ℚ_[p]] Ω from σ) (compatibleCyclotomicRoot p Ω n) =
      compatibleCyclotomicRoot p Ω n ↔
      localCyclotomicCharacter p ℚ_[p] σ ∈ unitsPrincipal p (n + 1) := by
  let τ : Ω ≃ₐ[ℚ_[p]] Ω := σ
  let ρ := compatibleCyclotomicRoot p Ω n
  have hρ : IsPrimitiveRoot ρ (p ^ (n + 1)) :=
    isPrimitiveRoot_compatibleCyclotomicRoot n
  have hmod : 1 < p ^ (n + 1) :=
    Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt
  let : Fact (1 < p ^ (n + 1)) := ⟨hmod⟩
  let : NeZero (p ^ (n + 1)) := ⟨by omega⟩
  have haction := cyclotomicCharacter.spec p τ.toRingEquiv ρ hρ.pow_eq_one
  change τ ρ = ρ ^ ((cyclotomicCharacter Ω p τ.toRingEquiv).val.toZModPow (n + 1)).val
    at haction
  change τ ρ = ρ ↔ _
  have hchar : localCyclotomicCharacter p ℚ_[p] σ = cyclotomicCharacter Ω p τ.toRingEquiv :=
    localCyclotomicCharacter_apply p ℚ_[p] σ
  rw [mem_unitsPrincipal_iff_toZModPow, hchar, haction]
  constructor
  · intro h
    apply ZMod.val_injective
    rw [ZMod.val_one]
    exact hρ.pow_inj (ZMod.val_lt _) hmod (h.trans (pow_one _).symm)
  · intro h
    rw [h, ZMod.val_one, pow_one]

/-- Every successive prime-power iterate of the logarithmic principal-unit generator
has exact depth `padicUnitsDepth p + j`. -/
theorem norm_padicUnitsGenerator_pow_prime_pow_sub_one (j : ℕ) :
    ‖((padicUnitsGenerator p ^ p ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ =
      (p : ℝ) ^ (-((padicUnitsDepth p + j : ℕ) : ℤ)) := by
  have h := norm_pow_add_padicUnitsDepth_lt_amiceRadius (p := p) j
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, coe_padicUnitsGenerator_pow_prime_pow,
    norm_exp_sub_one_of_norm_lt (by simpa [Nat.add_comm] using h), Padic.norm_p_pow]

/-- Above the torsion-free principal-unit depth there exists a cyclotomic automorphism
with Tate's successive-generator property, and its character is the prescribed
power of the logarithmic generator. -/
theorem exists_successive_generator (n : ℕ) (hn : padicUnitsDepth p ≤ n + 1) :
    ∃ σ : Field.absoluteGaloisGroup ℚ_[p],
      localCyclotomicCharacter p ℚ_[p] σ = padicUnitsGenerator p ^ p ^ (n + 1 - padicUnitsDepth p) ∧
      ∀ k, (show Ω ≃ₐ[ℚ_[p]] Ω from σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
          compatibleCyclotomicRoot p Ω (n + k) ∧
        (show Ω ≃ₐ[ℚ_[p]] Ω from σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
          compatibleCyclotomicRoot p Ω (n + k + 1) := by
  let d := n + 1 - padicUnitsDepth p
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_ratPadic p
    (padicUnitsGenerator p ^ p ^ d)
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  have hchar : localCyclotomicCharacter p ℚ_[p] (σ ^ p ^ k) =
      padicUnitsGenerator p ^ p ^ (d + k) := by
    rw [map_pow, hσ, ← pow_mul, ← pow_add]
  have hdepth : padicUnitsDepth p + (d + k) = n + k + 1 := by dsimp [d]; omega
  have hnorm :
      ‖(localCyclotomicCharacter p ℚ_[p] (σ ^ p ^ k) : ℤ_[p]) - 1‖ =
        (p : ℝ) ^ (-((n + k + 1 : ℕ) : ℤ)) := by
    rw [hchar, norm_padicUnitsGenerator_pow_prime_pow_sub_one, hdepth]
  refine ⟨(fixes_compatibleCyclotomicRoot_iff_mem_unitsPrincipal p (n + k) _).mpr ?_, ?_⟩
  · rw [mem_unitsPrincipal_iff_norm, hnorm]
  · intro h
    have := (fixes_compatibleCyclotomicRoot_iff_mem_unitsPrincipal p (n + k + 1) _).mp h
    rw [mem_unitsPrincipal_iff_norm, hnorm,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)] at this
    omega

/-- The arithmetic construction yields the successive generator as an algebra
automorphism, in the form used by the normalized-trace estimates. -/
theorem exists_successive_generator_algEquiv (n : ℕ) (hn : padicUnitsDepth p ≤ n + 1) :
    ∃ σ : Ω ≃ₐ[ℚ_[p]] Ω,
      ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
          compatibleCyclotomicRoot p Ω (n + k) ∧
        (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
          compatibleCyclotomicRoot p Ω (n + k + 1) := by
  obtain ⟨σ, _, hσ⟩ := exists_successive_generator p n hn
  exact ⟨σ, hσ⟩

end TauCeti.padicCyclotomicField
