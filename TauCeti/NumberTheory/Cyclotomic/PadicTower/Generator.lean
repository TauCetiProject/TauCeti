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
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range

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

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.
-/

public section

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => PadicAlgCl p

/-- Above the torsion-free principal-unit depth there exists a cyclotomic automorphism
with Tate's successive-generator property, and its character is the prescribed
power of the logarithmic generator. -/
theorem exists_successive_generator (n : ℕ) (hn : padicUnitsDepth p ≤ n + 1) :
    ∃ σ : Ω ≃ₐ[ℚ_[p]] Ω,
      localCyclotomicCharacter p ℚ_[p] σ = padicUnitsGenerator p ^ p ^ (n + 1 - padicUnitsDepth p) ∧
      ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
          compatibleCyclotomicRoot p Ω (n + k) ∧
        (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
          compatibleCyclotomicRoot p Ω (n + k + 1) := by
  let d := n + 1 - padicUnitsDepth p
  obtain ⟨σ, hσ⟩ : ∃ σ : Ω ≃ₐ[ℚ_[p]] Ω,
      localCyclotomicCharacter p ℚ_[p] σ = padicUnitsGenerator p ^ p ^ d :=
    surjective_localCyclotomicCharacter_ratPadic p (padicUnitsGenerator p ^ p ^ d)
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  have hchar : localCyclotomicCharacter p ℚ_[p] (σ ^ p ^ k) =
      padicUnitsGenerator p ^ p ^ (d + k) := calc
    _ = localCyclotomicCharacter p ℚ_[p] σ ^ p ^ k :=
      map_pow (localCyclotomicCharacter p ℚ_[p]) σ _
    _ = _ := by rw [hσ, ← pow_mul, ← pow_add]
  have hdepth : padicUnitsDepth p + (d + k) = n + k + 1 := by dsimp [d]; omega
  refine ⟨(IsPrimitiveRoot.apply_eq_self_iff_localCyclotomicCharacter_mem_unitsPrincipal
    (isPrimitiveRoot_compatibleCyclotomicRoot (n + k)) _).mpr ?_, ?_⟩
  · rw [hchar, ← hdepth]
    exact pow_pow_mem_unitsPrincipal (padicUnitsDepth_pos p) padicUnitsGenerator_mem_unitsPrincipal
      (d + k)
  · intro h
    have hmem := (IsPrimitiveRoot.apply_eq_self_iff_localCyclotomicCharacter_mem_unitsPrincipal
      (isPrimitiveRoot_compatibleCyclotomicRoot (n + k + 1)) _).mp h
    rw [hchar, ← hdepth] at hmem
    exact pow_pow_notMem_unitsPrincipal (padicUnitsDepth_pos p) two_le_padicUnitsDepth
      padicUnitsGenerator_mem_unitsPrincipal padicUnitsGenerator_notMem_unitsPrincipal_succ
      (d + k) hmem

end TauCeti.padicCyclotomicField
